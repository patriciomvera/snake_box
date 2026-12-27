import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s37860 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 936839992696242214) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 1144050657881211000) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854109071898132676) (lf 116560313548884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1062972116733624328) (lf 1941613) (lf 1941613))) (node (node (lf 756688309946753158) (lf 107212047974416) (lf 12752044070) (lf 756688309946753158)) (node (lf 128654337392778) (lf 1080969473349779472) (lf 128654337392778) (lf 128654337392778)) (node (lf 1745107) (lf 1080963978207559734) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 122607358115888) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44533509398541) (lf 11544059976) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 918833290231250968) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 9371900852629469298742) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 792708304966385672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 188435) (lf 123158187999299) (lf 188435) (lf 188435)) (node (lf 55530505183301) (lf 1116987276863143976) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 1117024657037197384) (lf 7047258181) (lf 7047258181)) (node (lf 3424531) (lf 792721504877281294) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1089541) (lf 3309923) (lf 127554087092280) (lf 1089541)) (node (lf 1035927981128999074) (lf 774711504548462608) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 131405666967695) (lf 12886310984) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 1004399483456716814) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957195) (lf 94568939978776) (lf 114360618450986) (lf 1140957195)) (node (lf 3288686631) (lf 9150503874056812068880) (lf 3288686631) (lf 3288686631)) (node (lf 729159) (lf 136351522422856) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 1827006) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817679) (lf 12886376611) (lf 114909770817679) (lf 114909770817679)) (node (lf 11437512781245968597014) (lf 1135007171856482328) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6510321741) (lf 136352327729224) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 130851011411976) (lf 1040507) (lf 1040507))) (node (node (lf 10330573028832560988168) (lf 112163272884296) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4899528711) (lf 8855256902879259574312) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 9371954907919625748556) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 8781442890692871716878) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 747687701855387684) (lf 11074183301)) (node (lf 26940786647049) (lf 927836090902626320) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 139649520484424) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 122607358967856) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401546) (lf 1116999920173121560) (lf 127555160834096) (lf 918828891648401546)) (node (lf 7583703081) (lf 1135030261064138768) (lf 7583703081) (lf 7583703081)) (node (lf 2023635) (lf 1144030865665278036) (lf 2023635) (lf 2023635)) (node (lf 139104933028069) (lf 6493884492663606050824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638256168252850312) (lf 105565331415094) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 66524279021593) (lf 8265060162915189489688) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401323098192) (lf 1008922877649223764) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089087) (lf 10738565132) (lf 2089087) (lf 2089087))) (node (node (lf 172045) (lf 1117004870861127756) (lf 172045) (lf 172045)) (node (lf 99135754527527676485877768) (lf 1008898681950765096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 9372026966613175435342) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211577) (lf 130851414065166) (lf 3211577) (lf 3211577)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 8560226089090658467876) (lf 22541666230281)) (node (lf 128104984289445) (lf 1144013271063314448) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353743) (lf 138552693588052) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 1004399485067329574) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113809185431687) (lf 107213658587176) (lf 13154893892) (lf 113809185431687)) (node (lf 1080961228892078224) (lf 1134999475274973208) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901705) (lf 1080969475899916342) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 12885491747) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691323553) (lf 1135030261601009688) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 954875276826345544) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 12751831052) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 138552693776468) (lf 303139) (lf 303139)) (node (lf 59928820162635) (lf 9371900844932887904296) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 9372063005305799114848) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 765693304271880212) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 792727003643379754) (lf 1335429)) (node (lf 8412490009117514285188) (lf 810731505474273296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854107422429315212) (lf 16912908460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749317144652) (lf 1004380791624548364) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033517067) (lf 1008885487810928656) (lf 127554489745446) (lf 5033517067)) (node (lf 95119232770189) (lf 918813493921644560) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 12886376520) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1071979318672736304) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 82209907429028706310520840) (lf 116559776604244) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 134152566751396) (lf 1080962876816883736) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810587) (lf 9371954895824997842998) (lf 1810587) (lf 1810587)) (node (lf 113643491687329514818043960) (lf 96766150443016) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893331) (lf 131954281152579) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 105565197238312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 139654889193544) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 936836692953399310) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 936856485370658884) (lf 2483134469)) (node (lf 1384489) (lf 756683907067609104) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 123158188621920) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 122608298344462) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489029) (lf 878301993096364056) (lf 1044931877552980016) (lf 5167489029)) (node (lf 7449485351) (lf 8265069165716397735952) (lf 7449485351) (lf 7449485351)) (node (lf 974931) (lf 1008918478797406284) (lf 974931) (lf 974931)) (node (lf 9224480056519836713138) (lf 1071979320820219984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 112163273736268) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322675) (lf 927847086555775000) (lf 135802505322675) (lf 135802505322675)) (node (lf 761933) (lf 954875284074168396) (lf 761933) (lf 761933)) (node (lf 16980599019) (lf 855762003921321996) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954929289) (lf 123158389325896) (lf 88520954929289) (lf 88520954929289)) (node (lf 1035941177349128326) (lf 105564391145512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944167) (lf 1135043459230400588) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 9529917454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 93469494558756) (lf 9597689991)) (node (lf 57727112224777) (lf 1116987275252531216) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 1080976072298594380) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 127558315409512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973579) (lf 138551552573464) (lf 12752142386) (lf 1140973579)) (node (lf 106114751766697) (lf 9372026932528314974224) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023623) (lf 1144037462735044704) (lf 2023623) (lf 2023623)) (node (lf 136905641205941) (lf 76974940848136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262794264) (lf 7822347312344609701912) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709890961569) (lf 1144030866470584404) (lf 123709890961569) (lf 123709890961569)) (node (lf 210015244697710) (lf 8781397853597086302220) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 2342934) (lf 954876381639639118) (lf 2342934) (lf 2342934)) (node (lf 7181279307) (lf 1144006672785145896) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 1135030265627541588) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 882793497827508244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79790579942186610048679940) (lf 734170311808974864) (lf 7674638259462424887334) (lf 79790579942186610048679940)) (node (lf 1044931881915957412) (lf 7600878292670588829712) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 123709085556881) (lf 138553498894432) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 1071979318001647654) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113259362508938) (lf 1080971124227833896) (lf 15570813032) (lf 113259362508938)) (node (lf 1466419) (lf 105564660236312) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1080963973643829302) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 87970057486344) (lf 16712130803) (lf 16712130803))) (node (node (lf 117110136316053) (lf 112163071557667) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115624206496) (lf 9372026936926361485336) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 954876376337989704) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8560226075896518934540) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1117015863829921888) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 9371954888128416448552) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255299691) (lf 1144052859924365424) (lf 8255299691) (lf 8255299691)) (node (lf 3440975) (lf 9932570644) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 801737501433020464) (lf 1335431)) (node (lf 3691323431) (lf 7526956208386795044880) (lf 3691323431) (lf 3691323431)) (node (lf 61028197556295) (lf 918834391085056054) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 882782498349154316) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624254603) (lf 1080971122617221136) (lf 97867943788586) (lf 13624254603)) (node (lf 130304007577765) (lf 1080943082922901520) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 123158188687456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 127558314950712) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 79724190736521) (lf 131954482970736) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 864791194214252568) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1135043457754005558) (lf 1728715) (lf 1728715)) (node (lf 136905708437736) (lf 882809989696618504) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282159239) (lf 136352327729219) (lf 12282159239) (lf 12282159239)) (node (lf 1026937276964839618) (lf 1080962877890625576) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906709733) (lf 8265096220299510841420) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 10738581518) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 13959954512) (lf 4630814725)) (node (lf 57727112241189) (lf 8855193839290336739344) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 139650863038590) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 14966439950) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 107215269855256) (lf 1062953977476120624) (lf 112711552835723)) (node (lf 7449436175) (lf 9371873810140984098832) (lf 7449436175) (lf 7449436175)) (node (lf 974871) (lf 954876382780489806) (lf 974871) (lf 974871)) (node (lf 1675405039932162148) (lf 1071984269629177960) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 97317584773257) (lf 123158390014048) (lf 97317584773257) (lf 97317584773257)) (node (lf 1107989974220161190) (lf 1116998270905679896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 138552156880972) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245805) (lf 6124985642184786214924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119307817394313) (lf 16913031240) (lf 119307817394313) (lf 119307817394313)) (node (lf 57729259986953) (lf 1008911880922333224) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9150539936938691559502) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 1071961174449176590) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 855781796741529636) (lf 10134610055)) (node (lf 57728185999369) (lf 105565197041680) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843418129) (lf 1008919577772163150) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452495) (lf 1826976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5301739535) (lf 94569275613224) (lf 127556100358200) (lf 5301739535)) (node (lf 132504104607917) (lf 774711505085333528) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 138555109572728) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 6493893499862860808200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013756563) (lf 1008913531129298998) (lf 12013756563) (lf 12013756563)) (node (lf 172631513251882) (lf 9371873814539030609944) (lf 172631513251882) (lf 172631513251882)) (node (lf 8302034753247350751392) (lf 1144037463540351072) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204310388927) (lf 7674638245168773726220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123705863905425) (lf 138552290861134) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893214411) (lf 9371864816135868874792) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 9372026969911710318676) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 6272640663966070390804) (lf 3260741) (lf 3260741)))) (node (node (node (lf 84122371432581) (lf 94568939913232) (lf 801731996895559718) (lf 84122371432581)) (node (lf 1044931881915941000) (lf 9150404794865009737744) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1008921229322190992) (lf 1144046258291196016) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312605488510992464) (lf 122608298573866) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9346855575561) (lf 1144021519011135528) (lf 114362363281476) (lf 9346855575561)) (node (lf 133602945179827) (lf 954857689203769368) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711884953) (lf 8855355989767643299894) (lf 16711884953) (lf 16711884953)) (node (lf 17114783987) (lf 855774098280972296) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087250813074) (lf 113262583201827) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 565315) (lf 98967590600744) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1080980466318344264) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 720657313769357326) (lf 3195149) (lf 3195149))) (node (node (lf 1315073083908046852) (lf 138553498271811) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100344827939109294114947084) (lf 1135043456814481448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1004380791356112904) (lf 15906726091) (lf 15906726091)) (node (lf 3375445) (lf 130851816718356) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 11812470832) (lf 1597579)) (node (lf 127005875314855) (lf 8855121781696298680336) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920481182758518798) (lf 1080963977670688822) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507057823949) (lf 122606285078542) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476885643) (lf 138551552507920) (lf 1044939578563952682) (lf 11476885643)) (node (lf 1062946280693907620) (lf 7600977371862391160848) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117540287063797563540) (lf 139650863104126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 1826872) (lf 1990771) (lf 1990771))) (node (node (lf 88520417992841) (lf 16913031340) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437233557518980268054) (lf 7822239225953552613400) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2056347) (lf 113262583201864) (lf 2056347) (lf 2056347)) (node (lf 136905574121688) (lf 107761266884616) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 31337759285257) (lf 16913006659) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172895966150788) (lf 864791195287994408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 9371900864724097204300) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 855777397218557966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 15839002732) (lf 13221568645)) (node (lf 31338833174537) (lf 98967590404112) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 123156845822024) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 14966489108) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835717) (lf 954870333587488792) (lf 8781532981377116962864) (lf 112711552835717)) (node (lf 1360147563826987022) (lf 1135023663994273808) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 1777863) (lf 1008922876843917396) (lf 1777863) (lf 1777863)) (node (lf 136905641320629) (lf 15973736558) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6493974569610265067656) (lf 136352529547384) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 1008889885857742872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1080977173152399438) (lf 1827023) (lf 1827023)) (node (lf 139105000128732) (lf 792721504743063564) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 972861642219094152) (lf 954875282128011340) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874249) (lf 1144019869743693864) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 9150593980134220103758) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 8560226076996030562318) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 11006312484) (lf 13356032135)) (node (lf 97318121824393) (lf 1008905282241953808) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192721) (lf 1144027566593523790) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374734) (lf 1044957720103157796) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 122887) (lf 98967321337896) (lf 15570108472) (lf 122887)) (node (lf 132503030800529) (lf 7822176175558769311768) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385241) (lf 918839889314283574) (lf 5973385241) (lf 5973385241)) (node (lf 9150688575524852891828) (lf 8781289765007005958152) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5704458261) (lf 1080971125167358006) (lf 5704458261) (lf 5704458261)) (node (lf 139650863194294) (lf 1135023664531144728) (lf 139650863194294) (lf 139650863194294)) (node (lf 942187) (lf 138555109671032) (lf 942187) (lf 942187)) (node (lf 1148553160883421374) (lf 1044912086343680012) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123156108083344) (lf 1008922877850550356) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893197963) (lf 9371873823335123632168) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 9150666047623862812768) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424585) (lf 8560036929110215540756) (lf 3424585) (lf 3424585)))) (node (node (node (lf 6198790635083801870468) (lf 819744752043212816) (lf 1044926379994841126) (lf 6198790635083801870468)) (node (lf 94569476931722) (lf 918839886764146704) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069898653840) (lf 105565331554358) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13577312605488242360368) (lf 1071979318270083114) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361898505) (lf 12886310947) (lf 127557308317776) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 138550009069592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680011) (lf 8265096208204882935862) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 7674593206973476683784) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 116561118781524) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 918828893258481704) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1080987063388209224) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 81373390077966) (lf 3440913) (lf 3440913))) (node (node (lf 99517413531813) (lf 1117024662070427760) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323589) (lf 12886376620) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1004399483054063624) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 11007164452) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1044926383753330726) (lf 1106053)) (node (lf 99517413499013) (lf 139654889758846) (lf 99517413499013) (lf 99517413499013)) (node (lf 8117504253868195217548) (lf 123157383315552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722712141) (lf 1071979315988381704) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 756688309946753156) (lf 918841536031588368) (lf 7674728331454972461094) (lf 756688309946753156)) (node (lf 97318390292645) (lf 1116998270368808976) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1116992775226589238) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 122608298623024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398537) (lf 13087637576) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 927840489486008344) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 8855446061760190873654) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 855780695350837256) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 123158390112352) (lf 3691175955) (lf 3691175955)) (node (lf 42336097181701) (lf 138550009200680) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 1144046255204073544) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 801728704132038670) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 129753110380600) (lf 1409359877)) (node (lf 1035920284480454790) (lf 810740301567426576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532717199) (lf 112163072344140) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 78070896066574) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167489035) (lf 107213927677976) (lf 8781695107665167712298) (lf 5167489035)) (node (lf 3288686607) (lf 1135019265947697168) (lf 3288686607) (lf 3288686607)) (node (lf 974937) (lf 16912908360) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 1062972120760156228) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 13087801524) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512780695877238806) (lf 9371765728147973521432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794717) (lf 16913006664) (lf 794717) (lf 794717)) (node (lf 1007723) (lf 720654015100207116) (lf 1007723) (lf 1007723))) (node (node (lf 10330573028832560971784) (lf 113262784528456) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503843527) (lf 9150404808059149271080) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 9150666036628746534988) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 96766553096206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 7674593222366639472676) (lf 13221666949)) (node (lf 57727649128485) (lf 954857688666898448) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412305) (lf 927853684967718988) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 14966587448) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 138548665933848) (lf 936853188043735090) (lf 918828891447050372)) (node (lf 7583703057) (lf 9371954874934276915216) (lf 7583703057) (lf 7583703057)) (node (lf 1728663) (lf 1080987067951743072) (lf 1728663) (lf 1728663)) (node (lf 139104933028053) (lf 630578718380752904) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 107215270101046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1405154423445192728) (lf 9150503878454858579992) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 193520556802136) (lf 1080980471687282772) (lf 193520556802136) (lf 193520556802136)) (node (lf 1720444884832141422) (lf 8560027917512914272268) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 761869) (lf 138552156643404) (lf 761869) (lf 761869)) (node (lf 99135754527527676485861384) (lf 1080956277062434856) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 1135043459364618318) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277113) (lf 747685509006147604) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 127554355527716) (lf 40133852274697)) (node (lf 128104447385737) (lf 864791193677381648) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573265) (lf 1144030865128407124) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 122606687027238) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79174434898054) (lf 918841537642201128) (lf 1044949475510779984) (lf 79174434898054)) (node (lf 1080969475564863632) (lf 9371702677753190219800) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973286937) (lf 1116998272918945846) (lf 5973286937) (lf 5973286937)) (node (lf 8121147495) (lf 7674512142180183867400) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 12886237256) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115624206496) (lf 9371954879332323426328) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990885) (lf 1008918473160097864) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 7674728317161321299980) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 1144030864524427348) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 8855446054063609479208) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1144052858850623584) (lf 7449976939) (lf 7449976939)) (node (lf 3440973) (lf 8781442893991406600212) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 936842191719497770) (lf 1597573)) (node (lf 8412526037914533249156) (lf 6715299469142098378768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898083468) (lf 139650057732222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639370194860933196) (lf 122606285062156) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 7674638261661448142890) (lf 9597722763)) (node (lf 130303739125925) (lf 927820693310603280) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 112163072409676) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 14161412144) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10035389090457605750796) (lf 116561320181844) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152566751380) (lf 1116991673835913240) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827019) (lf 9150666024534118629430) (lf 1827019) (lf 1827019)) (node (lf 13872496543862660726840) (lf 104462731902984) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893319) (lf 131954483134576) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 98967321378856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 7822347340931912024140) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 1044923084010487822) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 1044942876427747396) (lf 4630618117)) (node (lf 26940786663461) (lf 7600815242275805528080) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297806) (lf 131954281644144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167116) (lf 1004417075643023374) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797105876965343236) (lf 105563317100568) (lf 11811618864) (lf 9887797105876965343236)) (node (lf 7449485327) (lf 8855364976076177129488) (lf 7449485327) (lf 7449485327)) (node (lf 679959) (lf 1117004869854494796) (lf 679959) (lf 679959)) (node (lf 2007157) (lf 13959323728) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773261) (lf 113262785364046) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015642742935) (lf 954868684320047128) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1008918479602712652) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 7674485122781442850828) (lf 17114816755) (lf 17114816755))) (node (node (lf 88520954912905) (lf 131954482479176) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120453701) (lf 918839888374759464) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1144052857508446284) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 882809990099271694) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 792723698129174564) (lf 10134560903)) (node (lf 31339370061833) (lf 138550009004048) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388905489) (lf 1117004869317623884) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 130856850292846) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43431850270731) (lf 1143997876691820568) (lf 8560226096787239862322) (lf 43431850270731)) (node (lf 97318390276241) (lf 1135043455203868688) (lf 97318390276241) (lf 97318390276241)) (node (lf 1630359) (lf 1117024661063794800) (lf 1630359) (lf 1630359)) (node (lf 136905641074869) (lf 720654014831771656) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10403094675) (lf 954863187500105782) (lf 10403094675) (lf 10403094675)) (node (lf 417835) (lf 8265069170114444247064) (lf 417835) (lf 417835)) (node (lf 123709890896033) (lf 1080987068757049440) (lf 123709890896033) (lf 123709890896033)) (node (lf 1720444884832141422) (lf 91268860657676) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2342926) (lf 954876383787122766) (lf 2342926) (lf 2342926)) (node (lf 5167996939) (lf 8265060171711282511912) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404841) (lf 9371954912317672259668) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 1044923084413141012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 878285499884830736) (lf 8560081975002093977638) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 7822239221555506102288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178579089) (lf 1144037462198173792) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 14966636582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113259362508934) (lf 1116999921246863400) (lf 15839248492) (lf 113259362508934)) (node (lf 3691405331) (lf 94568201125912) (lf 3691405331) (lf 3691405331)) (node (lf 14564368537) (lf 138550679502902) (lf 14564368537) (lf 14564368537)) (node (lf 17114800375) (lf 936836692550746120) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136283269) (lf 112163072270412) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115624206496) (lf 1135043455740739608) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990887) (lf 1008919572671742024) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 9150666016837537234984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 1144052860461236344) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 12751896596) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 936845490254381104) (lf 1597575)) (node (lf 3691307015) (lf 7600743184681767469072) (lf 3691307015) (lf 3691307015)) (node (lf 12322920481182758551622) (lf 927841590339813430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104127639725) (lf 1044957718492545036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403045515) (lf 1116982327450206224) (lf 104465013604394) (lf 10403045515)) (node (lf 130304007577741) (lf 1116971880478736400) (lf 130304007577741) (lf 130304007577741)) (node (lf 134705007206597) (lf 131954281709680) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919390896) (lf 129757338239032) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520417992845) (lf 136350985551907) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796967) (lf 819738699897421848) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056403) (lf 9372062982216054931510) (lf 2056403) (lf 2056403)) (node (lf 136905708437720) (lf 1044939576282251272) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 819738705199775878) (lf 136352529645688) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 954875284410613892) (lf 1116991674909655080) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443580645) (lf 8855392030659290234956) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 90169483231246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1071984265401319528) (lf 9463472261)) (node (lf 31339370061863) (lf 9150341744470226436112) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523156041) (lf 112161729380424) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929871) (lf 1004396185324437524) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95117487743109) (lf 107212584845336) (lf 1071961176730878000) (lf 95117487743109)) (node (lf 7449403407) (lf 8265096187314162008080) (lf 7449403407) (lf 7449403407)) (node (lf 12618104419557378146326) (lf 1080977172347093070) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1675403390463279188) (lf 15571083368) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114909770817673) (lf 131953476264048) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161174) (lf 138551351246872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353237) (lf 1144026468424073292) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 6493920523659648335884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720660063086346376) (lf 139648916504648) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729796874309) (lf 1080969474960392232) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1135023668155023438) (lf 16577847527) (lf 16577847527)) (node (lf 3211569) (lf 12751847438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 97867541135396) (lf 11208351879)) (node (lf 97318121824421) (lf 98965710766096) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192777) (lf 1080977171810222158) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 1004393987374891044) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301739535) (lf 107213927809064) (lf 1556536) (lf 5301739535)) (node (lf 132503030833297) (lf 810740302104297496) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1144050656874578040) (lf 6510288981) (lf 6510288981)) (node (lf 134705544077493) (lf 6567680476157833232392) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7748434236364146507923) (lf 1080963973643681827) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 8265096191712208519192) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764448) (lf 1117024661869101168) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678942) (lf 8560081960708442816524) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123708011454617) (lf 138552291123278) (lf 123708011454617) (lf 123708011454617)) (node (lf 15772262603) (lf 8265069178910537269288) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 1135043459767271508) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 6494001592850987663380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454789) (lf 107213927612432) (lf 8560090982201348735014) (lf 92918464454789)) (node (lf 1400875) (lf 1135007171319611408) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 138555109507192) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13577312605488510992432) (lf 1004410480452206634) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854093) (lf 12081004707) (lf 127556503011396) (lf 26939175854093)) (node (lf 133602810945683) (lf 1008900884732313624) (lf 133602810945683) (lf 133602810945683)) (node (lf 1117015867454554264) (lf 1135019268497834038) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16577880247) (lf 90169080578056) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087049461892) (lf 113262583898190) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 581699) (lf 819749701456150568) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1117009263874179144) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 6493920524759159963662) (lf 3244301) (lf 3244301))) (node (node (lf 1315106069458231330) (lf 138553499082848) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100344827939109294114897932) (lf 9372062974519473537064) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 1004392885984198664) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 747687708834709540) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1044932980823097394) (lf 1335443)) (node (lf 127004935774343) (lf 9150269686876188377104) (lf 127004935774343) (lf 127004935774343)) (node (lf 12322920480632667160590) (lf 1116992774689718326) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057823917) (lf 1004392886386851854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 1144003925214478352) (lf 1071961176328224810) (lf 13624500363)) (node (lf 1062946280693907596) (lf 7822338300747308433424) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 116560312827976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 127557510348904) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316511015049) (lf 139649520787582) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512781245968695334) (lf 8264961083723387158552) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956932425629850) (lf 116561118134344) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 8560226073697495678984) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 16913031360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630279) (lf 819747495990444072) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8855446073854818779212) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 7674611224670521081870) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3228021) (lf 15973220462) (lf 10000375941)) (node (lf 57728185999399) (lf 819749699845537808) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 131952938975304) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523751535) (lf 122606687879206) (lf 8523751535) (lf 8523751535))) (node (node (lf 774698310208405636) (lf 1008895936929988632) (lf 107763951239216) (lf 774698310208405636)) (node (lf 1360147563826954254) (lf 9371900831738748370960) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 2023641) (lf 1080980470881976404) (lf 2023641) (lf 2023641)) (node (lf 139104664576213) (lf 5239505895649074839560) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674566190327676371080) (lf 16912908451) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772715033) (lf 138548666236952) (lf 31339772715033) (lf 31339772715033)) (node (lf 2089183) (lf 1117005970171428942) (lf 2089183) (lf 2089183)) (node (lf 139105000063196) (lf 882793497290637324) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 972865490711134344) (lf 954875284275494988) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99135754527527676485877828) (lf 918826688061177896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1135030265224888398) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 8781587005880947834894) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 1044939578161299492) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 1080962876280012816) (lf 128104984289447) (lf 128104984289447)) (node (lf 123709085573325) (lf 1008922876307046484) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262788341966) (lf 1071979317867429924) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5301723143) (lf 878301994170105896) (lf 15972810808) (lf 5301723143)) (node (lf 132504104607889) (lf 8264898033328603856920) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288969) (lf 927847088569040950) (lf 6510288969) (lf 6510288969)) (node (lf 9298262528114529304756) (lf 78074452492296) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704425477) (lf 1116999922186387510) (lf 5704425477) (lf 5704425477)) (node (lf 17047224511) (lf 9371900836136794882072) (lf 17047224511) (lf 17047224511)) (node (lf 942115) (lf 1144050657679884408) (lf 942115) (lf 942115)) (node (lf 9408965512754617893054) (lf 9395699724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123158188531864) (lf 1080980471888609364) (lf 123158188531864) (lf 123158188531864)) (node (lf 8634004080183119200394) (lf 8265096200508301541416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425576) (lf 1135039062526001248) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457353) (lf 8707610881700160389140) (lf 3457353) (lf 3457353)))) (node (node (node (lf 684626317392527492) (lf 878301992559493136) (lf 11140530214) (lf 684626317392527492)) (node (lf 128654404575394) (lf 927847086018904080) (lf 128654404575394) (lf 128654404575394)) (node (lf 696403) (lf 918834391621926966) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 1099000916034355242) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44533509398543) (lf 12886311075) (lf 130855843250256) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 1144008873553674264) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007699) (lf 8855392018564662329398) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968363702) (lf 8560036922513145774088) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 204823) (lf 116561320345684) (lf 204823) (lf 204823)) (node (lf 1663171) (lf 954857690277511208) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1117015860944044104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 738678309348737038) (lf 3457297) (lf 3457297))) (node (node (lf 95119098552453) (lf 138554572824688) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724033677) (lf 12081004616) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 122604673761288) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 792724804620124198) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1138821) (lf 3391835) (lf 1071947981517602854) (lf 1138821)) (node (lf 125906229502117) (lf 6198790635077291409424) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707800064226900869260) (lf 131953476337776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722662989) (lf 9127485448) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1138699) (lf 954852740864573456) (lf 8560226090190170095654) (lf 1138699)) (node (lf 97318390292621) (lf 138551351181328) (lf 97318390292621) (lf 97318390292621)) (node (lf 1990867) (lf 138550680387638) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 1004417077924724784) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035244958226898321416) (lf 112163273670732) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 954862087250280472) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 9150593966940080570422) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 7674638242969750470664) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 188423) (lf 131954281152547) (lf 188423) (lf 188423)) (node (lf 55531042054213) (lf 1144008874627416104) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852630117) (lf 138555109081160) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 87970460139534) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 1310776) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 6715371526736136437776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 113262583971918) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 122605076414478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957189) (lf 98966986489880) (lf 97868346441776) (lf 1140957189)) (node (lf 7449485355) (lf 9371864802941729341456) (lf 7449485355) (lf 7449485355)) (node (lf 729111) (lf 139650057355336) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 1044957723055947856) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 13087703112) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841255) (lf 105563317403672) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 139650862661704) (lf 6241820749) (lf 6241820749)) (node (lf 17114833147) (lf 6124958620587021942796) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929301) (lf 116559171977288) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893165191) (lf 1135007172930224168) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 1135039061183823948) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 8781451897892126474254) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8560036937906308562980) (lf 13221798021)) (node (lf 31338833158153) (lf 1008900884195442704) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 954875282731991116) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 127554087092307) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891648401540) (lf 138549405089816) (lf 1044939579100823602) (lf 918828891648401540)) (node (lf 62125695639569) (lf 9150666003643397701648) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023647) (lf 1117015864970772576) (lf 2023647) (lf 2023647)) (node (lf 139104933028021) (lf 7674476113383164837896) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 107214598111286) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908968) (lf 1135019266484568088) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 193520556802128) (lf 1117009268706312276) (lf 193520556802128) (lf 193520556802128)) (node (lf 210015244730486) (lf 747674507715854348) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 156136825323532) (lf 138552156905548) (lf 156136825323532) (lf 156136825323532)) (node (lf 1663051) (lf 1116985074618269736) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8855446078252865290324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309881) (lf 801728704534691860) (lf 3309881) (lf 3309881)))) (node (node (node (lf 40134926016521) (lf 13087801379) (lf 855777398829170726) (lf 40134926016521)) (node (lf 128104984289417) (lf 819734301850910736) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178595473) (lf 1080987067414872160) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 122608298541094) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927820697673220230) (lf 954870334661230632) (lf 1071971073275052112) (lf 927820697673220230)) (node (lf 1080969475564830864) (lf 98967590469656) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901657) (lf 138551351492662) (lf 8120901657) (lf 8120901657)) (node (lf 8121147447) (lf 81372987424776) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 12885491779) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953567408) (lf 9150666008041444212760) (lf 12953567408) (lf 12953567408)) (node (lf 1876163) (lf 1080976068271767624) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 1144030866671910996) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 9150593959243499175976) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 1135043461646319728) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 96766955749396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1044928582776586282) (lf 1138823)) (node (lf 8412526040113556504708) (lf 864774701002719248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 105565331488822) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1004393985764278284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 1008885487811190800) (lf 96768432144426) (lf 10403029131)) (node (lf 130303739125901) (lf 954842291477479440) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 113262584037454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 14966718512) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10035389090457605750792) (lf 123156846370912) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 138550545940504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 1135039059707428918) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 1044909887320424456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 136352327729187) (lf 12282175639) (lf 12282175639)) (node (lf 125908377247941) (lf 918833291304992808) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 8265069198701746569292) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1071944681774759950) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 13154648132) (lf 2483200005)) (node (lf 31338833174565) (lf 7822176171160722800656) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 136352328155256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 1044957718626762766) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743115) (lf 105564056256536) (lf 936853187909517360) (lf 95117487743115)) (node (lf 2886000655) (lf 9150512881256066826256) (lf 2886000655) (lf 2886000655)) (node (lf 974919) (lf 138552156782668) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 14966980688) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114909770817677) (lf 116560313475156) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802505322663) (lf 1008911879848591384) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1080976073640771660) (lf 15101305037) (lf 15101305037)) (node (lf 17114816747) (lf 8781289767206029213708) (lf 17114816747) (lf 17114816747))) (node (node (lf 119307817394325) (lf 136352529055816) (lf 119307817394325) (lf 119307817394325)) (node (lf 40136939708425) (lf 927847087629516840) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 8265096221399022469198) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 936853185627815950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 8560081973902582349860) (lf 11208302727)) (node (lf 57728186064937) (lf 1144008873016803344) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192781) (lf 138552156717132) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 1310803) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43431850270727) (lf 1143997876692082712) (lf 114361155321906) (lf 43431850270727)) (node (lf 132503030833321) (lf 9372062961325334003728) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023575) (lf 138554572701808) (lf 2023575) (lf 2023575)) (node (lf 139104664461525) (lf 6124958618387998687240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 1007667) (lf 9150512885654113337368) (lf 1007667) (lf 1007667)) (node (lf 123709622460577) (lf 1117015865776078944) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204578889919) (lf 93467883945996) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 19193315342) (lf 1008919579315667022) (lf 19193315342) (lf 19193315342)) (node (lf 5302214667) (lf 8855355982071061905448) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 9150666041026793046100) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 1071944682177413140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 756694357259911184) (lf 8781442903887011250214) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 8264961079325340647440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353681) (lf 1117024660526923888) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 1004399485335765034) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113259295359110) (lf 138549740724264) (lf 15973466222) (lf 113259295359110)) (node (lf 11289920813158002606098) (lf 918828892184739864) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711950553) (lf 7822338321638029361206) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 1044923083607834632) (lf 16712130791) (lf 16712130791))) (node (node (lf 810731505810817156) (lf 112163071557699) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953452704) (lf 9372062965723380514840) (lf 12953452704) (lf 12953452704)) (node (lf 1892547) (lf 1080977167783411784) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 127552744914956) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 138553498271779) (lf 1466531) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 1135039058767904808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1826899) (lf 16040960235) (lf 16040960235)) (node (lf 3490127) (lf 8560226080294565445652) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1044931881311469616) (lf 1204363)) (node (lf 6912663591) (lf 7822104113566684741648) (lf 6912663591) (lf 6912663591)) (node (lf 12322785372643846045710) (lf 954863188104085558) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 130307900154029) (lf 1071979316256817164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 1116999919636250640) (lf 11408965674) (lf 11476787339)) (node (lf 130303739076749) (lf 138548129366032) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 136352328220792) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 130856849883192) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 97316511015053) (lf 136352529481848) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 7527091320773662916632) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056395) (lf 1144052856032051254) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 12751798280) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253401) (lf 16913006627) (lf 1253401) (lf 1253401)) (node (lf 1026932878448541828) (lf 138550546071592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 9150539935839179931724) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 7674593210272011567118) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1099005863165591656) (lf 10000343173)) (node (lf 26940786663433) (lf 1134999474738102288) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 113261241024584) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856897103) (lf 1004399483859370004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112709673787525) (lf 918841536568459288) (lf 12752126000) (lf 112709673787525)) (node (lf 1360113478563840014) (lf 8855391997673941401616) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 1777875) (lf 138552291000398) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 1071986468652433516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114910844559497) (lf 131954483036272) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107986125593821334) (lf 1144019868669952024) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 954876383585796174) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 7674512144379207122956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969714099905612644488) (lf 139651063988296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 44535120437257) (lf 1116998271979421736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9371900865823608832078) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 7674728318260832927758) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 104464610951204) (lf 13355835527)) (node (lf 92919941079177) (lf 927840488949137424) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 1117005968829251662) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374758) (lf 1004399484933111844) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 122891) (lf 98967321116707) (lf 936856480001851448) (lf 122891)) (node (lf 106114751733905) (lf 864783497632743448) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973385289) (lf 139654889635966) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618513108) (lf 639585917635510280) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 12886466742) (lf 8855392002071987912728) (lf 12886466742) (lf 12886466742)) (node (lf 1013431976714698912) (lf 138554572800112) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443547838) (lf 96766418878476) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454609) (lf 1144027568137027662) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758980235) (lf 8855364989270316662824) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621465828) (lf 9372062998708729348180) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375433) (lf 747678905762365460) (lf 3375433) (lf 3375433)))) (node (node (node (lf 92919001325701) (lf 98966986424336) (lf 97867675353126) (lf 92919001325701)) (node (lf 352267) (lf 9371765723749927010320) (lf 352267) (lf 352267)) (node (lf 8855446076609906966672) (lf 1144050656337707128) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111225344864161882050265136) (lf 1004417077522071594) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44531361898509) (lf 13087703212) (lf 130855037943876) (lf 44531361898509)) (node (lf 819754100241744018) (lf 1080958478770372632) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 761931) (lf 7822347328837284118582) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 6494001586253917896712) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813060) (lf 113262583201859) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 614467) (lf 105564660367400) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 138552692867144) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 7674512145478718750734) (lf 3293453) (lf 3293453))) (node (node (lf 10773348921001831055364) (lf 1144037461594194016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 1144052855092527144) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 1004393985495842824) (lf 16846282987) (lf 16846282987)) (node (lf 3424597) (lf 90170691354660) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597587) (lf 3162467) (lf 11946688562) (lf 1597587)) (node (lf 127005875298439) (lf 1134990678644949008) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967755) (lf 138550680322102) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091597) (lf 1004393985898496014) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 1144021517400522768) (lf 12752076842) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 8265060158517142978576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 123157382692936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 130856850538606) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 139651064365182) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512781245968695318) (lf 8855256894083166552088) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810525) (lf 123158187999304) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 114358336749576) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573011789929414664) (lf 139650862964862) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302198343) (lf 7822239234749645635624) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 9150593979034708475980) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8781415869095107444750) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 16375873652) (lf 11074117765)) (node (lf 57727112241161) (lf 105564660170768) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 136350985551944) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 122606956314666) (lf 7584211023) (lf 7584211023))) (node (node (lf 918813498284261508) (lf 1008913529116033048) (lf 114361021104176) (lf 918813498284261508)) (node (lf 1450033) (lf 8855446040869469945872) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 1117009267901005908) (lf 1777815) (lf 1777815)) (node (lf 139104664576181) (lf 5460866824533992112136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638247921714299016) (lf 16913031348) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 66524279136297) (lf 1143997876692123672) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 138552291098702) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 936836692819181580) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972865490711117960) (lf 1008918479804039244) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 99135164195684672269221896) (lf 927833887450136616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 9371954909019137376334) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 114358739402766) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3441023) (lf 12752027684) (lf 1122313)) (node (lf 128104447402121) (lf 1116991673299042320) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178595533) (lf 1080980470345105492) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144045712696983758) (lf 14966620196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647183) (lf 105564391890984) (lf 936856487383924804) (lf 647183)) (node (lf 864788446778294416) (lf 8855193843688383250456) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120967257) (lf 954868686333313078) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 138551552819254) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650863194294) (lf 8855446045267516456984) (lf 139650863194294) (lf 139650863194294)) (node (lf 106994141370981130044981282) (lf 139654889734270) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 936853185493598220) (lf 3162371) (lf 3162371))) (node (node (lf 123158188531856) (lf 1117009268907638868) (lf 123158188531856) (lf 123158188531856)) (node (lf 1679437) (lf 8855392010868080934952) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465768) (lf 9372026976508780085344) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342667) (lf 8781397857995132813332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 756683911430455428) (lf 105564056190992) (lf 936853187238428710) (lf 756683911430455428)) (node (lf 1053936882281627786) (lf 954868683783176208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 942163) (lf 954863188640956470) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 14966669354) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 12886310979) (lf 130857453863016) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 819754098428919832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007691) (lf 9150539923744552026166) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 91268592222216) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 123158187999267) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 1008900885806055464) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 138553498271816) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 747685508603494414) (lf 3522833) (lf 3522833))) (node (node (lf 125905692598437) (lf 1144046259834699888) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886822541) (lf 112162267037772) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 1004417075240370184) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 801732003874881574) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1204357) (lf 3473755) (lf 11141382182) (lf 1204357)) (node (lf 8412526040113757855906) (lf 774702708455309328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8707854109071898132620) (lf 136351522848888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639371844329750628) (lf 14966390792) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1006739467) (lf 954870333050617872) (lf 114360350015526) (lf 1006739467)) (node (lf 130304007577771) (lf 1144019868133081104) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 1144014372990861366) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 1044957720908464176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389073414974177288) (lf 113262785298510) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517749035156) (lf 1008905282778824728) (lf 99517749035156) (lf 99517749035156)) (node (lf 2056413) (lf 1135030263614275638) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 8560081958509419560968) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 450583) (lf 131954281570416) (lf 450583) (lf 450583)) (node (lf 46734143692805) (lf 819754099502661672) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 1144050653250650184) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 104464343220238) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 1556640) (lf 4630585349)) (node (lf 1035927981061849222) (lf 864783497095872528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297862) (lf 116561118855252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 104463134777358) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167521805) (lf 107214464548888) (lf 104465416257584) (lf 5167521805)) (node (lf 3288653839) (lf 7822347307946563190800) (lf 3288653839) (lf 3288653839)) (node (lf 680007) (lf 954875283268862028) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 1062972121565462608) (lf 16846315699) (lf 16846315699))) (node (node (lf 97316510998665) (lf 112162266964044) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 918839887301017624) (lf 105015642841239) (lf 105015642841239)) (node (lf 761941) (lf 927853686309896268) (lf 761941) (lf 761941)) (node (lf 16980599027) (lf 6493893502061884063756) (lf 16980599027) (lf 16980599027))) (node (node (lf 84122774184073) (lf 116561319460936) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503777927) (lf 9371765736944066543656) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 9372026965513663807564) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 97866064740366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 91270471270436) (lf 1006706695)) (node (lf 57728185999397) (lf 1080958478233501712) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395977) (lf 1008918478260535372) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 127557510103144) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1171471) (lf 138548666195992) (lf 1062953977610338354) (lf 1171471)) (node (lf 1369155862660448272) (lf 1135039057157292048) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1826967) (lf 138553498959968) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 8559919828922833928200) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10109185075051545919507) (lf 918841538581725238) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1405189058262908952) (lf 9371864807339775852568) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 193520556769360) (lf 138552693751892) (lf 193520556769360) (lf 193520556769360)) (node (lf 210015244730478) (lf 8560036924712169029644) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 19193315342) (lf 1144026468625399884) (lf 19193315342) (lf 19193315342)) (node (lf 5302231115) (lf 138549739978792) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 9150593983432754987092) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326265) (lf 87970862792724) (lf 3326265) (lf 3326265)))) (node (node (node (lf 40134926082057) (lf 16913031203) (lf 792724797640802342) (lf 40134926082057)) (node (lf 792726454291169416) (lf 7527091316375616405520) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353741) (lf 1117015864433901664) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1004417077253636134) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927820697673220230) (lf 1008913530189774888) (lf 13960200272) (lf 927820697673220230)) (node (lf 8855301943827363070096) (lf 819749700382408728) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101272277) (lf 1144019870683217974) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 792721504474628104) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235077) (lf 13087801416) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953567392) (lf 1135039057694162968) (lf 12953567392) (lf 12953567392)) (node (lf 1876131) (lf 1144026463994478664) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 107761535320076) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 1080987068958376032) (lf 1351843) (lf 1351843)) (node (lf 59928820162573) (lf 1135030262674751528) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 9372063014101892137072) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 97866467393556) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 11409817642) (lf 1204359)) (node (lf 1368103) (lf 684626313029550096) (lf 1368103) (lf 1368103)) (node (lf 61028331806735) (lf 100067101442102) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 122604942196748) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 855781797144182826) (lf 11476770955)) (node (lf 97318390243469) (lf 1008885487811231760) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 116561118920788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 122609505796152) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389090457605734408) (lf 123158389948512) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134152566636692) (lf 1144013271600185368) (lf 134152566636692) (lf 134152566636692)) (node (lf 1826971) (lf 9372026953419035902006) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933528) (lf 9127264264) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 136352328081528) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 1008905283852566568) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 8855365009061525962828) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 1098966279539032078) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1044949473497514064) (lf 4630683653)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 16913006764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1071979316391034894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787531) (lf 105563317362712) (lf 1044939578966605872) (lf 112709673787531)) (node (lf 7449436199) (lf 1135020365459341328) (lf 7449436199) (lf 7449436199)) (node (lf 581655) (lf 1144026467618766924) (lf 581655) (lf 581655)) (node (lf 66528306045013) (lf 1062977070374420584) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114910844559501) (lf 116561320247380) (lf 114910844559501) (lf 114910844559501)) (node (lf 855784546461073558) (lf 1080969473886650392) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 1117004870659801164) (lf 16980386013) (lf 16980386013)) (node (lf 1144052860663513322) (lf 78074720927756) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 119307280490633) (lf 16912769096) (lf 119307280490633) (lf 119307280490633)) (node (lf 44535120453641) (lf 954868685393788968) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 8855392031758801862734) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 1044939576684904462) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 96768029491236) (lf 13355786375)) (node (lf 57727649128457) (lf 819754097892048912) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395921) (lf 1144026467081896012) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 1728672) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 139279) (lf 1144021517937393688) (lf 127555295051826) (lf 139279)) (node (lf 106114751766673) (lf 1144052853481914384) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002143725928598) (lf 1144046258828066928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664461493) (lf 6272532570977943535624) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 12013723795) (lf 12013723795)) (node (lf 1007659) (lf 1135020365996212248) (lf 1007659) (lf 1007659)) (node (lf 1013431976714764496) (lf 138553499058272) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204578824383) (lf 792710503989641228) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 106113677861009) (lf 1117005970372755534) (lf 106113677861009) (lf 106113677861009)) (node (lf 99740291179273090748661770) (lf 1135019267558309928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 1135039061720694868) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 10738630676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92919001325703) (lf 878294295977984016) (lf 96768163708966) (lf 92919001325703)) (node (lf 1044931881915957384) (lf 8855256889685120040976) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898670284) (lf 138554572636272) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722499121) (lf 122606955462698) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 138551552704552) (lf 8560226106682844512324) (lf 1187857)) (node (lf 100617462112403) (lf 927836091439497240) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101272217) (lf 8265060179407863906358) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 10738532360) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 112163273834572) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1597507) (lf 1144052854018785304) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1008922871206674504) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 134149814779916) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 138553498820704) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 9372026945722454507560) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 1004379691844468744) (lf 16846266603) (lf 16846266603)) (node (lf 3539279) (lf 127553281785876) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1071953479075741744) (lf 1335435)) (node (lf 100616656707719) (lf 8264825971336519286800) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920481182758551566) (lf 1008906383632629814) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104396091621) (lf 14966423564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 138549405024272) (lf 936853187506864170) (lf 13624270987)) (node (lf 792728653582860428) (lf 1143993478645612560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 16913006772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085497268139327664) (lf 1728568) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114908697059469) (lf 16912842915) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 7600878297068635340824) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 112163071557704) (lf 1663131) (lf 1663131)) (node (lf 136905708339416) (lf 7674728314962298044424) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31337759301641) (lf 16913006755) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026937276495052932) (lf 1144013272673927208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 1135023668020805708) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 8781397854696597929998) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 15570567272) (lf 11074084997)) (node (lf 57727649128487) (lf 9371702673355143708688) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434573) (lf 116559775957064) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 1062972117538930708) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552868493) (lf 927848735823216664) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 1360147563826987046) (lf 9150539902853831098384) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 1827033) (lf 1144027567130394702) (lf 1827033) (lf 1827033)) (node (lf 136905641320661) (lf 1099008066416705644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114910844690577) (lf 136351522775160) (lf 114910844690577) (lf 114910844690577)) (node (lf 1107989974220062870) (lf 954846689523990552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 1008919579114340430) (lf 1843423) (lf 1843423)) (node (lf 139105000128748) (lf 81373255860236) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 972865490711134356) (lf 927853686511222860) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57729259970569) (lf 138551351377960) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8855446074954330406990) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 8781532962685419290638) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 1044925280483213348) (lf 11208417415)) (node (lf 128104447402149) (lf 954862086713409552) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 138552290934862) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796814) (lf 122606552809508) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5301723147) (lf 98967322124328) (lf 13153894456) (lf 5301723147)) (node (lf 132504104607913) (lf 7527028270378879615000) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901717) (lf 105565330669622) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513076) (lf 7674485120582419595272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704425491) (lf 1080963973643788342) (lf 5704425491) (lf 5704425491)) (node (lf 139650863194294) (lf 9150539907251877609496) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976446263456) (lf 1144046259633373296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555359906676926) (lf 855781795130916876) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105563922038928) (lf 1008922875703066708) (lf 105563922038928) (lf 105563922038928)) (node (lf 15772278987) (lf 1135020367069954088) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 1144052858045317204) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408201) (lf 7231871355800711905300) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92919001391241) (lf 107214464483344) (lf 104464745168934) (lf 92919001391241)) (node (lf 876587) (lf 105562780532752) (lf 876587) (lf 876587)) (node (lf 1080987069898670224) (lf 139654889570430) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312605488510795824) (lf 1044957720505810986) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175854089) (lf 107214598930486) (lf 8781695128555888640080) (lf 26939175854089)) (node (lf 1089971177462849698) (lf 1116987275789402136) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1007709) (lf 8855364996966898057270) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 747672308692598792) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 113262785462350) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 94569274867752) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1144030862041055304) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 8781316789903305113614) (lf 3375377) (lf 3375377))) (node (node (lf 1315106069256880132) (lf 1144037463741677664) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871693) (lf 100067639132214) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1004396184519131144) (lf 16040943819) (lf 16040943819)) (node (lf 3473749) (lf 1044925284241702948) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 107762877497400) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 9371630615761105649680) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405666967751) (lf 1144014372453990454) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 1004396184921784334) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 878294296514854936) (lf 8560226092389193351210) (lf 1155085)) (node (lf 1062946280693858444) (lf 8855355968876922372112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 131953475846216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1728702) (lf 16577896691) (lf 16577896691))) (node (node (lf 97317584773263) (lf 107214598996022) (lf 97317584773263) (lf 97317584773263)) (node (lf 93696104703966975552176150) (lf 9150404799263056248856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321749) (lf 131954281152584) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 127552476479496) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330573028832560988180) (lf 139651064529022) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 6912811079) (lf 8264961092519480180776) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 1135030265090670668) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 7674638246268285353998) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 31339370061861) (lf 94567664254992) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523123217) (lf 16912842824) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 116010289201200) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046280383705464964) (lf 1080971123154092056) (lf 8781695110963702595632) (lf 7527046280383705464964)) (node (lf 3288670225) (lf 9150593946049359642640) (lf 3288670225) (lf 3288670225)) (node (lf 1728711) (lf 138552693653588) (lf 1728711) (lf 1728711)) (node (lf 134706483601589) (lf 720652915320127496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850316) (lf 139651064430718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136281) (lf 7822338305145354944536) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401323098192) (lf 1144027567935701070) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 139104597410012) (lf 1044923083876270092) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10403070090) (lf 1080976073842098252) (lf 10403070090) (lf 10403070090)) (node (lf 99135754527523827993837576) (lf 954855485617012776) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642343) (lf 9150666037728258162766) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 8781695092272004923406) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 7674728330355460833316) (lf 13745036271623)) (node (lf 97318121808009) (lf 138550545874960) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858316945) (lf 1117009267364134996) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 1004396186532397094) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 107215269986344) (lf 1044942878441013316) (lf 113809185431691)) (node (lf 1080969475564863656) (lf 9150341748868272947224) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510288921) (lf 1008911881861857334) (lf 6510288921) (lf 6510288921)) (node (lf 8121147507) (lf 666607515399782408) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516071190675) (lf 1144021519950659638) (lf 99516071190675) (lf 99516071190675)) (node (lf 17047216310) (lf 9150593950447406153752) (lf 17047216310) (lf 17047216310)) (node (lf 1892581) (lf 927853678659469384) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 1044939576550686732) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453030032) (lf 138552693514324) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535388921925) (lf 1135023665604886568) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621449384) (lf 1135043460572577888) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375437) (lf 91269397528596) (lf 3375437) (lf 3375437)))) (node (node (node (lf 756688309476966532) (lf 107215269789712) (lf 1071961176059789350) (lf 756688309476966532)) (node (lf 1053936882281627786) (lf 1008911879311720464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 679955) (lf 1008906384169500726) (lf 679955) (lf 679955)) (node (lf 132507192107217) (lf 1004400585250062384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 13087801516) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 105565197107224) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547454173258) (lf 1135023666544410678) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 66528440393785) (lf 7674611221371986198536) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691192343) (lf 123158188548192) (lf 3691192343) (lf 3691192343)) (node (lf 46734412161093) (lf 1080958479844114472) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1144037459110920264) (lf 7315726437) (lf 7315726437)) (node (lf 3391763) (lf 765699907113009166) (lf 3391763) (lf 3391763))) (node (node (lf 99517145063557) (lf 138555109695608) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306960629901) (lf 113261778665550) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 1044957718224109576) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 91270202982438) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p37860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1344928525b82b2067a92cd25516fa14dc91f52578182029c7a052558eca2e04929c4dd24a3148c927c543249b203c925c8590f36442a924c3d1084d491e26e92458a46150a921c6e523b71c843a291db0a8549062368554a47f46ac5c1523d82d2126a91dc4e10b821c2a29fc4db08a614fa91cc5b10bb13bae0318eeaa46f024400f52358cb2392a919c4650859477e25683c091a314b4233854e8ecb1d945c291df11a22df427687130dde2dcc918d10b0f462064430922f8e42474a5bbc5cf16ee15ea916c3c1241b12bc0ce51dd8f361e7442c88550f221fc440281c523ba123a468c8d115a22dfe0bd8523244647425bcc06303392dde30687290e6928862cb820691a32e0c8ef84f10e261bbc5b98b7522161e6c42c880f11a2074c0e78b7d1442148c5bb88d389b611542a048d1a3be13c438986ef16e61314885879b10b220bc37487110b5a16f45ba88d111a646ec5be836d0e6e0af430086110d162de45bf920d0cf5468624091a0a45714cc24d52298a464742913c63b0cf146162409184a44b483c8e85223903607243d2c7cd0f49488629684690aa1487e28c8738a43b21243dd521b8a46137c8e8819f2433204c90bc8490f11485637686e90af5484e259878510b21fea41dc841107548462a0920f901e47a642c817b23d148362238b76a3d747ac3cd520b8e5a1cac2bd5209890a1cac35447658dd614ec8ef8b830e4a1cdc3b28752a40f1204298849aa40b120424d520388be0f442015201878a102224bc481092d47fe40c8816a32314d42f6867d232147f60a682f481071c9439c40818102000c04151fb8a5e1ce28dbc5cf236d1d9638885ab0b221d928fcc0cf039947de3188678a3eb16f438b51f38d721b242bd51f18dd614ec35a86c10e4a1d4c8f7c6450c9215ea8f6c4f1036d47ae42c880ea3d31e6c0e451e78dba1c5a8f2c543101e21648f1c79b10ae46fa8f0c4f12369477e8ef8b70a39f14dc8e751df8d8a2e0a8e1c4d908f6470a8eec3e309fd476e40791d990b2215a8ebc0f10389475629a861d0e75474e3738744a3a3137c2a151cf89d214ac2a951cd8c761d1a8e5c537237547261e191c78fe61f5e42a87d68feb21243fa51c588f6134c24891332219470e248819f23831fcc42a8786a37f07242588744a37b1fcc42a879ca37713b48d551b98b561d4a8dbc6eb0a7617242bd872d0c8a1d4a8dac18d036d46ce24086c7226a15ea8d8c6b50d8215ea8d7c8190f4546b637787128f2721543c951ab8a5e154a8d4c4cd0e25469e40b8819109946960c686f70665468e29d86eb0ea9455629b9154a34314cc274849aa33f1bac8cec6cb03eb13a43894031806207d28cdc5bb0b72133a8ccc5f90ca9465e2ba8569009a088a3c6c84d10321e328cac5910bad464e2c985d6a3231644317427f8be6023c146827ea2f316c48bc518f8132146a062c2db0183030400280c4a31b17cc13d518783da461a8c5c5ed0539451625c84bb228946262d58654a30f0534181915aa30b14ac24d43ff8006038a1fbc3f707fe146a8c1c03b02d946062f3860aa2ff16b42bd45a98cc216a28bec1ed0ad215c4113800f05f945ee0f0858d03e50576245815c907f164c2ec47658cfa176238cc765107d1c4638884bb0e3145e602982268ee3214c3b851778a6a1ce23c7c5710ca91d763ae800087330ddc1fe83988ed31da43c751758a2a101a2d4c5e30b52181c2ae882510a2207239bc7370a0e1cfa8b9c055099d45c61bb8398a2df0164267516d8b5617628b5c5ab0bad20f6416883ca2d3014c111515983ce4562415c7651055459e0f380450b46082a411c55d0eca208a8b2c62b0be317bc2f8851a843b15ec00f821d0af6007c37c840b83220cda129c25303ce4594104855f0ac2102a8b2c003000a088c2b4827ca2c70ddc02285a3072945861bb80450b460e5a205c223001a09f2202c40b0a0a10123bac80d0ee9457e41487a990821ea28aec589005a07da8adc6a305f545662d086a305f6001c1065157855a3b5a8aac52b09ce15428a9c77722a321643cd4aab8b2a175254fc59b0e6903ae259879f10921ff2074c0e9001a03aa54cc6a306021b62545ca8b153e2a64224843315552a2e8a88a99152210dc5455151a2a2359421c8d6ca2a311442228d5ea29f0cf41a08b10953f115c225843f1b1d2a6654c8a9f087a2a228a6cb810b8a30f28a5c6a30b261b528a4c0950be60a028a3c5b70bda19728a2c5370a9a1d4c28a84268fb7212c2efc8350fb517762ef855f0bb9450e1618c2aa28314dc24084e7099d44fe29b84ed0aa544f629b845b07a210a289dc08f050a02ea89cc5f90cad44de32991358bee17d428d5133902244c642a87f2a25f149c24781c5225b1fd44248794a257148c0e2854122531e4c42a8810a24f0f1c1f647ed87b210ba3a6c53b099e1d3428d47678ece1fb2892c1690371448e1e884009deb3bd4780823b1e0d196e2fc82808cb3196c2b48658a243068488fc79b10b21e1288ec4f10375446e39081cb22331d140dec7a3103221820d9c1bd097a06ca88bc64f01cd44562c985d48c231844889c6230af5444630986250af524e649c89370af5443e272833f0e0d4436269851f0a85442e0c381c8a2131164883c4df0a8d441626f853e81230234048851aa207053417c510183c207d287fc03b0179) (ReplayFast.packedGroup 6 0x30a461884ed25f62ba4271833b02fe46843c2885790b2215c9174b83a556123c61484ed0a5e14dc2a782e715d20cc42368467184228f40408c230182019c0538ec8891f0b9c57492ab0662148c26f848f18562e0c2748c271842056403384530b8a441440988490fb21e249164b8386624aac173848f18563c0c61886eb17053c0e57492290fe7203c3f3c85910ae1e6e39091cc891f2ba4291879b186214ec39286eb0ea618c43268c250fe613a46138c2108760e74882848f101e13f442c87e708251fce37588ff11f647c4389479b95d2137c390879b181a4b742748c27184211ec0ac848f086210ec2238c2518460f4429a861d0802101c1be809f225d123e0ac847b09be148c882912b101e204442c885510061fcc27f8491091e0f8c3558c231deb187439b47b98dde1e8e36287128f372ba419d87b885cf0b9c95586eb09e22e0a173c7a318564aac278833118624b8461485372376074451e82e7058a308403285c525ba14dc8dd81d1147a13c4297854f08620d646068f03221606ac3cd8ef510b2309c26a92e2a5c3148c8f2c72123ca129425191188f474aac27888fb11fe0cc498587a3185214dc29791bb0a9e07449708a3ca61713c429d87250dd647c43a992c90e1d1e8e9558c31184213c43d192fb981a4b763778b83a55a1c4a3d1c4db0e42148c0c386e722161e6c3ce879f0f46216442a88491032203c40287fd10c215045c1874b086210ec1e284f90c62309425985390736109a966c6ef0e2d4af63628710a5570cc461692ab2579480633884130c024802955cc2d06624b3461485370a5e4aac27785530a9e07442188a3d25ba30ac16292fb184a034461092eb80ca4baa97dc331147a30ac16282e708b6177461180c1014e3d4a966c52309ba4c14618853b0e4a4bec61585c30a86205c40c884d106e4c0c60686f70ea618c416092cd0cf14bee9828c3109ba1c949838c2526121e6c42c880f0a8210d497d530981ba072a983c53b0c9a1d4c3ab86f706a94c1626e872123c94c0e19e93018dca1c2a97fc5c700ca0dfc1e14b838a4613fc23d8c2717062fe297ec4eb17054bee8ea8c22a5f30f1c21a84dd0b8e0dfc1ce83bb25ef105495887d4816b02d400f52f588f6123a979c5370aa6153c978c46d03ad4bbe258870a8f771e7c42487bb16e94bb62f69266a5d74a8c08687d910921de2974c5c30b8e30ea973c37f21e54af6574817b09ca2b4495e52e5873a0f023d8c8350f620aea971c7d50eee0f04086810f07360e7406380a7184a44f461152e1886211842338c21184a308c03280d1073a0f1c0538107082a4b7e9588776a50714a494152dd8862118423392dd1842309461187d501a20e74959c3c710b24aca96ec46118424a8c61252db89d23bd28c8d1910e6d4b6636286c318014b5e0f38308a5ab1c5c2d784cea5a71bac38952d186fe0eea92ec6c324b94b3e29a853318460dfc61352cd88a6308295fc309257e0c2a3b0c001101a1d825c1c6d117054966240853324b14b2e25881c8a59319f439b52c7949a029c62752c59476029c60852c3858219e2960c47b02aa124295fc04104114af60bd834123414aee36e86e5099e063460652b9899606d295bc3c10bbe1e2a95ac5dd206d1df63e6877ca5671f9c20a52b190b21f9a957c6c50e714aa601a807883471b84954419b834612940cd52ad8d8a2fe2955c5c718414aa631d86790e924a9e8ec882e9deb120477a4321894a128c19052a5814e10e408552a38b8e1384032839d087e0f02950c03f017520ce41a8832a35312f48d4529f8a6a187439a529d8dda1724387529b82fe486a92dc5350e6948f63c488492457204c91451a18342019c610511f8d8a2df639b8b7d0e253bd6361922a970b136492d4b83890214cc91e4b81a0d6094477a4b7d8c2e183490a47b98dce08440bf84df06421ee442c8785033e05540ac8bf9184e1b148d04b7584220c825b8c8350f612b4688f81c88ecb120491e433196e20cc45c28b8316e90cc65be83310eca2e043708b7503a62b4494cc17b252f1c8488c5295a4e61c1a949c6ab0e714a46407928f90b2215c3a2528d89ba148c2a1880f10b2215c945c6e125131c843a252878b820f02942c5330e794a0e05381c4a5031aac39b527f82c2007a91fc165003d0cc65ba836716fa14dc5ba8b710eca2e041a98b850dc21c843a2886110321e8c0e4817b15a213bc91f432f865e1334198527da3be1c1288cd1190391478e37b926496fb2dd45be8765170213745b885230a86203c42c91e3170a2e0e37b835324ca2e0a93dc18d09d606da932c53b24c9478e39091e289371204368849aa4f30f4423c52758a6e49d293bc42101d149d62778552a48314dc9205273a2622112938c07100d6007a937c2db06d91f2642a87c8a4db11ec1bf848ca4d721643dc5269a3b2210a3fdc8590ff612ca933c6f10dea15ea92cc4eb093549563558706a3a7217c3f5c8350fd52dce30e846b080d2dc65b9925916ea49545be81d315a22e0c3b28b81067e13940c391d3170a1c945b89260a3a71d945c0833f09ca061c885879b0f46216440c878510c2067c8e9871b16e14996392875496f7018c0d04b7182b22dc45bd92638da249762998738a4b32dcc3b28b81030e4964268925d16fa13bc2738ad116f60cfc0ac9261833e497e9258784a4bb)) (q (ReplayFast.packedGroup 6 0x4e5e2768556a72b0f1c20a539390a240c29c8c541226612429bfc5b7044d4ade95b81a090a34dfc5748851185a13945fc81db0a9611a423684630a9a308c6108c2b184a17041ce8c2f25c61e7c3ec83bb06fa0dfc61386d1092d4e3e24f9163061d4e36568819ea7171c943ab538982aa48149c3c6d117f14cbe2948159170a0dfc99748058ec220129bfcae910a230b42728c2f26fe076c297817b17f24b8c3cf9217033a05540ac8c270937139c24d538595a206829bfc851185a4dfc0ed5383a5c64e068d78861268d4dfe9b9937d95d205ec272847b0a4e05645688b8518424b8c3ce87a522624bd424883ad26f71bfc25953798dee1d529bbc3b10ff54dd62ca83948cc3198420951c1a38206729b9d371184d102e10b840aa6d34da438253718a56139c2a7536f8b820f0a9b6c6ab221d4dae02285a304194da625683baa6cf45444078546a6cb104c612536389ca151a9b0c64d26bf1c943a9535da6421d4a9a5c3c70825490e17f825706692146921930b10a24d2c614852b08d245749aac4e90e22125c90285d126a54d2e921934b09d24c2c8ae87110ba230bc96d853326a94d6e24b920502d60e529accae9095e05fc6068c2f0a664d64610534ba486214457484df0a46441440987d909d214c422f8c21184a0e749a5535989d21bbc5fc86cb092e1c541be85bd07754d5e8d98c28a6ab125c9a9c04307294d468ec87150dba1bac3fd8c3109f618ec3a1534fa5b630ba428d24309d246cc4288c28a69b1d7c055534b97f21b2c24b837d077616f43658710a6930f4421453478c761d229a2c601080d4d0e274815522ba48129a0c37f033a4cbe8e092f4a6371d743df5319a65e0f02921cc272486308c57481590a4e136497592f525ff47a43f852eb86fe3082921d24308d2076a921d1b3185213b4919c52d0a9d471631c8412a36714f40ed47738b2a0e423afc75f0ee546362958552a2bb1b2c5fc512f806a00e424c4b778322216602784ce90ab0e3424b485382aa1272428c52b0a9d21260c7801e908f0fac20992b10fbd2106278931a906b17245bb482d8d6e46ca413c4eb26312086278928e903f10fc975481d88f644ba40cc4d525fd203628f91c490171374921458f8a7248ca018c58f006120260f5918c85db07848ae41e583ca0bb21c4c37107110e2e1b8838a83e707840f941f783c207da248c47b0921123623d848c83e307840f847ff90321ffa3bfc8190efd1d7e420875e9007214c40147a790a61e9a403c853104d1f9641a87e48ef720d43bd478190921e020a3c849028d1ff642488468fbb21543ee476390aa1d8a3f0c8550fc11f2e42c87fc879f1f2c1e747d38f961f4a3b7c80d0edd1f0e41687c28abb21442ae475d90a21d722aec81d0ab92016410855c9007207c2ae44ff901613fa400c80709fd1ffe40484fe8ffb200c27f47dd900a13fa259c80109651e063fe84b28eff1ffc25943cf8fba0f3a0a3c781028d1d8e3bf814680031d8c000475f8ebe000299fc6e1252d4cf613d857104f24cee00a82faa21f1b9488751b98a7646e2910c53724414b3627892cca673075492051fd83da47f28d5c53b235545e60f49178a2d307a48b4514983d6452254cc5a11531456e0f6915aa2b30c048ac47ed8a721fb232dc1eb0cb508360f3820c8417079c105439186ee0e421cbc377072d1aa624286a882a7121c0a9420783ce081a104c1e7041108960f48224844f07a4113427983d609e22aac5370aa9154e29b85528aa314dc2a8454f8a6e153a111c1e9044508860f48220843f07a410f449f8902127a24cc48109311276240849c87b70dec1ed439386ee0e4a1cac377072910a629c84288aaf14dc2ab43a986f20ea2140c1eb050109ee0f5827a84fb07ac13e442b8a7210aa213c539084d10b629c842c885f14e4217475b8a761d6a3a9c53b0ea51d5e29d875685f707b417d42fd83da0bf217cc1ed05f10bd60f682f485ef07b417b510383da440a88ec18d22391d5629d87548eb314ec3ac53378e4a468a99ac35323c54826378920884ff07ac13f42538506094a999c18903694bfe22592fea6630014072532f8b7a1c42996c7130e224a743748b76a6571cb43958649236e47cc388521189be4842994c2f10af54c9e1e88406a64b04cc04053238b261b542b585d6a3731bd48dc53218d9a1aec8f7531f8c1a499a98ec5ad0bb51cfe30b86cf0e7d4c6e0db81b3099a017438a85bd07854c660db81bb02c249c294dc33b25354c5e04f8402a62b1e1c0bd819c91a314dc46847d7873a449c1de87d70fc14c4e2cb85d8a49313541e083c3073612b41ce837f0e863094611863108ba4922947c6eb0e261c5c35c91b6902f471c1dd4789a3a2205c4098819109221343c484e50682019c2e3928e8127024c0df5311a496210a383c33d0dca1c1a987c4e50682019c2e381a10f1a1c2a986c3d10a5a116c200530b85ce30ba97dc16924f54b8e0bd81c8a5bb10ec97252c988a619e2510c1e714414ab639487270af51f6642487d8a5574b24388522d8c2e48b23e6c72523a91e663e68798820b0704082528fa5de0682916c60d0af546ee2198c46a3431af436791ee9e071c2c9478842970714dc8d5448fa34e1c2a173cb83091e30a429b92ab09da14bc17387250dd61d4c95687350e1e16448b642e78662308417392ab091e) (q (ReplayFast.packedGroup 6 0x47dc217540789e206e2a02c0cf27330e749cc5403814e113c89545a38b4645c28a5c30722960c3aa00c4cd03754ffe3f58814a7fb12bc20a53fb886a4d2a9f8c63d0ce14d460ef9317831a2ba68858c0c862b17b431741df95d20c5451e81df26a24c5c61793f10a5e30842a9855500c6139c218846708c2309c6118c250a4e029c1bf87d6a31b139c8c653f9809a09a298bc315147a30ac98b845718414c5e617931703be4d442738b82a62f30bc6158c2718424fc45748159062a28f403181df26a2472c61685c12392308c293852f27f206743c3878b0f2644c42ef92f507820df41ce8c25038a116c1e89316a7f305ec57453f78a5a44fa9fac52324214f4605393d0a7e705fc19f8b84a7e3077c57484df09ca30a48e58c2ca7df0df41f653ed8fd6217c3a453eb8b56195a8e4c37f0a4a472497a53e981a2446a94ad29509214f9e3558490a7cb104c8e98742a78f05ec068819d2787485c9db53878ba61c427e2c39d01a23f149db51c1a38212427e2c7d907813cd6067810683bf0c5451e8ae91e6a10c47e28c2100c6138c61781df0a96153423384611846309405385290fae0df41bf9387184d4ece27186ab093e0df41e193b307794e2628a8408a6af00e403d531581a6041a7e2cf35062a28f457493570a9615346178fc518464f1c61684e52786309c29480a7271207143c98c2100c64c529c3d387092d495692a9204a78f3f146178f3526ae15342a5930b2786309c96d86c3092e010c38885d107294f0e574815909b20c5451e8fc51846029c610806327a24c527e2cf3526ae30ac2188315147a2ba422d8c21184a018c271839d1f8a30b42e083c10faa45449f14fc5985e3cd49ab854d0a963f1461386c3092e0fe439b4fc595d24d5c7e28f351842116c612839d09c60c5451e806308f64f0c36e86ef181a05fc9e353c3a6ae149c5748fc51e6a308418a8a3d00c615349e14f758dc23dd29f1c17b27c303440e353df89c60dfc0ac881ca7bb01ec007816ca787138c38986ab278612429edc7530c624f660e6841726831fac3d052c1a55a146a950c6ab2581450e2de83c09eeb18e43a14f35862a28f4574935726e2309c7ba8c23018205640538f349eeb0c549ab8c2f22864a84297854f09724dc45748a3d1842018c30e8f1d1eea00e401984049eeb309c5748159062a28f403d800f009205bc89e93411ee94f5e28a840727ab100401f8396a54314bc2a784b9184228f4225843f1846309430e83d1227a101c200808b2541450e18a8c2b228628f29e9c52f0a9d4f4629493cf8f2607129e6c6f305e21aa29e5c413279313f43a151439842115c8a14f35984e308c18a8a3d15d23084031844b06fe3b1479a8f63006a0e4a9e3d21303390f5e1eb8647084d4f1637087428f1b4e9c3c69300a78744c498a53c1806a01ea9dfc01502d94ef60198402a77715ac36a51c7a38e12329cfc18f273d4ee69588418a76f1e7c0e353b5a74e1e3488753b3895e1c0c0d053b1895e0ef29d7c6e10e894eb63218748a7570df42024423a26a108c1ed5301867e4c029d4c0d31f754e9e0bf833f03414e961ce8414a6fb00e41c9527d8b8249f28a1ca3d05c6450c85e5359858604329a0c0d318490c569ac8c2326a20c542188ae902f614a4617852f27263084616854f09c6139c613815926fa4d02424c19110914e8e8d781cca6e74ab48ea5359862a10c49a8852d272630b49ac9372a72713b42a753638972153a9accae909ca05ec9be815926ab2b440ce535198522dfc574534f82f6071a9a1d151101e150a98cc15925e944ce899848ca2bb148c2a18fc7901e45440e34fc582b2309c29893429f874bd4428d1311022150a41bc37f25ea0fac34dc7e50fed126e97a91311022150218ad393062a11b46158c210d3630b42e08463184a0e7457484e308d2308c428849b185e14bc5fc8817184e139c36891ab26b6125c618855f0ac2165431c86532065205e292837f102e4bd23b3c4130ce21c663b38836893730bc0aa852f02b2309c24d8bf88d370c5442891cb185d0c56574817b15d230a418a922326c50c5e1ce9286862b30a4616934f15d2137c88388130fb20c54613935918524d3c18a8c27185a2ba426f9393220e204c3ec880f26160c5c8ae8c2f0a664d5218bd15d1842117c612839d08d630ac29884e9092e0df41dd85bd26a10c56616852315d2137c9c9910710261f64408913109224bd43558c2106fe308c22f8c25073a4c645748c2d220e204489884df0a464bd498584910d5630841bf8c2310a223ec47f83b7062a0c5c0bb819702fe408460685cd0ba21bbc6178bf9259e4ab492183090e7a0bc43084317a61630b457484df2726441c4099217102244c4291849125ea30841bf8c2308be30941ce846b0b1611ec407819f0ff61a6c18b8c310dce1c6218bc6dd0d5630bc39287110ea6173432b85ed259e1cd218ad30b185a2ba426f9393220e2044898852309224bd461083b706fe308c22f8c25073a11ac2c5847b101e21447e38fcb032e17343fd869b062a0c4438c4315985630946068315062e3f147e1917d0c7a195c7e652018c7a48029a7d34f18594e8604e801ea69f05545748159269e309a1d6d1310f020eb497a539f85de054a3e3c59f07291c6698582290d620d1438c87c6a73b0f44213539b8a5e15529ccc63d0831) (ReplayFast.packedGroup 6 0x1234610d2730e0930363e587de97f31fa442e93ca947b1f643c083c102ee506247fc7ef0f4a072a3bfc77f10990b9e0ef941d05cd23ee9fe81c68dbf071c3d0863d0fd61062173c023185e14bc0ef81d1147a13bc61382e7184223442a78c2301821184053837f184a3d9c06883931e5e000c99842e783be008c61381d1147a30ac17381550dbe308c05388fb185a135c975881c91f70b9c0aa81df0046309c29381d1147a30ac36f8c23014e07143c89151018213bc8858c0d0dde509c38946df804630bc29781df09de153c218852703a228f447d88ff08b6308461284d501a24c5c3f884910d561ce439b87250c4630c4a0a911b0dc230b2173cc2b184e077c01181d1147a1b7c61180c1014e3cdc1738c2d18420dfc2e08f670ee63db2173c1df004630bc1738c2717f2074451e8c23014e030427786c5257a1ee49698f6f0ba20d64245839121c11b7e0118c2f0a5e077c277854f086211ec0e88a3d08b6308461284d501a20e748a18c2d0b824c5c3ea83c100ba1b7a98bc1df0046074451e92b128091b7e0ef802303a228f406884ef0a6e06e436f8177276d450e1ce80230a5e077c277854f0862504420c87e90fde1f643d2910b262e303402e9143259950a606781caa84f308c6138c2106fe3d9ca12c59f0721508e0678fa2909f1e944275129a252150aa10c6a10dad507e0c5807c8047077c011941d985e4bf45fc541b8c3a185c1ca541980ba06eaa0bc18d0375505638986e90dda18449c4d2ad0e694d963fe87d926d14d463268752a63f185c98f5349878e1f2a967c61d08d61a5a95dc03f0725492626681b6a40700fc2cf8396a24703440e55023873a4d2a614c4f111fb174c38b48f98a3e134c223837f09352146070801e904721442484385872e166c2034023870a05540118c211852309c28f84d3221a20443c9913125ea12441bf8c23185e4b3c30e8822870b30846148c270a3e134c0ef838511f2308c223837f0a82204440991310fb2123447e8c2d036601741e185c70e060cc403a8393203d23f66138c2111f2308c1bf8c290a3e134c2238541102244c424686ab10261f641c2884103bd23e61c28c211852077c47c8455282e28f247ccc2f0a6a008c30e8385184230a4613851f09a6077c2a0880f1022206c95891310efa23e4246837d0dc630941ce81b300ba480c51e9315013e448c20448f99852309c269851f0a82204c3ec880f23b2454461780230c3a0e1461081df11fa23e435592bb185a1abc35681b300ba4d440db84b70f9a30c437087210e8649242d4870320454c2e2e39302a57714d430e81df23c21cd46068725245e30c2901d41503bd448e1e28ae981a61052411c37d1852147c355848b038a027c3b6d3890e790e166148023070a0772371c45d22451b7e0ef83cb037205dc26192bb0f0117a63758716876344c40e08490870b309c886880f22a230840ef930b00ee30bc9018c2d07960e14218843b088e309461183d10c3a14d4203811308510e16613910d102244c45fc8c2f261608a407788130fb2203c8a88c210a3e134c0ef819511fa23e41d8838518460dfc97a83c30776056c0ab84af0742071c034876b01aa1d721c2d10d10261f643fe880f2562454428f84d308f623f447c861d08d614d43b683bb06fa0e1c1c284050802027c1e283d122561f2c612848b02ae104c20a80d701b61c142f480010dc61b7c411476d895e0e740e38c250d23031c9a443b183be30bc16c8077102244c440792b11842309c2de827103fe08041cb83b118460dfc246870321ad0ec62de82d903be01dc30e846b0a6a10043488f1d078a0f4431883b126c9008e6108c29184e147c2698c2b185e2ba461685c10a7e2044898876d147a008c0aa92f506fa0dfc9678c230a7e205441988130fb220443c9880f2562114ca0281c5184a027c1e884090c0219ec07e80f3078212bc8ae40239852309c6108c2b15d230b428f853f10261f643fe85c10046114c26981df036601741e183c1095a1c142458fce8edb30a46138c2118562ba46168c2f2832055498582290ed9506601181df282f06cca0ac0772615504e8f58540a68b01dc0d94ae983be13c40118c29184230ac613851f09a614fc408913115d2055424886ab2689504631886391862503e392940d8dd61d4a574cc2b184e147c29f880f22a2077c8f08ae8a407077c9858077262d06b603b81ba804730a46108c2b184e4c2c114802302aa06b46168c2f03ba1db626984530a3e1504408913125ea4b3c1bf8c2306fa03bc3b6912b184a027c90141ad984e308461484d31856114c28f8541102244c4011815509221aac0ef81ad2689502e20c80f70cf14d1696992e11861008e0ef930b00461dc603b81dc804730bc9858c29184230ac613802301de0772011c22908a6134c28f854110261f6440891310fc2203c8a881df032a23f447c9317185a008c6118771079712e426581b8804717041bf83c325ea12341dd802302ae1abc35683a1073e01a43b5875d0aba028c1e5860307e11dc62e08a3d08a6134c28f8541102a20cc1ee85350eda309422f83d1084e10a43188113268a19c23b6c5c108a6134c28f854110261f6440792b103be065447e88f9073a0eec1e09399070e011c06b80690ed61db43ae877102ae02ac895531783be4c5ca0354098ba215ea8fbc0c701ee)))) (q (q (ReplayFast.packedGroup 6 0x8c18f8f370c320c545bf890f121a513c63543e5a5ea0f942a0431582b2149c6328c71266a1c9460c817f062a31b419f93f323861e1c90b86ab0f2644c440992f50a821ce429a8c4907cb0f940e24315862a245e35592968c330c7c30c8af91e6e31bc634891718e650b6370910d101e4cae8ec9288922f056461f817b252e1aac0e487110f3e174c48b52d985b60d9248bc331242e019c0ce46198c322be23c5c6eb0eaa4cac3ac46199e6e149c18f802302b21e2c6378c69122e246463b86f706a61d543ac85070e361454395864d23de315c30c8541087630fa30cc52708f6203c40887cb0f2644c41e381c525ea313404f837d0c3210223c5cf37063e1e2a94dc5b1044d4a5e0ac852728f91e2e94b8c730f16307294bcc6f18d20564293910d102244c424886ab183a4a6c9c383308f1705fc19f8159243631a218fc023063e1e2c5788c61252e305499a8c6315e24b6462f936d8dc24e0a96cd2d923ad4a5e297817b285a317c372936d252e318a9b6c72522161e7c3fe936d0e7150b60bd8909121646f4a168c628f2b001403d478b80460c7c0ea87950f1651d4a3b947f2917281ca44c6e1290f033c88d547fa8ea07543ca948128ef2b44a15caf709da1ee45724ad189b205640bd8ad123821aac8eb92e3187a50ac3cf4ad189b205642938ad1149151d63ca933515f6056426c933502f607549f3ca4d27ce3102a0ac78522a250523c5caf900460c7c3ca81d50f1605ec99f879503aa292c8e086ab18e6475e27691aca38305ec26c81590a4e470424887f10ff245443cc91d7038d50ae90b8b788f17008c0bd84d902b2149ca158a4b18ee1bdc1a987590c6230fc22b80630b8206743c287870f1645443c98833038e07140798678a85731cc26c81590a4e2b4627686ef28fe1c4a3cac79515a22b9ca158afb28cf442ca32d1af10c251763739346a8af135441b542b8f2a2b4457388a3114246f457b84d70dca1c9429787390d562bac94ac5c126221c1292fc1590a4e51dc526925f23852b460ea865f15a24a4e26c81590a5e05ec94a9293181e4f9e0319354a52705ec26c81590a4e1b9c885879d223244c438d929309214a56a168a3aa37b14bca154ad182b214bc29381d502f646f437e93e7252a1c945689466a52b05ec26c81590a5e149c94a8c0f00c64a4c8e0529589b20564293833f0dca4a4c94a53e78dfa136451d9477149a1b9494a925f8e4a4a4a8dec17b09b2056443891bd183630f4031925f033946f60bd84d902b2149c0ea84ed237a4f9c9638c4f103a0dfc62051bd862a1aac0e491bd092121c629781d510e221cc5248a4d285713b4a15479595f207543ca8a4b02f63074a2b93f28f2b075463984ed09b20564293817b149651740e287910f2a454490b910b28ea0672a2eca4b02f6517488593318f3e485c998545da58a14b42a78c0f08b6018c9e38c12a7cf14b42a78c4108b6018c9e38c58863f008c79b945d27ce316c2918543101e476418f8c15266a1e6c631431f9e6e316c291946518be150c40987fd15e20cfc88786e526021aac2de85c30662300418f836121a5519662d865f28ca52169708c62a8cb4b6418a53e780465174a32933527ce2bcc57d87f322191f4e05380a107121f4c0005483807a02ea9f3c02328ba519499a93e716fe319c635948182f64cfaa3fc6ab28fb4bfc248547b8e4207141f187caa8cb4f9ca3254798b7a489e1619226a8ef28ec19f8a48a8eb018c6075465a8ca2bcc60b947398ce51c692f93f2a8df149c8f2546798ea4fcc60f545f8b221cda18ac7110e6e164439b87250dd61ce43a9853506294f9ea2e8f3727ce51bc579946b02f605642938c3925c61e743cf9131242e4bd40ce946728bd51be011933516fe51b69708afaa8d71b1460154698b7a0af433d53e78a4e51945798c1702b205ec885879d0f3e44c490b92f5033e0cec19893e728cf243448787370e2216442e692ad18721ce41bf8535188d5196886880f16fe45448858ae6a8c72bc45bf8c5aa8c30b541b2545d98c22be4a2e8c68a8bf019c198545d8a4e30fc2299210a8b731a4a2cd10b22a2203c91454578f0a45448fc5455a6821062a29c5050a9d51463628365288f511c39b544f8e4a47c437592ab0ea551368989217101e067497a83b5286d512e926910ca893117421554478d161c42a22c37b0a35510e2d086d4a8830b5c1b2543f81ba071aa1ec37d080550ee40d877d021950e61ce80d3083150de28f8540a86b19342135433a2a2203c46954318dc2446aa17c1bd0e9150b63739296a8571c94375875325a61c5c39d86c10d6a16ac8a15427a826442a2e8c5d10e21507616180cf021950560bd91f8a8231bbc96983530e2e1d543ac86c9280b16ac905478d80c617043c653fd8eaa1d6496987170e5a1cac9e5c5ab0b2615ea998c19d00c630fa98bd20b0ea54bae2cc86d8a4e716648a1c5ed0af50c7e4099217101e49ac0bf819f0342055402e830b04de0ba4107831ea1c30d4c90587549edf09048554f379e6e2bc426f8c5a9e6f13642698af298631944327857a985f166c1ca4c2d8ea618c447f84188fb7170427086e1078e0e7431c84130fd21fac51e885f09f61d0a173c3bb0fb61c120efc3a9099d008e17381df004613bc5c18c2e985703449d24c27891a1a6c1f94c258a4a449c34d848c9847) (ReplayFast.packedGroup 6 0x6fc28d40938126499439287570e7617b425d933725d62a7ca8086f5002e079c479893710ea187c3148933017a249c14b80a70592465446b85c31ebd024e0499519859e0d92049d2650e4a1d5c39d85ed09764cdc9758a9f2a0a1bd426484c10a76024c39287570e7617b499b92eb24ca0da40e788f324c1024e340862f0cae117c1e8851b012610a2a8bc45b0a9d54560e98b82aa2716841035507a6aa175a976d26509761c943ab933725d61cec54f92eca9ff499426084bb0e4a4cdc29d80c10a6a541c975526189761c942999261153f14cc3668a9f092d4986930801929fd5446934870aaa1f17e413d550d842241eaa85c06f003d4986299872524ce1b349308734aa1313742e1848f891e150aa7fc4bb2a025414933801329fd541e04894c70175498625d9261092e166ca8243f7837e0fdaa82c01b003a499aa81c59d040d5406004800b24cd53fe0b6801f06ee1262a7ec4dd0a854d76392853326b953ee29986170d9a1cd2a7cc41729ef13d42a054f58a421502a79c521089a1502a78c08b0179533603194cca9df023c05e54ed8d2e108434754eb8082127aa74c041008a1262a73c56d0ae6195aa72c5610cad538e11386f50b6e1d6a42bd22910ae203aa70c43b220d4d7639d935d0e71537e9118542a9bb20cc33b54dba622443a27cc7a10fd61e7c068839d0f0213e420a53cfa79e1e72a6cd3d10f391e36272878ca9af13f420954d58d46166436b5261892e498490254d3a2221cea353c2f70d4e1a943aa54d1a40a125c0a69261808605b292ac6e509ca442c3cf92610ffa055492a542fa85e442aa10d2ad2841533e00180bca99b029c2258106a9970f6400f54c9814e3d82802c2a72009531e01d803f09315316321839d078e4f92a61d2ad0e754d76392931f26b95306039806d003d4cc601e9330a97f022c07354bd8ac60bdaa5dd22f19a952e623290f0a0231c849485009a0220d2c80454b7812a196aa5ac813220d03861d280e10851208e0ac851f09be208aa59c5710db10f9626985230f3a45443c99131101e0f92889c5ed222552c629a86290e75500e2699402a95f18a420447d3814a1f4aa56c08f295700cc05e54a9878e105aa53c299294b0a7ca51c08f0501202e291880aa943187c39d549f8a5e4baaa4ec0cf0586042a975d2650e4a1bc439c92eb0e75471622483c7073a4712330c449078e198441b548d8a5a5232a4dc15909b24982a4cc4630aa9525e0c39475873a51d2a4ac4d709c22cda3bfc77f0e153cde2968f36a92705647e754918b8240daa47c61f0e6d52362348554a8ff139403193a6a8fb0dfc816547b8ae218baa3bc3db0a351ef68d787bca8eb0374a39d4550399309e292837f184d49860c39260a8e30a5c8a4829ea8df187c14f41498292064aa35c04128c71684106545f8c7643b2a27c5c10345513630f8298a71b05ec9c6542d808645c29e3c063278d4f9e2d785ad099d4f7e28f8490a7af11248e45389a7ae4e2426e84e509c22ce29ebc4d309b2135459c538996ae137c6e353558b26517a948d2910a814cc62ce829504194cbe29d835ea53b1b843728a74a5270dfc97a5269a34e150292fc6e10dca2c8a906c0d1188947762308554a387037470c4f6785920a7a79bc4670aa93cd6934922e988b3c8c76580fd1f0130de22c85448107008c18f808315e2518c0ea8a4318c2300462e8c3700c614bc39f8c4925c631143d080a708961dec79a4c3b8eaa1d5c378931f23de30963678736862b10d49084083863e008c18a81d501062bd457c852f18762b9457584d50a5e281c39f8c4915da03041c880a706fe112c6128f6308c22bba624c52f08ce18749eb91d498772bac50386ab15ca1cfc39b861d15da03041c88871814e0dfc7b346e38c3a1b8a30cc18723f1020e011831503aa0c7c30c8c3b10e2020a568c0a727bd21c6438948115a121c60bd933509b205649f340838106075494940838a5e0754438817b24be47043558c4928e2020c60f4c49810631d2438c52f0dfa13b49c9887123821aac94e871125a6173c344891b123a4e2261dc17b09b20564525933125c5291e0678fb28c3313640ac81d5148e05ec971879f242e06740318c3a862b0c7c0118619062a2bd4579944b15ce3124572933515f61b14a168af69893149c79b8af328962b9c99a8afb0e6e185c306861d15da443440891310f26203c23d8c4928f64bd2624caf311462284293815515ca0c2c17893050af62bdc2e48710920347aca1b43158c323cdc18a8c49238624048ee948118cd47760ac8f370a4e30e4a35890d121e1c442de85d30b92173c19892ad00ce4a7c623837f25ea1fdc3fc85df0ed248341df49019e6e240248bc5350c3a10020bac1591fd105c60ba800702e1240648b89010e6e1874a1681590a4e11ec625872123ba4b8a480c17b02b2245c38885d30662173c2e487370c1a240403393549203240c4808bfb255a4f342bd51c3a8de305ca39817f23860cec6018331252f1b149c351c3921a243c0ac852723861aac38885c90b9e30e4956932f253e311a624cf37063e31940ac852702f630ec971879d0f3e4544a2643158c323cdc18f8023062a312494b933516fe31aa94bc1590a4e2dfc487890d182e319c635817f067e1b949f9872523861e14355926b0e6e185c98f875323de0c7417492089893)) (q (ReplayFast.packedGroup 6 0xfde04983ff004249940058573003a15943789337266a0bf41fb92eb0e1218bc97c816f060d1c2639287570d020d92353c281052d0fde1ff802124ca1c942b9926324c1024e31487250a760ffc01092650982180400e801907ee1c948ea83ff00420dec1bb84030862024a2f0c8e5110e269c2f089ca8bef227c45b88b310d61786068881e863f13742f0854685f320cc40a409387fe00849328725003a1d5c31886f109764cdc99a8911122a024c17c836706ca498c15e831f1216545426b8527121e15042f0d4dd10290ffe0f680938126432215bc59b0b3e1cda08ac08f07fe02f2010c02106c9031632684710d2d00867b0809324ca1bd437886dd0e4a4cdc99a85e126aa008406285f7022a444416482cf0e761cdc35586cf0b420a7415b87090d4e2e345118937814e3db2384d0731e8e440c0e08fd88d4f14bc28e86a704223202353c6a70422320a353c21118fe31ec2268709045a418a2f3c0a704223d2a15bc2730e4a0af43ab8631266e4cd415b8936822b1c942f085f70bce04522fbc5350c461cea2f3c5e10e4a499425d8a9f20aa0d9a100c33125d2453463641158bc2008406292650de24cd45c986cf0e6e167410082e0818b1c9493284bb153e1d5c99b91d50c9a510434082d105b60cc439d87370a5e1b3c65040218e4a00848ea82d10189008639292650bc24d542be85611ec21bd437884c90eae045439d87370a0a1b3c2d085f705920b3c14286570042108499a86a70126424499a86a7012641d41568fa68043024c99a87250e761a9c29a850524ca132421490c3011641440109053211e07dc86387af0bce43144159092822b158431291130b32030439c8115025e14142148656840308047abc30f1267053417e45f7a4ca1bd426487250eae53fc16d89330cad17867b0809324ca1bd437887250eae4cdc99a9267186247bc2f085ed0bf21cec39b85330a5e14d42fb85d720fa3d5c17e8367002a001c82a905185c202f414e4f57a0fa3d5c86390510b1200a40fb87af1056182c1f3846f21853d5e83e8f572186433c863857f212620a43d4905103e6439c1239070a1cf08c40f950938afe19b43034f5788ea04bc7ab507d95320d9c8499055859e073c04145f7a4ca1bc499b87250eae499c2f6873b0a661cdc36c85350a5e14248f78c311ec2132426684bb266a0b2416a83670bee0c1412f81b9010517de1b380c10bf217dc82a907d060e439c0b28082a0fb11d42fc82fd002a445c545909720fa0ab47d650e7860e020c0af80e927414156041806f01d2016a7b0c09324ca1c943ab93351ec2191432785ed20aa1cec8be852f0a6a5184849c4751516430a7b0d26524ce1c9493284bb153e4cd437a86f106ca0884a7182d504b2000c0078f6120cb0bf41004f6186ce499426684bb266e527c0b981b903b124ce08a812f0851024e392875721ce17b47b0893324ca4cd404995012126538c8324093a1ce024c17486cf0b3a0c22a82c005002a05ba9c8c003001e05ba873c09312661c9439d8535266a49943ab8f610e6e14bc367939121261bc483281e920aa5104a718013186211dc8735391a126518482a90658696419282ac6f504413d8682a93911ec1465633e9194a7231c943ab893306ca543c9c89355193d4e4693287250eae1bd499b86810baa327a7b0d0551266024c93286f50e4a1d5c99b87370d9e424c1b28f6105aa0b6ca838c9ea277006400580c2a12707ac2fc913b04f93d8649987250e7614d40608757266a3d84a879092a0ab24cc3928757266a415439d85352a1e4e440608f6121274b14189834b21254e46499836520aa024c39b86cf05aa0cc411d823d0462417410480371e1541561b2893324ca1c943ab85ed27220b5482a539185d21c943ab893306ca17b4340809324ca1bd437884c10a76195c17082010c5e541429a83d10a3606fc00b8019186141569c88331047608c482a420184021b3c1845509a9ba1e82a80c0110026499a9c8c59d2a020822499c72512661cec9c8828706c9528e1648364a1cf2a2c873493392660d9414193918696427297cc29106c924ce04982e912661ccc184493385d2024c93287250eae1cdc36789332a0217e414e803b060d24ce392875712660a6414f92ed8bf2528a934c9e7135210f44e64f5fa2162532499c0930e6e1b3c17489330e4a1d5c93282c905a20b3c7af829d0bf2196c89dc01924cd3d7e99a92650dea088404987370d9e14d429786f10e4a1d5c89d80bd0032022c6188f5ea133134c9c84f5f951611d48509087055a3ef2499c535002e00240f381eb25ae1ccc14c829d059e02f2049c0930a6a14bc29987250eae4cdc499864d28820d9416882db066232866008a391806301c5fe8bff17f6034c97c4933812614d4499836505920b54a7f8b93947253245fe49339266499437a93372a0e2e4c64fc34b21312e4e99b8c9f19962e4c2e28ca0993f3d7c5c885c7193d3d7e2e185c1171524ce49983649203134c480493384e6024c29a87250eae18c499a82bd2a1e0b3c164828512651c2626e92690e1124de6418b870b863202499c2b718f6532452742b7a2161e845b882b6924f029c08748d7867a542215bc2b9056e033c1088a2281271c943ab873b01260d94143950e8127499439287570e7617b425d933725d62a7ca8284c10a76024c976801906f6) (q (ReplayFast.packedGroup 6 0x131c19982ef05e20872333c5390a7614dc5e992e117b1103e04385390a6e2ef405583dd03b204cc7428667126e103c6db4bbd8a6e03bc0ec45838b063a72472d05b1c9609a22c1c5831d0500c64728bbd004a14e429d85371ca2382407782cb1c2a354469b8e8d1cba3d1c3d387b3058e197c31c80309c2b14ec29c92e11a7e00945de8e511c120b2c0778e8d1cba3d1c3d387b3058e197c31e80309c1b18ec5ec4e098a6e07726fac223002615ea5dec1f911cb14dc5d8853b0cdf4b845dc466b86b60cca2c1c2ab055238a47788e6484b3096402683fd8b6e088a08bc2a50a7214ec74e82a1228e3992018c6591d71009670b80310a72009407780f720d1009670b803120a600940f887a70f6614e429d81170cb2197c1634117822e3ae2018c1171c2e0af45de853900620a6414b858301160ff40768df700a60a846fa45838a7214ec2c191470cd6387c1508e1c8cd70a8c71d45839cf20a8c71743fd8a7238da018c1171c2e00c41468e151bde14e429d91471c1a0a9c704809507f900c608b8e17057a414c5de85390a6e0a7c04780310f4e1ecc9768e031d6a15f471785830cbe19bc754812908ed160e06782c68afb14e41fec04901d9078629c853b0cb1045e70b905320e2045c2be403183c200c40f881f322f600b42c1858911c9045e14683fd0a720aac71880e901de045c163866b0cca3a9a719c53920d115f670b90710a720a9415482ab1cbe387c029808b01d90ff60f087b50f5200c40f881f3004a00b42be85830b1a1624472828d054a39cc7198e7b07fa1254a1648e591ca3aba838ce17057a2ef414b82a9055638347788e089c2f3a3483882851c2d41c67468ea10a7214ec75182cf05a20d8407492351d6f39f41588e309d4714ec1ad4e37822203a2472ce011c6e3adc751849511c941a60748e30a0b714e429d867d0cb1414e5de8e5c9edb18542bd4e4b8a7214ec7254f619ca60a9c72a4e4b8bf2392a73fc5390a7617e42d5865c977b2ef41448e169c17148c0e24bbd9c2e0a541478bbd1cfa382c0fc85390a1a14047b68e7f06023d8439e8125146a03445eb4e7f869639fa7b0cdf90a1a131c28084b705fe0c0471a873d1d0206e47b04f6d851e2ef470585391c42044c0744f6183322b825f0c80f1f4d2ef67058f61177a2f840fc92e10a7214ec5ec8a37025a02dc0898bd1086a38aa5f0cbbd1ec2382c0fc85390a6e2f4c517812d016e044c5e58e2b08662f025decf61052a07e40f385390a1a142c29b8be10e42072c3d28863177a239c5e9911b0dc22f943a386310c7217fc5f184c5096e363e38b87130b9247ca5dec1cb22a2203c29c911b09463db42a3845517792f8629c853b0a6e2fa45ec84431b1e2e9c5f09051901e3f668a881ca97c314ec29b8be91f4e2f842a384dd09be2fcc571831f8d960c7a6c7c53b0a6e2fa429c8bd90886131c25b910b0f4245443bd880f020e01747d38be11b1e137c8928ae29b1f14ec29b8be90a72363c5ec4fa789a650da7b6c4a30886151a7b0c2a31cf9392e2db865c9c770a9c72f4e0b83f2382c144828f1c7a39041528e4b1c820a8c1508e191c763d2e2db91689e8f00a40f84ef18a72025402980ec86370c6c7488e810486395a72cc4f10e2d0c6e18d8e87048e395218dc23f049a396218cc319048e09147894319a0b6094477841a7863612c418c4149834e05227a2c4ef03a248826c7c0d108864d9c0e54d6d8c861d1a6afc39d08761052650c9bb1372007a641c4ef03a606da63dc033022253c249bc9371aca10ec6c74c278b2616ac2fc91150d6e15ea4dfc44d137d2e4e21b843d1ac526fe22084531abd24de21a84471ad924562f6862a922313a429986c3092d23de32583a3084d23ae29a92c091cb165401c8396863f13c40b49207063e1272471c43926292246248912d2505207e26a8c268eaf16442cc870e8e87136c21d85408e130aac15990688b53136c2a3457f8afe16a2378c4a1095e1a0691185408c5f13842e093648bcf110431c85e70e86128c256854127fe104a2f3c85f10c21fac8ff8413094215021ffc639238a1b9c9f643f7a94a09ea18fc6ef031a1c540dc828b80724dd2049c5f30b3a0a2c3174021a66a4cdc39292650de20ffc0108565003a002c049873b0e6e14cc29785350db20c7ca20836505a20b6c10482fd07ee0c1a18fd265266e024c1ff80210e4a1cec29a852f00261bd436e9335063e0894a83851d001600641b28681059e02f4384875712b6270447585e711291d5e00c800b017a1d5c47194c910dd1d5e00c800b017a1d5c4ac887b128e170c49b47578032002c05e88d7067a26fc40f88908e13279c4f5895111ce170c19e821120f11a0628e8911122a23dc19888d7121d0c7e1ff802124ca1c94049873b0ae6006437a87570cae14d4a30852f06f6004c264831e87ef0554482890b121e500c43940938e4a1d5c93286f5012614d41ff80210aca15cc384862f0a5e0dec00c80130992195c1b282cf063f038c23c84288127499425d83f72a2a024c1ff802106f61c94300800b0ae600642b280130eae18c437a84c9266e4cd41b38365039e0af434080bd0c5e528c11291950cae038c2148431063e25644fc89bf11d2224419e881f814e08447a2431f8032002c05e881f063e25444de88e7111e029c2e1833d1eb1207e4ad95092215) (ReplayFast.packedGroup 6 0x134c28f849a9c2f139c70b4e9189de5452747c30528d53a262979392990706346414e87885a10ac1d294ca9d0714fc2298815106619ea740c1d32319104e21d839d0825108e28d8097812e108a423c3c7108d39fe18783070d461b5273dc06326b139e61e38d5e9cef120c1bc84f10dd6133a2f3c7210bcd39ce36287369ce303b409f4e6f84460cd2736c0770bb139a6273852b092d39761bd857306f215b42318e5c9ccb0ddc1bd852d08d21002731c52d0aa539863758e589cbf0ddc2bb856509d6126424b81690dad1cbe397851a9cbb19542134e5b8caa10ba72bc0c71cab017409c45198a321cea729c8c10b8222ca728c2d70ba609ba725c2cf06d9392600580190176030c721c46b122d3906225881e9c7b14ec24183791c5f1bdc71749a388ba245a4d0c431122e268421a8447134526864db843b1341245e1bb837b122d38e62328e389c770ddc1bd85350c3a102271cc37b06f250d271bc4f10f7138d613092be9c6713a424c4e3189e2120c1bc86ef1c5f0634267490192020722716c1f9059209c2714c6c51c4b13c49694e2192de0dfc4bd4e1f83f20c2270ec0df07b210a22f7c9150c5617bc3a94e1ba16e420c11a822b1e2e1eb482f4661873a14a4271837f02b24bd440b87f12562198270cc6310b7a1a3a70bc52b0931125624a83969c2b1734a044e138b5617d42bd4e0f89da1bac9fe4e0d89de46aa704c5390a6e03746284e07867e4952701c187038d29069708a4c947f14e429b8a3f1482314421f8c389483110c22a8c34947f14e429b8a45148210ec51f4e01a0a215126ffc7a510c64eb26fec4f7244937ee2728f3526010e6601f859b073137e62258d1c9bef14e46fac003000a03b26f9c261041137c66ad86431a7537be4518b7f121d2f662d0820884f3023c13c4bbd824a07723d6c5970f5920ae9708be28f5b098c01b820883ef09740fb477580ee076a3b7c3050e25143e19d949a844b16c4112440f881e3a0472a822d1cc1103e2078e53047e398a207c2330456395a0fbc5b1009a0892012c02503ee0af420741f783ee3a8c75043e79aba190c69e42858b6e08820fbce8d0eea07a43b78025045214e4287850b0a760b3c168865903ee0a141f38e951cb6080c14787ad013a3ac41288e03009a087c11180790ada007c3d7c15f273d1eb601282290b62088c009800d0006088429c853b0cb207a4286850b040a0a442eb85ff23e637d43d68bbc87cf1dbc5ec80250eea07dc1588e7106c238f2142c02503ee14e429d82d10cb207bc515828507ce1ebc12382b11ced0f9e01285390a760b4432c8285045216c4111804d07ce09143d7c2b11cdd0f9e1588df6850b08a41f38e9483ef14e429d82d10cb20b3c1148283050e0a140fb8e951cb60f9e12382451d62045c70141f79cba14e429b8def1d26383c2f18589005207dc3d7882b0c160f741f384751d1d37be11485390a6e091c1228def009a088c2d88e131d5e00a42f1858903ee1ebc415860b07ba0f9c23a8ea49bdf14e429b8def1c0200a42f1858903ee1ebc415860b07ba0f9c23a8dfc945708a47128e1b048e091471681171be11dd63b780250a7214ec3ba82d10cb228aa5ecce1906c238a2515ca2b17b238bc73482ad1cf12f665ec82b3055e387a5ecce1d0562397a515c283145639ac1598e25045a386a515ce691d2a08b472d47758ede00947108e811cc208ec74382b3055a3a2473f8e6c8edf009429c80c701d20b3c740876f1cc208e43ba48e5812a0a5a3d6c50d0a764f341af476f845214e43b78e2101d245a42d88e871d0209443bacdf9023239023b7c2290ede1dd471685b104460134712824b1be11dd61268e248edf08a429c80e922d216c43b781191c920934721476f8eea1dbc6ff4775849e092c748476f849a093c6fd4669806a01f22c1c5b11be90c6e18d876f0cd23a0411682450b051dbe18d82291caa395c119824b1ca6045c6f94669845208ac11f82411cc6045c6fd458384520c6c73081171bf115f602682228a03013410f440f84523a3474c824b049a08cc7038eb31cd6045e02680478b62088a018c50d0a025282012c031081e011c286853b0a6e140401283050e722f9c9708bf4804b00940e08e388063011c08b80310a720b3c168836101d215f40678e188afb14e429d865901d228dc5158a310c760374717440f804a027c14f82972292009404f8297053e011c29c853b081e15f475c86591c96197c7b08f470f4e1ecc74680f3058d15f604f829f081e0aac746440f9c3638847a387a70f6615f408085831c5638b4334840f1c5d19a629c853b0cfe19622bec5390a760b1c32f86591c5e18f470640478062009404f81f91ece0b2414b88e50afa011c71845838a7214dc07781011c561a2423b440f8cd20b1c0778e32808f011c1558eb8808f021c72e8f470f5a1dbc3ba8029013e14e429b8e890566398420782711bf203c402380ab00d20f740ca8e4103b2160c09e440f9d1200a412e8e870a6e07047208e350356103c0ec8bd382661a522becef1012a15f413345838d1211ba08bc031004a027c08b81f91ece0b2414b88e50b05199e0de874a822f00c408b8bd31c5203743334bd38a7203a404a82cf0cb6160a08bc0310a7214ec08b82cf05a2196429c80e91ce238a41588e9c822f009404f829b1d06045c7384bbd898a))))) (q (q (q (ReplayFast.packedGroup 6 0x177481b95e38b82171c5d955e1a2163362aefc35327f1577642e87fd0e09576e1698143027211940638e791a69500e0c681b32126500a890c17b2242071aaecc2cf06c54a4e2249292aa5f135ca97530b89c24c2aaebc17b030e2c82aeac37f10390e161c28402aba701dc16581bb04e2099c0c5929aaba301d40b281b2ab9f177481a8fcb0382122c79f902b2b9b0fec95d55cb88d2455241cc55d107155eeabd81caab9354841089006ab8f159400f438d8da60e3424f55c587a2117c20355c389de56d2ae0c0e91f211c6631e8718ab7f014c071554186fe550481155bda98e02f28a2d1450c9a11842828507084e13243a950238866408a5ddcbbb1aca171c5e64bbb8b8617045dd4f478a5a116c7a3939cab77116c2a855b989de1542adbc38d1cd11c6633c87190831107e20f84ceab6b11b42ab536988924da2051c0a310094e5621a9394aa031704a8055558b8617045d45541aaaa5502ad9c39d0efd4da6292837f0b824da2ac7c3c72b1d550626b852509191d163f887f723b21f94aa08744ab633d5478480f11f4556be6e592fd199102fe14480beab5b44bc0dc55ab8b360e429b4c4e126d156a60c681b8ab4f1c94ad2c3550ea9568e02e81b2ab431b3c35e857aab3f1384292837f091a1c0c1dd559d88c24dc2611c4d71845566e06e8c2cab3316f43558704ab2f11249685591ab222caaac4d1632b120e529b4c48d0fee44c42ef884526d156562fe83daab2710e4893559186fe55e2ac7c439082930ae22583c7185556362e08e9cab17139c8c255898b360a62ac3c33f18f14a4e29285c12526205c89884ad108a48ea085c0cf05861ddc085558589ce531ca8f55838d56536aac0c63929521fbc3d281c6aaff033c3bd8e7aaafb1704644557ba2a6042aabcd0290ee640ba8a2c64d08c247748a2854eaaef47bc3a955758dee1d4aab9c3c701a210e430281c7094e55c63ee879caadf25ec4bc8baf19ba01b400f556d88c60382ab5c46322a955a699f8c98aacf086419a55658b221752036c1f9059601b2ab1c1f928dd558618785991cfd557e2e084490cf1557639294a0a22710dc06e9112aab709cc14b5559886e03740e693412225555e99f8d50aaab1fac3fb48018fd62002aa9c3c725621f2c9a5c4a726954e9e32693a6aaa3019c0d0554f807a4fb2aa6c5b704dd1cbe2bb857306f61cbaaa5c5650ada1752aa4d3e70ba945e6133917904e1396e2b683790ae60dec72d554786be0d9aaa2c57d0375550e045953eaa8313f41f6553f8092038a56ccad900ca2852a9ec2c906d954ee2ee902aaa73170c81b45a3808a168a973c5c125cd54de1c9839122c600e42ca8270aa6b0dfc0338f18aa670204777552f8b8e54baa98c2b7072154be37087211e05541e8dc9506aa5b0104105552b80822142a94c1f9061d3d5e7ab8308aa4f022c0715525829a0beaa91d481160d54262e095089d1f3a3c8b18e68aa43087c11080572335547e27391850f8e385aa8ed12f0729416e21b905aaa37210c8ec945caa2f026c140547b8ac651ea036c06d042e099a1f9c1e703d60a5a1f7c3ef09ea0fca9c7c6d1271d545625d84bd066952ce13882670b6244525ced4b306820cfc5ce55098586068aa80c5c3177d3d9e0fc8f66a9ff167410554e38be618aaa6ec5f30501532e370817b261d5326168836ca9672b6419e8b18a5db12f425d8335211e4bb2a52c04900f1527e5ad837f16794de61a99378a92b15842b886d4a3a71b948e9528990b64a22a35c32f066e063c17d5469a8d20a628e3c269238e09c2a34c56107ed50de1948327099d502637b8758896f12dc28d5403a11e49c29fec43529e921462ce820c817f023c05f40df81be21429fcc2db06d537f63708dfca7db168410553d782f64cfc6f153b5818e04e29d3c46508554e863cf910aa21f0cfc37287fd243a443c18e86ab05d20c2a9b3c7250e754cce14c872907ed4c561ce8604a6031b8498752f9a67e2fa2976c217003d49869308270a5d70b441b252e986a60d92960c60f0af54ae671681f924c34fe403d40c5818a1a3a92ac35306cd49260fc8268a46b10d469c51d38dc2343a8e4c0c7085d44ce223837f226615028e3c04d044d46562e383c2a2fb113ca7a517b8ac252ca8a6c1e7060d451e0aa8eb49bfb37f43a2505f80ba055482f51258b8228f288bc5c10b8628a2889c63d2951200e001800501c518161e380d1038e4d0420a46038c0a180c4014f61878e0e747b0510384ce51a413650e78dca1b8467350cf83f2099a866c3790906133a863c0ad0166007a861c4eb02c24cca84cc5610ad2176a849c4bb24913cc678a90e90492417275ecf311d7a08d4799508f83da07a419a50838982121417d8334a0fb12e495c5075a1420d2c866507388f614943ee5071a38e0eea834c4490c0a0e041f5505f88921704753505b8dc218e43a491d3295106b60c681aca0a70c3c18386a305f93d8637087210c724f927a3c4b90aa13bc68ec87fb09f64eba75ac5252525160e0f4858291af1b9446b4eb389aa4f5a757c4e52769025e28280969d4f13548e4481789aa205a49bc9bf126d2e4e2208b929d4b147c84c4e9d89ca4c023b1c4e5274d051e23f8146879f11fc3b1437586ea0f3a73bc53b1ced12562cf84949d3314b4a8b41498096052274ac4e529293a4e27692d28937) (ReplayFast.packedGroup 6 0x58741bf84490b8255e433084631c89395e6928d1f0dc24e0c69246ff9cae1c2c8aa8463170a05ec37f8e45a67e34fa37fc0d7108a05ec5c2961d0b8213941ce956922aa10c43d386d102d639a41be93750776391481a90210faa1bfc3fd530f97722ecc5d686e109f5395e385915508c610c45c2817b01ae21146928d1f1a2e346406e9580970b13940bd80d70a5e211439291ab231a155472684bb08c61d4c97186310f3a1e7c3d087a52262485c3f58e571a2e34a4693852702b22e141ce937b0921395e2728e57204634d40ac8eb49caf347c8898d188e171c2c72b9307965a4ade9708b349caf1c2c59684dd164e14a42a188112262395c5958aff256e2b545928eb522660554355952900454ade26e85290a86204c3ec8b25088e171c1bf91858de20eea72bc70b165a2c9c06b8e5709ba14a42a188130fb21ff4407915122162c9422381c903961bc42588185030208a445588af01ba03545949103165e170491d83bb06860e0c98d51038e4a4c1a72bc70b15aa035c2998b2d09ba2c9c294854310261f643fe88110f26203c8a88b25088e171c0e481cb0de2461425880c707760f04382837d00ba092c72b86ab093e05540e24e578a52027c1f4813900463a0c1698b2e8e171c2c0bd8b7f2aad1da60aa938e8e174adc272817b2c421c2c5bf8d2b1a8205641bf8eb5103a1fc43fc809f22a21da401181c7033a0b2c72b470b96fe324406b86d116fe34ac4bf89830a661c94272817b0e164c3c19f8cdf27ca4f346a5844925c61e7c3d0921710661cf4011819d0c0207e4888805d0432440a987c4e527191c2e368853309ca0554902849f09760df4971879f0ffa1f649878d4b0b8211241dd84ad07860664385530fa7ca569a980ce0b013e579a95bc17b256e5884a658529261e2ec49808d50a61f1e2433752b781ae588495b94fb2bd94ade272817b2c4a17045bf8bb11a564c3c1a08067089212b495b562596fe352ab11c3e320e558865bf8d1cabdb05ec9718b7f0f3e2ec46a0921706822e12a7dd3e52bda40929f2c72529f61bdc3a98b7f130625fc6489321279a47ba27dc449238a18e41e3839d0fd24f9427d8780ac3f458c24f561da67e355ab0dd33f1a9158668898d34ac2f114c2268d16ac2b10ec69c56138c6255d28b8c59b22e1584622f902ea99734cc68b8bab29962c9ab04caff06822e22af6d14f15aa0cfc5cc53b5a76a072aae2d1b9222b559488a8734ab3f0dfc5a944958086125202dc21700b54bbe2189154a50b114c94252c988a6151a94fc4b90851490e137924304cd4a1640785a8a4d7170496447c789321f1c9025241888e567a8c2c80f102645443fe92ef039144062e390369e071b8478150698a6a02dc31495c4a0bf10ec480499983da07a419c4995a3d6491a17cc2f90cf1211629792408f4f1b44ac5469198621d6a319c6d125090e1e299938e82871c9494f40d78286266c4cb8b3301ae351c3198d551a4617043488f4509de34c42248c97070e2edc03b93452ba206ec0aa815f0996062c40b801f073a34f42318e1c870f18cc6aa838719ca1b9406b8d4709ae0cf42e196088d23035c6a38d4f070e512c672463382862ccc31995c31a9d18d6372926b261518ce1c38ce501ae512c6a3438781ae351c0a18b33070e3d142778d312b863554691941720be46d21c3c1431666063418880d71a8e135c6a7851f221a20448988c971a4618cc6aa95e50b82409481b8229268a06b41a1815509761f0424892f524861e9c357838722023fe2319c1431666035c6a38d4f221a204c3ec88112262348c3198d310ffa1e4c40791510a3e135c31a849102aa4d145db85c725961c1231ac46b1a46135c34881550c6a4d142e38bb68d2311ac28f92f51c160df404f84050c42008a31ac155091646d40d984b900ba0f0c1df843b095e34f434881c68c67135c47c844706fe05549a281b3176e01748ca40d782862ccc4ca89992bda3d148aa8d31086211b42318d231aaa34f427085c1073a0f1c294961119ca061c37291850d561c14421884510964ac43fd87e10bbe408c20a847d08fe41a41dd86350c66035c06d95f2a30b13ac8c28169192d57b66a7852309ba150c40791512bda58460a18b3325f6325a8ffc05d109b05540d943ab89ae11ec3828c23108621343fd91ff07561502a9cc6fd0bba347ca9c8ba8a4d7210c19e926aac1f1884169829eac1b0e741dd837d2401582e06381caac134c0c421926ba4d62dd2b03c39d08660ef2b02ce1d11ee1324111960386b60cda5bac18716e958062cd8599092d57fe6448b89261631e2afec4651c391eee0c387bb221557ee06e871882872dfc6a7948d0285575601d816e828757f41a08bb71a622dfc6a795fb1a8e050c6aa817b2baa008c1658d232a6e0dfc2249028abfb34c4afd8d4702b2050c6aa84e52526348aafdc1431aaa2dfc6a78d3102f6455423195591a7957562318d3d2ab234c20a1cb7f1a9e34c4272817b08da45546a381592bf62e140ce834100ba2edc16c81431a46027caea55fb8a521e143c391510f26071c0e280c7013e04fcafcc2d300451b7e21e839d01ba1b7aafbc0b7004557d60fc82cb053d57ce1c18804abe318c481155ef87aa0f4407655eda2163392af5c2cb027157a619f9024a95310d406e94a8a7df0f1c9f755e782720b2c01155e58dfa)) (q (ReplayFast.packedGroup 6 0x35245dc8d3f12fb46d42e388e5873a055440b402f810a00ba3e0c08501ae2114017c02f19210f2635786ff01ae0f2429784ef1c1a21142a88d251a3e345c68d84631a321f0466b88ab830e556241bc4c3031648da3e0c525035a2ea42e181ad175218e421887c1105e4b0a3e0c7212aa51abe04286ff0d5e035a3c1c4e11732061c98741a38582068a3bfc3a3099d1abe27592fd1922322c706884522aa32646498c890862118c3ed8c8c810b1abc29e83c9005e1bfc26e8c8b191e111c29088f906fe15040aa8813268a1f640428b888d5f14f40178c8b09ba148429e83c9088e150429e802f0d5e14f4017877f1915123e291848e8eff1bfc29e83c9031a13ac0d6802f0dfe24844918b890b8e1dfcaf2839b073a209cafe8c8c8eff137422385210a82204c3ec84eb28320f02357c80f22a2442c63c43c9805e3222129c44d2469078e9ff854082bb48248f7402f8dfe035c97e88ab005e05746958d411aa20f240f180771762094c66f866b867a54ba129c6ff00ee2ec42e3806b00ba035c97e8d4112fe260c0c6825302aa057c7539271086210cc69b83d92c09094e37f818d01ae4bf46a0837f00ee2ec42e3805d09c206dc84984b90cd60f0c3ea91d904a519ae0c6897f130610c42198d371c3a49c4301c2ef0cd50f26455815d1a561bfc06b92fd1a820dfcaf295d1072640b2129d28b1aa1078e017815d1aa21b844558d2b0dfe035c97e8d4109c206cc0aa8eb526561fc20aec02f11561bfc0ae81e300ee57920f1c02f03c600bc455815d09c24944472415d83c61bfc06b92fd02ba01c41c9807700ba138422385210a82204c3ec83c906fe094a1e4c4e10786581c81485c708ca2eb2129c4e11a921b84808415d82ba078e9708d3282bb138429084470a8220443c9880f25621bfc06b92fd02ba213447c415d83660554705809f2bb6008a017c8ab09c21bfc06b92fd005e34ac6a0837f02ba078c6a585c10892094c02e807707862ec42ef884b2615094e37f80d725fa00bc6a088ab1a56078c6a584490b8205741bf86fd0c6a2ec49a295d102aa057c1c98817073a34dc1d58252875f0ba4191425386221c941aa90df04a61d6a1d5c4bb2801094e32885d50ac641920f1c0d70dfe22ac017815d0dca061c97e8d4108f613840f180771762171c19e877f073a440c69b41e381ae1bfc455802f02ba1b940c38d2b25fa35041bf847b09c218d45d882d9268a54dc0aa8f191d6a1fc43fd839d075e52e469b415d9a564bf46a0837f09c21bf466f86f703c64d140d98bb100ba01c42e383932a76440c0ae8d370fd21f64b0341e399be1bdc69592fd1a820dfc294898112fa13840ca86fd02aa059475a83930fe24ac40ae8d4b0b8211249b49293102e1abc356839f2a7608a41a187bf0f82157430183c9106d057639291030ea657c469b402f915613842918543101e45448858523115613842a188130fb21bfc06b92fd005e337466c88f906fe111c0aa9345173202162e395a3078500be29188ab09c2150c40987d9101e454406b853b0dfe4bf437e818d0dee094c02e8077005e17740428d291a5a2eecb0b83c10786391c1cd84af095a133c1d581af09163f2a042c4e1088e02142e086f1078102162708d4317660dfc8ca402fa5fa01c41c9807700d61bdc0c6908f0e4a14ec0ca91030ea6393c816864906e238840e483a9044606140c084cf066a401c0d782f105de078c7e7940323de00bc04286cf0eba40f43c1815c84a71bfc29184e10a8620443c9880f22a21bf40d981551c16027c98088e51a5a1704129960b2069094e2ee8bab20423bb4122823904963fdc801901505fe094c80d834b2019239629184e10a8620443c986ff03660554705809f01ae4bf40b2839302be1bf447c8d43004617047418229206a07e416588e52add3a0e6a185dd175e4084776902b04960fa47415301abf24ed295bc4dd0a46150c407915122164b8467348ab915646ae68e91a1a5c234925c2c5c326052dd6372833d16e922ae68e8d1701ae1bfc97e8d1b221a203c8a888ab1a3e113440987fd10221e4c26e86fd1202072c25880c7206a2ea42e187050d562e1281ac077268a05549804b859a3e113468d910d102a20cc40891310f2614a45d485dd205e573c16081550cf6382c1f492f49157440c9848d188dff2e1457f86ff291a2e1498386ff291a2e144558b2b09ae149c596854310261ff4407915101ae1c9445688b10dfe14d48858b110dee22bc5978b250b8240d425887050d561cf43148022a06b135c29394df165922be392814323421d4a455cb850dfe035cae58b2d256e0f743688b2502862cbc2e088ab115e14d4596845309c2148c2a188130fb21ff44088793101e454424481c903961bc4258818503020f041dd870506fa009c2c5849f071605543e78e0b010e1d725c2c6ff291a2e127b0c15909212e165c28b7f19212e1606b86ff2c422e1472bc0231c8b18a405b95f4970b13940bd8b7f17620d0403393848ecf0564647470b8012006c0b646ff81ae1c2c42286ff164e2cbc59284490b821d9c59a8b851652118c8aa9590970b11247b047678a5e2c944228b2f0b82112439291ab231a155425d8b2b08c61d4c9b48b290c621aac1e3839d0e6a18043b346ff81ae1c2c4228b850dfe34cc9b68d2c8dff1c2c37f80d7108a2e1472b817b2c36) (q (ReplayFast.packedGroup 6 0x4da60778e4f1a3a115c6a5536589e2063488e91e10dde4b348d6918704ca045c19a534d88da4e5a9a1c6eb18514cde0ac938ca657073c0d64e839d060c2a987c18d0dde423a806c355266d050e8f88142835f1e840d787eb0942106227ad00d101e13d2983c011002e038a28bc6c70a2d2156abf87a08a2f13a442a40978a2e025a981c4d327bd3ad626a8eb48bfb17f4a8b4a3d89c228f23edc4370fb54c06222940a9123149c4484c2783d6309a27cc43f09f14b2e21994c4a58713849b250e18dee43823ebc4330fad198621b8660a56f034422191230de21f02904c4db24111d2e256874aa413115406892088bff0f4c2ff51bf89d246fa949c30124fb1a8c36d52719f16203a8dfc6c323592ba68ec91510e4246fa27ac0d10886481c2a384f50942072c9a08ae8a46f0254adf523581a24f623d8c0cf057e08443d887a08c6b03442218635094a1284a395129a49644a290cc25b05c948261ce87c08b5311542d4520788861514900d00d101d47de2208544a34345448ec92cb0e91453614d94ff052d451e3768716a253203c2a25125a3d615125dfca2d00c62efa842d21903393e7e79580fd1f3d20e641c86b0a0cb35b443080dd274541861d18428a06b190c22194f88e8b03745d640db81b61d1468f40db88a6036a0d0c061034140be43091af25c540ae274920683430cec0d0459f8b3e100280dc01300320de40718428a023173c388500da2a2448a7e5d58715fd3e2e8a894289e7f0dfc9b740bf807a02fa78dc521268650a278cc48328893bc63268b729d6706ac1374e83a8860c1a727ce4f14ee116468f4e578aca15dc36c4e4f88aa114c5404e47890a1b626afc1ed229930861e8842a97f318a439e4bd9890e121417e4bbb88b2110c67b4b7387a2512247dd2b122a213f447d4aaf871e12624c0c0dd155d25f602e8e2c92cb47dc1e148e580c649f2413c0cf1cf51f063d091510fd6203ca7b84148573072c15c8b710f4118d63a98631035e072a117d151256208ba1eac6f706a61d62117c3c701a223ea0d7c7a122a21fac40794f882771194a1a40d7825a04ac34b40858746163a029cba50b863432017c6ff005e3d140298c91045e0f5437f813b00ee01c402e8053010a138406b802f0a6a1bf431a85dd2bc6324c2298c8f221a06bc409845f0fb24b94646463580e214d4235861d0c06101428a83970b3e1cf21eac6ff027601dc029808507aa18d2357c1550f810f5637f813b00ee014c04284e101ae00bc0c686af02aa1f04af2846b0c06245c1ea8921104d1f0604f866a8d5f49ec37f46038a6a2dca09dc02f0dfe3d140298c9100a60214270813b0c06324c2298523284e31e2301c6030276014c04284e101ae00bc29a86ff0dfa06b49a284b909d60554335809f1926170422986af08be0f449ce902f080e1e0e2d595648d5f324c22985c10a4613842a188151066204c3ec880f256219ac04f85350d5e126c646837d073a48023a2c4532c2918d627085230a86204c3fe95fe8c070214af2813b81ae00bc30e846b00a6021427085350a46150c40792b1045e04ec20380c7078a0f446af8c8c845f57dc017406b9e364184117908480a7035c37f802f1e8a01ac0298cdf010a18d472b8bb080d7035c042802f00d61d120d7d02f070a114c21d83d11a7101ae02980d7005e1f3495b405381ae1bfc01792fd010a14d47a2805300ee1f044c1897f1762171c0358d4b2bee06bc218845f1a6e0e743c1406b831a4bf429a846b035e01ac05784bb24e222bc30147c18dfe014c03b80d7010a138401787c12bc906be038838506f6145c1ea81ae8f8301dc03892fd0a6a11ac30e89170f820e14202851707aa0e5c2b381af80d649c40d7939e8f83027c05b80af0cd60554a0182ef060e2f641854783858257ea029c05301ae00bc04287459cae5792357c4e10a6a350c69a85c12c19014e37f80d725fa00bc29a87cd2bee014a335c5232252382a029c46b0366059409d838500a657ba1e4cc210921014e1d5818d00a6580a042c0850791036e2208d18810b19ac68f80851a361bfc0178f451a3a035c29a86fd0d5e05540ab815b268a06cc5d485dd00e2170c06d91b509721d1206dc96512c20f74077845f023a04a468c8f8b1e7e021c06d934c8e8b40bc2208d1907a20e1408884288d5f3474886881122621e4c188851f09ba0f740ca92f50922382c2c5802b07121f443e19539204a08a41a1406ba82e46d4038806b02be007c1ea80af070919ae06b802f0dfe3d1468e87cd23410f2637f802f1e8a34749298cd6810b1bfc06b92fd191100be37f80d7010a1abc1e484e1005e34ac694852f09de3834422855108f634cc696843108c61b84693839d0c7244945fc402f8dfe00bc27783c901ae383429785510862118c29487c121ce211427086af12fa1704335878300ee23943ed8d3519b64d141bf818702aa3ad43f8874522a2027c0e68023018e57aa472cd491a7e23949a2466b8b8226043ed8d350cd6336a4c0d0e709c235246738d3f08f6061c19e95b292fb00bc06b852f0dfe13bc2a884630f8238348738845079213843578d431aae338469c8187073a19ac778930f0fe2451c9a247c187921abc37f80d70f8200bc29784ef1c1a15440d6843108c626044be85c10fb634d4a0b91b500ba0554759497d9a862ecc4be8d389303) (ReplayFast.packedGroup 6 0x554ac595fb1a061f64a5a541594de2554a0a8b1cac0b255458e817b0a4e056426c819d0f0a1e1c90b91510f2644c440993e12c064a0c97a910719ee027c678837d1a060f44affc52d08b6100aaf8c955163a05ec53795ff2be233ec0ac84d9033a1e143c391510f26071c07a9602abe329bc21895f126e2340ab01c52702b20712affc955163a57f60318ce8abf71aac4aa8b1d0a6240ac6748d0b00c64ecaafcc529014e564a9d9d3b302aa066c0ce8703032d1da6afc8955163a148c26f854110221e4c64083dd25061da468655f98a663432afbc1d1239557d68888e72a4f349e421755f188aa33a287ac1d120092eee1bf844b1e7a4aec814495599c2255487a495983a613bc0b4957f036525564aa89591a1a320460c8bbb1a1613c43d18e732bdf1bb43749110abdb01d40dc51db8d961d925ddc5231776474e68784dd23a6476a55cc6c31571579e2c993e70bb12eee5dd8ce0a80708bc3c84bbb977643d66818e911a192eee4aa89590a462eec6708c812806579c686935f0c6243d453786352bd633dc678864f0ca214d4ad08738a1eb073c87a55eba852113ca0955e789ba134c6858cfb0d963892a01c7251a192eee5dd8cfb19024bf46864bbb9a1a132429e94032bce03bc0ee80210ea22eeaaf3d40314de073c67054af80ee06e25ddd42922a2203c7d38431089e2eec9ce8cf0a8071bac68584dd248a203c8a89403285229baa01c02f21eb392c60c50438b2a1c3a50ac55f0b5628523b6c5350c521db27dbc535295d10862108658865f1684a0141ef83da07a4197406b83de410c11e806a83df07bc124806a9f6b03448904ed9887e3b643438fb51f713b667df8fb7076e3b62790cf2121fa0edc87a4fb59dae0edc7da55e58b2218aaaeed1cd037a0722aedc18902be47b2addce77133d21061bf84d50a4a150447c881302aa1f64420459b8da21e9c9b88e690e6e05ac1cac59b07f20e52ac8c0f10339023604680bcaa0f121417d4669809a19a238cc0d30e3151ce372818709c248ee06884f90399465e54182c31aa53ce679c80f11dcd1a4690586909c5f14ec7174a938b8a2a4a42cc18b10b1314e0c68354906f062441b4c258c76190c6294abb89de07440d64ab989d214cc2d64ab78dc257749454ab3800e0bf254dc7252a0d2a3630b8c2494fb0e7421f80d128e529ae72c85931c49295e270843f0fb2485c972870116f51cfe392852f27921cec39f86bd263e55da521c18d06651eee19e87ba945b14b4add4a158db61c52443c25b008d22164428ab7142a290c5168a9b15761c848cb8886942b290c51685c71519221e50a834109ca3c0a442ca5714d62acc44388852ba22ae2521ca9b15761c8453e8a5714d62acc44388851486074c50a92e30f4a218c55c95d12b212ad62308692948729f4a9e8a42954f0cfc91d4a9b957229ac5598a7d14ae290c44388850a5e3a4439293c92aba285439d86bd0d9e2ad40bd86290c262a6c933955926be30c455355d189da14bc73986c52af216b2535d5db25c22aec53e835314d6061c0e49151101e5742aedca7d25c22aec0108ab8aba348a48cb8a148baf16ac32a85610bad573e278818d0dde14dc8eb81d31906545c72c911d230e140c2c993e7066a09742ec5197957229f47488ab3232e2adc26e8a7d0a464b842a18abb101e4cd48a8910b14d5465e53e8e911566465c9708abaab973a7ca909080a23f13c488f55c78c3e39ca253c79d0f421f743f584a7083556fe35593c8ab670164111519789e2221c4428e611c4a164c8cb8a6b266a5044870856b0db5465e55c8e611c4a164c44388850dd64d7c8f886b51d2218c46188ab515662a9c22080dd035e380a624d11d23c2063427886eb0e4a4b4ca0692cd0d6a1b048c385ab0af60cd412e91968b5b1ce438887130b5a4ab20cfc17f067e067a2cfc4670c3a14bc39d8737189214542cf5591a75e2adaac3c6e10e424b2aac0d12f0f8d55fe295912f2a3d55e6364956f8b221c42ab4c0b10172007a80bc43529ea4a944074bbf8dd61d6256ccad9177e019c0308a8c95b32b6459b43978b2a0e5a802c4ef0aad101631084049ff73fec80b90051f193feeab482ab05663feaab4cf8105523df26fccdf914fd555e006800500f954ee07a8f38aa7300340028078a62f19349339316aa5f074493a4b7b89c62deaa96c0ef00c654caa8bc1d324e9507e0db941f036554462768478a9ef0014a7b54ff829606faa7dc1cf06d93f1e7e38544a9ef02548a654df8cb61a4aa65c4dd2a21531626e915ca973073c72551a789ba170429f91a70e09527e1089080a893079cae3820aa88b00dc2cb820aa88731fc1088b8ea86b0d2c15a5419890e12040b9540b8d460bdaa01c3052a59500604a82808783129425783c0a7ff01942258f1c832f138c257819707811d9627587649deb1b4477a53e589ba151a808c6ed0dd215ec8d89010a7bf1934a0753d9884e10ac1d280e28daf13c438940ab8db638cc36b4087810e02aa82bc04d04aa01fa825d04b20ae08dc82041dfa336077a9e4c72523f509ee2fd827aa69314842278544a54b14849a44417878e10e4069841725be4a929dad49f168d4e8e0a5816ca73f120424286da9cf7115c73d538f889e504c30c4411894e10443ee53858dee1d6a9bdc419082e12b49e4536f85ea0bdc007856b044d)))) (q (q (ReplayFast.packedGroup 6 0x13740c39220a4af4fe46375221819e45728e7c2ab23413ed63c38c690a86136c61f4c3d82d240aa607c4ed11f91e1e0118c3d03aa074c0418a4b15f23ed49b89631187e138c5bc93c70f0e315c3c9845b181d30f6276925715d64d342769221189a1bf461e91cf0aae0dfc2319625237640b292bca4b0aa614b492b8c4cac6305540ac8c0918c21b2cac5410f8872043ab17c7df07e12bae0118aeb1d2230fa3e8c7d122452bae5758022ac5b14b422d8554ac571b9c3a4562982e23f3a61ecc73239e3182607d28318992bae5758c3f239630f4812833f181e4cd4a408c409e77029c0608f3aac4f056475a51e789f216f48f34fb582f63ed48df8af8ac4b2be46378c61187e198462b5403a3964b6c0414c55a8064a0a5bcc4e316f120761bf84d902b2198440e8c55014e118c52453c381a205ec9e18b7aa37746ec9be81b2a2a705ec0679153039958762969516ac37029c791561588c643d2b06d4e928c553fe9d1800529fd445639291b90a5e2e0c25d935f0d0644527e2c4e31f89581631e8a7c9f8b018c7e241dfa2de077a838c4d506fe10cc1ce9070a9d7074c9cb8e612a2e141ca06868323721bac5358e1b8bb20b541b6490b819e53aa481d3712b1639a42ca804326ea119c2ec42258662004c485890510e6240c112844f06fe386a12ec335022f097408b46e38a6a1b8aafec18d2007461c19a4ff3a006091c7f95545831a5512afdc3c1039148260689209039557c637685c90e2d3066299848112221b0c96d871103ea0ddc2ca80430e16131437686e9274615ec9568c189be724cc17e830f000e37ca71ace35061151ee393917728f53ba677485011ffd511e3629446aa3315ac37c82fb06654f7601a93dcaa27022c87f5153a2a639ea996c53309d21b0c9965447a88e0db2a1cc1cf24dd4fe6318864d2872315a978d3f925e2020a9c7c521271d509e2919426a9f3556421b84af185951d621e9474a9d70b0c053957aa19b004c00e8193219952661a98336a80b13a438b53d180c60e74069843f021a4b7c20c5337a0f2090c83352f1839e4fe291ec4a50a812efe3758bbf280a1d52915c37f0fad474e29d82852a42144ca0651bb80860e4a89bc1d12699410e26c93368f7b1ef430c503d84420a142dc87588deb088414286f526bd400616090149e33006400e81bf1e313ed60c38ae69d4f019c0ac8ea69a1f164c36a8d0d8ad6176a685d5032a261cda681c1d5293133ee030912099ef137c03082bf0886034c08687770ef64ac440a94f899e3119c9b84c0182b23002674d18d25e24dc2670c507281930ce619843b237530ce61c8435186532063218416983317c439a4ba1a7b203a258ec3fb26e929be214865c92af146c392913692ab13ac24b4953a0020ab47c4489184b648e241ed03d206e1c0c81247f783a200ba3f2c1692b151f463d288630f421fac068863926f51f3ea1481bd23990e2e1c58eb48ef30114a75476980c610fc08346ff88ae507406787770ef245443ec83c103991ac637784f1259a20fc389469d8dee0cda09cc2d500ee04e22adc39d087e10621c4c3710b160e243e787d1107a1ac42ad869d079e1d72190d21d06410e3e39393cc83b7076c37f40a192aa2c740508c811a1a05540ac8cfb0f4e340c29192db1a16498c39291d281433434050838f1a0614bc67081d503362e0c8c68555291a342c67484d119f610c42318cf10a4e33dc75a837f078e0e743f887f7102e4ac42ef87e50b8e1054b0391271742031c02e809f05aa04e21c7cce1071e33ec6868c810ed2224468788e38e4a498a448c74106bd1da6050951918310e3e4aa8b1d247a255458e922b12aa2c7426f87f5071e33dc3b4819d19d2148c4aa8b1d09be4bd41be8d0d01423ad41da8cf1220e14d422f83d11022100c3c9809f03891da64aa817b16390e3e1c78ce88b031c948bb438f8a46255458e84df0fea4bd41be93030d56343475a843b19e2441c4088793038a027c3b68c1887171fc495890228337075489f41978a56139c3658e6920864d6a0bec1d5231905e62938f60814357c467080a112aa2c74537817d0a5a05e40cd8cf7032e33a4031838b0a9a05ec9f084f91f8a3ed436e85bd0e021c5c685438ba7a2255458e8a6f231a44fc67d8d0b0a4e3d843fb8c190bbe54f49518ba08337116c0cbd3d114de255458e9371238233ea0bec0a127a2255458e8a6f19e205f467d819723d21e420cbd28302aa32043d38d0c82fb056426c889082f32554afd8b1c821f029c117877711c502866408ce127a2255458e8d030a46137c883881122623d8467d876919e214c440d877d10261f645378179014233a40aa81c100c640ac24f810f1a160df41c782bd078616f42e38ba1257230620bcd3d112aa2c74681852309be441c40891311ec233ec3688d0c81434f444aa8b1d1a06148c26f9107102244c47b087691026485c3ec879314de255c4a98ce900c606740cd84af02f205f40cb83bd0b02071405280a10eba1f3c1c5502b8d9640aa3b4d3d112aa2c74681852309be441c40891311ec233ec3b48a6ea96b00cc03d9415801a02f29e8c955163a29bcafe95f112aa2c740bd86ab14de581467d941519e252d4ac5815527a21e1c0ce95fb89c633a2a5ad5f112aa2c749fa8d02a82b29bcaf8960519f6255458e817b0d5633a42719415033a) (ReplayFast.packedGroup 6 0x2be46f94f3b9d1210c429785371e753d6e4b380631db53cee0bd93e10f3e485c0688f190e361c943a589d515f226d23a5c7a510c61e843f586390e961062790c97701a23a24218852f0a6e22fc459839d1e321c94467863928aa448a781c4690a9d3afe1258f1c9d3b1c8450149a1916e10ec4d089b09be70ddc4ed891113f5343e4d58c7789da2342636c4772751312e39086390e8d27561bb89e51222280a4e9c37713e624444ec49cf8d563a4a4e6c3770016007470b8e6913971b2c0b6449d89d21b2c24e497788ce245a420c6cb108122de45b8976929313ac24c492b8a56397a45bc8b713a5241e3928f18916f241c4e7892b139a3a4445b84e518da252419f8c4b271924ae6368949120e273c495880b13a924ae4958c6d12921c94931944b139531b648389cf18da273429189d3266a4c144ea484189d62102636cc6d1d22274a636c8b7120e273c4e9933529022752483c907125526de1319444920f274c4838c6d1396149c362933523ae27548f289cc920f31b44e5852706ee002c2bb801d12920bf40c389d30d8a0c2c0e4815502de1e747488793139a071463b809f136e1db44834c7787ca442a636c3771222274a630c0cf1e5d312e1bb815502b2385c4e54c3fa9b20722609c5130a1a133a608c4db25b914662848518980b18f469f4bff8a66125a5fec17b1f892fee30d92c096f71684949438980be0e2257ad30125c92bbe87f829695db03cc75f4aeb8116533ca5f4ae5873a0dfc1e392f72c0d292e9968377122129263628e731c9649bc1b695790e2251ec16a8df314734b5c95f4a07a97a082a489c23f20dd2156a8d8b849073099c94d8270903f0b642e98696903b142490f47638b823c0a1b9ca4b06320dcc0118e9118c22fdc74881d518c228e47488c610ec63014748852f187e31840c384310106139c468846117f62ff498a8bfe8ec73a4463087631d2214bc61f808328060e5648886c300860e5439b47639d222b94603878d17f51c7e053881e8e3b114448544fb8a5e31dc979437394960c641b984fb291a472c5bd8af7108a31b4575852f189646342aa881d18bd13ee42291cb15d614bc270802f1d22340c8c68555291a1c740c386e52bd22bd45778aed0b8213ec81b911515f51c760508ae7182630543308c1086e70c641b9868789de2e0a1cfc8550c310dce18c8a4b00462e0c25d852f0aaa2bac8e586871d3a343c1b980a114762b9c60d85c100c654b481b8eef04ca0db21b9c319231a472c925878506e6292450393f311090dce88587a510c6061c37391190e3e1c7427b8aeb063239345c184d127421e041cf837324961fc43c2918d23961d8ca2e8af48ec7018c3b189131072317a74ed35f24ee3e4406790251492281c19f8a3a8d0f2e0c25d852f23ba3cdc0608f41258a48c4963935f01d2543c3434d0f98ea307c5268afb0f1a31c263bc4bb2b4d292e18c8a4b18ee343a73dc7252b89343e011852f1d222bec687933903aa340c6388aeb231a523462c8c630cc2313a687ce9115f614bc5268c3f02f6033c21881c70f3a1e843c9877b1a1e030462780a725063d6c0cc81069a1f119c6208e7b18e131de99a802298e713b43dc4c6f96ee44bc03c4201840240da634c39d087a18e4a6b93c498c3166c0414c3f8aaa4dc40414c01845a42a21c7c6bd071d292e18c8b7b0632292c600948b187e14bc99c8022987f2dec0118af5187e14bc0ea8d03291a2bbc57680dd20b530fe3708b7b140e2bd4612c63b0e9230760de942898030c64525942b16f73a44011483982f24c642c5883894970c640ca80231496166c041836d15d6472c5bd817b2902317c52481591f161e145bc4b7b8a5e15548e58aeb0e824ce4231948d05aa04d461286592a6217747904af982b22de2525c319032a292c04191bf02f64cfc6034a4ba31a0654600962891fb13b43c3c6ef11f91a1e2978555201e3e4415882a320761a1c80c4421884240ea18cc31915f2292c63b8c5718d21e1ca408c729497315c6348b7b183a0c6457c802306a60f5497190270f42020c0ea87eb26e2292c61f843122a6495a62bc31916fe2be2626c00504192dee18c8af928b62dec18c8af90f0e57a46394b7b96f631340ea8022989b0c64a2d8af896f70c640ec8a4b06322be40bf878718e60cfc885879f187e485c5bd4c0982fe1b9474e93770ec5256615e836a8d5f49c48864319987e0c64525895918d21abc2d4484182d21272357c31924e2292a18ccf3b0d5e307442083190d561abc60e818d12b231a461f8f3b091230244089131260605548f6934518e6343c8808330981325648868c6886331abc60e8f3b0632210663092fb18110c664ac8c69187e136c79d8319189a111c1bf88f910823e9c0aa8c73102606cc9a287d900ba465419843198912008c3578c1d12b231a461f84db1e764914970881318ee1f641a98e25234a4bc46398c6f0b82114c604831900ba01dc97285dd2c22315a18ccc73187e31bc2e080231e7606cc17f836d05aa0cc42ee831921a11abe0c3895918d230fc26d80231e763ed4922915d18e6204c06387fd26160cc49a286af02713ed64ac8c690a4649347da4f3b839e008a4acc95903a258924acc02312b25874626495983a62bac60483dd12b231841bf91bb1e76292ab12caeb1e8a31340118c0912b246eca3e8c60a7f3)) (q (ReplayFast.packedGroup 6 0x228a43bc8b70712089427f887711ea110c26f854715d2203a494c1591dc9179e3148e7280f323d445b8389044a13fc43b8521078e179c221872100f222fc882881120e637ca03cc3dd116e13fc47a84430712089443b80ef0016004c494938700f211c4497889f1166274e0328f1c925f1c844974929844a13fc07788a7116e23d41ee838910ee1c8435586cb08e224a4497c4df08863aac80b49298a4222e4459891f89a644ca47ac8a7116e0e2411284ff10ee22f44e989f31ce61c848918d0f0e9626f430e89e68e97034439084450e95229e1c48931127a089445388b709fe0e24358844306ee24444979105102244c43c984df2c0605e40ac9283013e23d4355876d125121de46789f70886137c1bb9107102224fc3c98be1250644ac4e38a03013e2474362876c89ff08941c488b709fe21dc46789f7123e4fd25f0c37702aa056424e89e4923f10ec4da487797c20e241128877187e247c1a983d525b2539a61fc00b003a30fc8cf816c923f22dc1c48225001600740b78c6d123e22e4454818720be22ca48fc389044a22dc005801d02de31b448f81591ebe45444d3880f29c1247e112800b003a05bc2bb82fd1fce0894005801d02de15cc00c8e1b050238ac48f834b194138ae00e857705fa0d2c1858ca10d8a257270dc56d0026089a636c56d002622f44a889d902b231b47f48313044e3f7a650cfd106263f82636c01d0aee0bf47f34c3f8dd614ec1bb84e90932141c650487790d6002c00e81d910ee467c442816f29252f8611288b10712260c45b896706ee10ec29f89111335268640793fc8a7f25ec26f837702b244ac24d8ea5013e3884355899b0eda008a27fc22509fe22c41c4898309be4b8c8a887a5101e218c45b8c4b221a151c4d08df289ff1d042b685730cba006414088b70c86004c076853f09fe03747d88f9d06c23e841a582a11f4a0c947cb453f8ae60064140856d0026089c1af8fb120fe0ab484d44ff8c8603747c642258a7e08941c484ff0d6222dc5f0888f25c222725f0d10b0f4a218c917920713ed251626d84f58876509a112c4f5044a13fc4a283890d6222dc4f9920711312926807834b203925160058573003238a4a0787250502539c8ea934305a202f48a642259cc214fc18884ff07120ddc48c89111c52503c39294e723aa4d0c3428683044a24c2482cc3f12092496a25888489eb22dc1c484ff10fe13d44c1453f89fe13c41c488b70ae6120c1bc80190ada004c29f89251c5e38c43778c2901ca0a0432e8477128a49a421d844308822a424a2cea91c560ac473a4925924a22da49ac63d18d924964a884f510f514fe27f853f10f60e244a888b72412251229fc4f1001615b4009818d0dde46b403e82232bfa06e227fc389116e006400984ff039e14fc4929439014238c407691c2924b14fc45b838909fe073c70d892524de276c4fe919f1269249670d8925116e0e243588a490dce1c8426d8be0924b0ddc4d388411249386ea258a4897c310ec9484a49871222dc27f853f039e49bc4f3495f89e21bbc8f095452bfa46b2358c5230a4e274a29fc53f0a461ac229fc53f0712257c4fb46b18d62203c8fb88b68a7f1ac440783890ae615b432f88b709fe1d0431c86531492148c2208fa70a7e0ddc4d38911136129260e78be1126229244f94be18cbe13c42b685651c624cac47385d913521714758495f916e0e2427f865f17c11ac63f391510712197c45b84ff17c2197c278856d12be4cac358495fa216257a5f0c1cf0ada159470d8e608f03092c11c906e89ff259c4c18377133624444bd851f0f02454427f4781930610ec5f0897a89ff442c8f28943031a56ea1c4c8b707121e0427f887f2bee266a27fc5371c62250c1bb80d11c061e944cd89110a5e3a2478c897b08621c6c392847b0a4e267c27f874b078e262c63b896e8f030e2474895170a5a27141c48e910a6e38c445b83c70f023c0ca758e9d20e61e74885895c9e0722dc1c481d32a2e14b4748800b0032004c05e8e8181ca2264068961a8f033a0474889e0871322dc1bb83890f02244474484311e0622c44bd8f2110fe11b44b3866113153c861bb891112f614940bd83c7079a48d438d87210c6250344cf4f03a39614bc1bb89110a6e075478c871b15f2343c44285290799343e1e390730f3a4b8a57cc3c7117221ac839879d22451e064cd88c90f020f1c29b8af902f613b429b86eb1a1e433428383d50a9e18c4218923511312be600c801d037e120c74e872f0a3a0f3444c4781939a07540cd934d0a0e343c74e88c90f022be2687c4ed0a6e1bac650d37921992be64f289fd0cc226d23c0c3c725c61e743d090730fd6276c8e289a6879b05ecab94389916e002c00c801307120f3407780d101ca27143c088b100f63d6a3c0cc770a5a13b429b8483003a00640df872f0dd64334a7383d4879b002c00e801900261e0445a83cd231a05bca498ca08f0313b429687811e0621fa3c0c52d227e075444c438989da22dc1bb891123963a241c483cd08d221ac440888502f6138c1ce847b25c61e7c3c088770dba1e8a1e6c96f03aa220a1c4c52f06ee244429b86fd116e002c00e801900262be445a8ca102f611ec26c93e11e321e743cf871b0a4e47040ac9131242e1f7498c93c7033a0f34013838895f325dc790817b27c21e7c90b8f3b1a1e) (q (ReplayFast.packedGroup 6 0x137445a93fd101e45441f888cf0e420dba1f8d335221622a21b7d3fd10220f1c80b90731bda22e42998f1925c21c94467434f919248a41b789c5086a0d3a1b7c377080a24621a7c52310221e4c40987fd0fc2203c16d84dd0cbe0dbc1e388670d1a449c1f88587069e405caa984a908fa178c2bf86070e0a20a441d96030d650d3e2b98577003a006474e834d069e4ba417e828121211a3626e8813242e1ff440782db0d1a4a9474e92e912ba30244d8468d85b612ac0e0921b067e2574974868c8f831b84a7e880f23b24eb23a6c43b28251a3626e92e1136a0e7421d80dd0f82072a209c4132872032a2fbc1cf2bbd104e27f85e1082626f444788b701a217dca1889f68bef228c4f945e1916e178422184dd0a4648042a045e18826220c2919305113a228c44c441387ba13fc06588b70032004c23880e5001600641ee80bd082610e406880a71e55104e1e3888f1102148c26e930527fa227440791512562442c209887b0c620f5227fc0cb0016006427f81d3200a3cdc23680bd0bc2032c0e98e91116e00640098e808bc3032c74889c489ff032c03c88b70bc217dc1b281d509fe1d3429b88650a5e3c6438d87250d1a4b8c3d087eb10d652044e3486b9a1e221461589a690cb1d34005801d02de00640df85370aee120c1bc886b25d21cbc2a4943710c921ae2bb800b003a05bc17e88659d0624f23a6c019003a06fc29b837b09060de400984e70a56151c397836506a6064c3a645f7819617840ea84ff06ee0af416882d70bee05ec4328e1702aa2414439486581960b4404185e18196002c00e918d02de219415e82db05ae1784a4985f690cb2194005801d231a05bc79b88b706ee0064009887701ca01ec906886b11062204442837f02b23f2243bc8650032004c2368e7090cb002c79b8019227602f423680cb05a2002c00c80132a7a01fc07681408d1b2be445a46418c8217042e388e88c8326ac2e188e08c7f03447dc46358c7243f22a3c3770016007470b8e690a7f1b440b6440588d602dc20243818a62397a112c48306f213ac71740cb844a032c43f42d989ca0d0467d4225844a01e416c898312ce264c3fb88b111be002c2b685650026171c03385db00fe3c7a16cc079116e0b641c085230a7d0e0622084350702262a29fc993133e1056370872109ba4a4216cc079044a22dc4c988df05b2262c2e184410a7613742418379005e46cc2a3881312ce148c3ec839d11ae0eec4a18e2f09d638844cd872510ed0b664c9896713360e7426e8e430e4a25bc9fe880f22a24ac488593fb2c26250a112c079132622dc065887f044a22c416c898312ce10ec26e8547101e454498442d989de07445c1899a844b032c43f8079116e08944c5896705b2260c20a8381870225ba20ac3dd086611b41bb93711c4243c216cc98b12ce10ec29f837712ce10ec16c899309ca266c29989230da2127c0aa912b013e558c01143819c86266a112c2250cbe032c43f8079116e15cc00c856d12ce10f4aa582810cae18f485190f700460b2c85f82a31f7e0484819422580f210544c940cb819608941c0899b0a5e1c94112853b1e3111fe3558eae8703032c1c044158b82259a1c0c8b7131611140778573003215b400980e70cae24d2112c8b700f2264c4c5899f0c721c849e2885d0fb2217c3f5883312ce033622284e10b820e7457a40cb80f222dc1128993133e1b8439080cb1306110c26e85232521032e3908967073a03bc432837706de002c00c84ff12de02f41e38439014e14a431a8e1702aa4a0c3c892b12aa61f2c20a86410c7e11f423f8e11019603341c095f28c6b25bc29483c712f6388423d8c0d2bf1089611289830712266a27fc37700160dec00c852d11a2119c27383850802188405d43898a761c942978f18844b01e44c988b70886137429189671336150440792b101a639e43e6896e80f318d403c899a8343018c4b34079916e13fc0d0844301de08941c48377001615cc00c856d002601ec45388b300f2227c032828101ce088c06982bf1dae3b3c7668ed108ee0abc3468ed880f313fc07782250016004c03d88b70342110c03c83890ae600642b6828111ea034c11388e6914f0e2411284ff00f2068445388db01de002c009807b116e110c2b98577003a00642b6828111ea0bf41138e5108ee41d247ac35307aa5104a7348e78032004c07385730ada394423b86571f363e541578fba91b71bac077800b002601ec45b8019125e039c2b68013044615cc00c82810aee0074a4c82fd01a63b3c76a8ecd1da60c4c1578cf711b5229e27f80ef044a002c009807b00f222dc0d084430dd615cc00c856d0aca12f4453871711ce23d42ec86830502039c111892f1df2455c77f492f80c6018447048f5844a01e437588a7097a1c5c2b9856d11e9239e45b84430ae615b447388f58ba6195a473c8b301de002c009807b0ada15942ec889f0d06274a453c01d00260f540c941a1871213fc03c8983116e089445e86eb0a7603bc005856d002603440bd81c70f3e485c453863107aa254486684d1044e068403d89a922a6239c72889e6914f22f40bd88a68c6b01e427f8225071222dca0786310c6a260c45e933512a205fc453ca7d135118d603c940f0c621c9437584ff0c6a22da451c7250a7621de29a8f1880f3229c03c822510ee232445a8e730c52) (ReplayFast.packedGroup 6 0x148c7e3489d88922272457c8b3115d067e272819e91cf1494838469d831a1a7209cc1cf0271239626c931891c3139cabf41439166050a46fc6eb14d5236e2c4918091af148448f44c3890e130a460c1112a8505e626c8178917f00dc82b48b98a5e4772440c37b110122de72d80788a23397403c40978a22025a04dc09b2b29145e2988516916b38e403c48b3934601e2454c4e111c9229e0bf910e91470b2495c421d83de087244fc0d320691f4e0d695d286e30dc43e9489d89ae3cfa1e4c4d70791181621c86048987130c84148958a4a515a441c0b72c1d220680d807890f7136c96448778a5e5282439c52b2b09015e997822700ae45ba435c6ed0b62396236dc55f0ad61bb42e694050db5219e81290190496219c0fb8eee90cf40648128233200d1a06291868090cb3f643bb483b82b22c3a414ccab1996114452e47e18a622aba126c4731cc611da11ec23d0fc22e04126824b1df51f8611e8ef720ce093c83c423d8fc208f411a82371e1908f63f08f01047a42a23f0c233047608e47834247848e1f84825823304764132123c829266e08fc123906a9053410481f824d20891f86115823118011f063e082a9054e3cb23e0cf4905563c923c4c5231c011cbe0e895c2814b149c052815b03891ace0fc914a8d1b05ecaee40cd8ae6159406646678a5e15549e9865389de075a320c4bb26bd18fe3f4885d18d118d624b8305093118b60698fc08c0f3a442a3436f878e41ca066ce6506de03322f0c1d5269915de26c85270f3a44c44e78f6089ff11143e844a98dce199c885447589b6408c95889a08827206c3be810687e303743218389835e072a1b5c377001600742748531092e272c2988e32869f073c1b540cd86ee0dec234852d0805032e0bd943e80f30d3c0658079019a0fc44fc88b7071227ac29184410a8a4b844078a0122a24cd42094389803200740df834f019601e406683f113f222dc005837b090615b429b8e910a8e14bc1c488c113ba05bc4ab8a0102b218e49718fcd0e96075444a43f1869e03340658079116e0fc4460847514021c8497187a122a21fac40784a913d6151c2978977267221ac4e044a989be441c9fe8431122e270223ac3f11182228c1c4857f138227ac28e831487e33a444f583f10952256c99a8a010e420fc4291847513ba11ec2698fa7256e203c44a92a51c86270223ac5730aee15b42b2847489533a444f585730aee15b42b281871202277423ad2fd1271106623d84d3202d104e885895a87e310ec4d6434f80f227fc066c8b70196033426e8523082611042a0880f22a247642548419069e4b8c1f888ce869f22dc06680cb069e104c20c80790a46232449e891909ba11042a088130fb2552c4d885c10f1230444be88ee883322dc06684130a4613742208541101e47642548419140622dc03c80cb069e033429184dd082611042a088130fb2106423a853d2a9611dc27f85c1136113fe45b80190026039431f889888eb073caa584750c8224644d888ef059e304480a824b204111d62b6801300ee0b541b1826f06a6089a20cc8b7019a104c22080cb069e14f42b98577003a006420c84ff266a15fc14082fd0a6a11d483a44ff883222dc065834f019a104c29184dd0882150440791d90952204c3ec8079113a2474aa589b50b824a8c60888f100ba38b449f441989fe22dc1a780cd0826148c26e84410a82203c8ec84a90a7a11bc29a857f083226d22bfc53b120d106606688b70a460d3c26e8413088215042e0839d00f2552c407881510664ac42b9856d0ca615cc00c82810c7a19e420c82a3214513fe06588b7019a104c22081cf206112a63908f7488270334065834f09ba4b8492289fd101e454488580a1266a27ea066c413069e032c06684a91d2227ea254c34f019a22dc0058573003a15b445f89fb0a8e0e244ed816f0ca627f40ac86431fe1033606580cd00f213fc254857f0bc252044f245e18afe032c066807909fe14dc241801d003214ac2a381bf0e5d15fe45b80cb019a01e427f84a906ee0064009838913c239a48c686ab03aa536c44c80e512ba03441a98fb289ff3a4449589e0895322e42a388c8819b002c244801d019a05bc1a78079116e12a4464815909fe552c4d885c1087a19847f68469138913fe45b80190026226407280d11ef112a60058489003a03340b7834f00f222dc2b9856d0712194caa584a902b2233c729863489533fbc7f885c10c7226d2238c71b0799033629380cb1d2211ec45b847114063a7431c8f7510b6217442f87dd0fb21fac41983c7138a3d144d880cd113111c674884ef1c7a545c4ae81870a5a55644e24413869e279c45b8573003215b4009865701da18f406e8fc086df02dc316434f882613fc1a788bd0016007400c801306de223c23889bd095202ec31089f30e6e01ec4d4806312621b440b7892913b112a671d89f288e30d3c27f836f111e104c45b800b00320f740538439017a223c45e800b002601ec23889a900c63b121b7c4ff069e27cc065841309fe0d3c45b8e43137a22f41b789f70dc21c8496589a888fb52044fb436f8a764cd439289511e320cfc299904313b10d3e20980cb116e13742f0834f1c860dbc23e853b266a1c9478c853325c61e7c8a89217101e4ff44a393f3137511f6721836f09ba11f44e3920f27f911f629187c086df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ba2016c1f3042600b416482d1059e0e7c40282152a2e3a442968282805b084c01681f305a20b241b383530842162622c858c884302845f6944b0e4a498c5ee439f85922f9c1688be3073e1c743148bca873f2f8c5f3871d26ce14d45e54345836e0624829421585920b44167869905920b44167821306ce07cc1a9871d068a472c2979367073e18a410a8ad6868b46345708ba517be2f3ca4d833f0a5a0e7a141c71d179d084e01681f3059e0b24109836706a6289451a8e0d25fa249451741f3859e0b2441581f3146a0b247218bf483e70b24167802d2a8e21b40f98213146e28bc97d91e50a3e22120f9c2c9105621b40f984591c862fa20f9c2c9005a0d9caa3886d06220b448129031084240e439b81f31ff2080c1418c6d149107ce2c481f30f561f0c1a1834502f62dfc97c4421850e403c5248325200e0ab415784211f2121b616782d1059221b45fa8a371d22472c571821517e521b641582cf0592390c1098e91146920ae16782d1059228c45f7872128521e94431886d17aa0b24168882b17dd21b616482d1059e2f3451880cf057a029c49a880597c61a665f68a311d22472c56e821517d50e7ea8b8555227e10c456f8bc5073e2e8a2c6c0cf0f11105e22c943b22110bd62808221036615ac499427782d206ca10ac27726da02042ee821524aa20f43558eef00c6536c5cd42b58c7a105a13bd52d1785085604085dd1201084e16782c9140a084c517918d059e221416482cf042628bc437886d005a085451b8a352ba209d6a408a32842b495451292e3293615dc19f8a3284270b3c16482d114624fd42298a28828b061c474402d86ce0b3c16882c9057a2e445119429019e1e845b88e43172e0d4c5c3802d028a200c48f8213042a2e3ca149151101e16a45c54215a31a05ca109d4290f421dec109941d00ba06cc56988271715084e22b8b8a828b3e0c7c2834b06260ad2016cb911446390c5cb8353170e033c46c88d51ca20bd417b936f281600540038145123e15c434c82811efe3e3c7be8f7104ea09dc1098215005a281c7bd402d8b1a00b44024e51972247f41a98e508f1f15ac3c74bf98a6a2fe2729c05d283939465cb8e438e421f3a71dc459019e072c8f593e49c731d649bc47558dd61d643aa4e3388b2509a715cf4103823f3a480cbc900c62402038c1cf00e206ca24bc53109d2125a708cec71eb209141258f431ea6458409b8f65076a3da25eac7470c8618c47a38bd49347188420280b708d6220c14d91610bfa268a700c2f728161a9436b4df380060b540ff88389bdb203c9a4441388263e9a6b2c7770ef6454440a923d038d358e9538670913b47fc44e4d0f89da3a6267dd217114e05540cf4cf782e2245c1844ccb899a12ec09b8135037532d673493532b1532ae2309396994313c43d14c6d86024fb2634cc691e3a3e2407b901298d331a407d81031d9531a677380f91f0130fe56a8b99067e2ed2608cd7906fe3712606c6b50d51302629a8406980313a42674be18b2e09842ec4b81899e01440714af98a6a100a57ac73b0a6a02f2557c6d324092a26545903094fb0cfc8694a6ba2162bf216cc0cf05b1295e05b84069407177487449fda4e21512055c32f015527ee10c833693f300149df4339831a077c19c49e7aa4a0cd24edc4e913b527761bc8079116a255c326842e93b7273c363870e93a70d4c70749bd937a46b24e7c5950b26125a4e5c4db08a6509a49dc80f24891da6050845914e51d663b48725192e1454651893b13962c340bd84e3139e331c34084530876333465a813b0c9a13243ac49cf83aa0d9a4e5c93b0e4a325c0e7876906cd24ee3928ca3192e141c52f893b2a2e331c4e3d2710b5124f6003807c92771c945868a5f194624ec663852308aa484249dc72519462c342718a5f00c605ec3b4893b127a271c65a80d127c64edc27c8a571c1e33424e3c725161a297c651914522a633323b4c725192e1c941a98c850e9e141c4e38ccd0ed20b6c99c8cc70a46442c8a8880f0632328c26d85410862111c349862119591da639289c7199a0d4c64281870a0e297ca1480cf0f3e1e848a892170ef6203c65185a9198e545c8a28b0d196a2de40e08768938f1c944e38a5f2852454440789cb06da328c8a98b0d03a616a466349cb8e4a50a418c9151101e1e7c90e8353190a141c1b082c9172a2dd4668913f198e16a465149c7938a0b3c18c49c5a9f62c345bf8cc703aa0db24e0c6eb09da3a4c4dec5930e2d02ae8b385a1015526d60bd86de935b0a5c18c4665890e541a304c45b07a24f5499345e381060db22c3c5870cca178c1f48608935700141404483890a120c9e5457d84d2091c1984255890a120c93941f184aa15f2014c029047e07c201cc03922e126a62f68656896f12d425b49a38a62101a4d0d163065e125a4c0c2cd1d1e09b24bec205061125de2af85610ca9257622a84591ac9255e009801901c5254626a926c928f251c228844d151d251e54484591ac524fe28284269273112c78b4935889e55ea498c3552aea0d6a497cd2306fe351a495d14506b524a633381dc9217347c2258a80905320a46658cab1216297248fc00f002a038a48ec6552332462a48ac52d0a5e245248cc6f322fd245e0a6816e920f033c4c049059862503a480c5c11dd923d60d59415278123c604594f691d3) (ReplayFast.packedGroup 6 0xcc2076d35f06bd00a616d802906da079c9aa8373010614cc1f88def04460ab410380ed0b9648b439d42ad83ce4d54931838702d64ab42e5820883ef4204150909c8053082c16d86a906e600c4077836d010637bc29983f10ef20cc430e811903ee1e6401490491f260ab48234029805242347d182ad20dd00a632f82c70f6a1ea43d582a300523d323d5c0291e5d1e6684a8fa9055a41ea3bcc779047e07dc3cc90ab045641ea3ccc22d12251de682c904f049608cc77981f7208d1aa616d836d1c920494041853307e218741988245847e4164827824b1de508fe1228f0f047e3c22122c2451edd18769aa85cb04ce07a491694c286df0de41bd842700f103b60f380ed040d082e105926f06de020a301cb5316822d7c5a595411671161e9188c6a89871a54099826e86df082c299827a865f2f6c8218ada856714944a8420b80620b6c1b683650c3e1cdc0f5835f116a47c49ae82b305121684197828124ce0034002935f26fe1924ad086030416108c341826e865f187c39b85a105b619148bd868f26be07e498e42b38c3e0b6ca3783f7025a1914349403185b600c41598533065e09ec30f9333294109ee404827b0e750cbe16d803124de075499a944d065e246c970890c865f161c306861705b649bc018944d03aa37bc15983f10af6130c2c3860d0c2e187416d926f006251341b781d506ca37bc15983f1266a0cbc2be8325144a1b44184432f8af61a242d8832e8b0f0b6c9378031289a075415993350e6e1b4451244c38b5616dc2be447d8d2616ac34b40d7825a035c2d5869286df119493782b30a6607541b787370e761b443668def11e621b21f8c5330e4e1aec39c436f88ca49bc15981d5266a37bc1b788a116fe24321b7c61710da498c512432f865e428487d82af210d0cbe6198c511886111c61a431586f2281c03c42b3806249bc16d80830c3e51bc14c80ad025a537a111c2db23aa11ac967861d06dd0486004801b02de357a065d2e30f3a1e4cb018cb8806349bc0ea933505b6079c0188a8d071e048415987371ce61aac23e831501964b3c11182a707e2371a065c2db24de079c0188a8d071e0484159847d062a1cdc3558e7303aa4cd42de80cb0d2611ac111832f054e0fc66e58d911b5a561c6b7432f9b720fc46e388e71af5032e16d926f03ce00c4546838f02420acc23e831500f21cdc3558e7303aa4cd42d58e130cba1cec8ea85f90a3a088c04181f90536027c08984c31b720fc46e3832f0f3a032a261c4c302f21fe43cc96028987372c6c88dad17b6032c39080dd078e0d043ce8e230fb911f623286970d2616ac323857b00320de41bd8281140e044c14d8082862b49bc0ea812100620acc73993890e6e1aac16d838f151a079c99a8079062a475423592cf06df384c34943158a460dbc982847d054e366418a8db488fb2d1c5a880dd20a24ff21b7c52307e20dbc6d88b4d25c605641f243f196860a9c6ca436fa7fa10d4408832f24222d5a197d13102f20dbc3908b6c85670484937861f01050a9e97f817884472d4c5a58b4116c611ec29380dd078e1c84ab881ca8333111c3404121a4de00c41c78a8d03ce075499a8533237e1b4439b948f0ef208240908219245a066445e92e1119d06665bf847d13d5048677a85330da2587c17f8a8d2a2a4d6a076c5cb255900c60f3926f266a0b6c076861f0062146439b85a10242035c089812d015a02cc349820b0b56095c2e984c3033214cca5091350a2a4ab432e8379140d06662d0820b04ae079c72b917b1532212448c833482430b6c93780ed0c3e180c39b81d501de0a6c2c39167065e4fb400180050d52048423281990cb61a3a0ccc61f08620a6c99a865f0d060a042b49099044646fc0cc83f1054e0acc79942a7858e1ecc40382a70f810fc675e82b307e23b7c11a8fd487e3092c1198edc83331eac1f8819903823d3a0ccc2b303323b023d5c1c10f811aa616d84228c0704cc4db86968b0f49bc16d80ed0c3e0a6c2fe860304521cdc2d085190062079c99a865f01de108c090846522c601e4354868f04ae172c26192ad0a3614cc0b887ab058e1ecc40387c103820a9e2c382a9054e3dda2c3cfdb1fae161c7ee47ab9eaa0ace0b881c11fa63dcc1598fe287e32c3c58183f1160d1aa62fc86832a9a1972211c13d023b52dc34940ed83ce49bc99a82db26d6342c08e861d0c2e4cc4428952b000a001c0058037037e1aa409e80ed1bee21b404184810a6621bc24f8423097612f48ac86950f560cd2436c51511ee4ab2354c61724de510416d868904de0cb41928219245a4ab435486bb0105047668581e70e6e518c8ac85a10016020c299886f0e7612ec25e9567255903b66fa820d10a2165c510868f0d2e04741378217043203b4436865c9443540c51082070d1e53b42af85610cb928966018a23a5c2302a503c465085124d627895f12362404436b4901801e000c0b948d989d621ba1f7c44906fe0fba46ac85718f921be299936b2c1a2ffa24fc533093d21b62b08c4c905705440df48058bda19f48c447c3a7ce176a2e4c5c923611eae12b8a20872f00fc1cb469d857a040c07b8f9e8d33157c9dd46418a56139c897807a884327e49d19476873f0d4c34e428385063fcc7ff4283850640841168ff6850708c411d8ff4842b19045c142138682410a0f9c0610676)) (q (ReplayFast.packedGroup 6 0x14b40cd948119790cb644283dd03ee32e46608b0502f64b8c99f874b197a343c658425d831a13c488e86ef23c23964389918704b90bd66eb933f1ba5045e27887150372045c19b427b8dde1b5a106c523186d07de0fb8d4703ee008c0cf820d03ee0cb413d82f50a761c9429a8f190a7a25e424f8d45248e203c8a894290396221406e90691a69127e3148535031a13c4a078c4925a617a42d581dd0d8246c405b8e6d07a6102424a81b8865b07dc6a3827b19ba40349298d4485eb09ec3e68d4684f74b846a4420987a619720fbc27b110a067c1068209065a07dc11b84f30a46130c6e6427b833e083410481f7266a0c64106819f041207dc0e783532bb107de196850b093e14d439282c70e7209ec0fb888518be38ec62e41f7839e0db452482d522b20bd454d81f68a170cb4291850b0506150c2a284db0b72221422c8d708b73073c72583188a17398471285350afe1c9416386b523724d9c4848610865b0cb428585f7266a22142798dd28a170cb43e6849f9ba60a0c923432d846e0cb4a1c8885197e0a0c2d489a7134a20821edd343200e40941ed95db0d720bf480e8313129625348db43db8eb22e54a06868510cd08260cf820d07b6127c0cf92e11baa491c407915104124b846ea9247101e4ac46e88d7708a6375c6bb8c6320d208f46da449f833e08341ed849f110a4b846ea84f3a4e2491a24fc045093d12de22c912887b70f6c25b88850a464b846e884c388b227f225bc1cf1c9652121edc3db093f4b846eb4485938e35da1edd2e11166278c49a872923a908de278930f1c7a08da196c045028622144e389a485ff22cc9b94243a59a174c27895f112bd08361068b7f16550836121820d05fe2dfc99a8b5885ff2dfc17f432b8e42375a17fcb55016a2d6a106c243033e0bfc1068c8f0dee25e44578d46841b08342918d49260a3512106cc8f033e351c37785351166083217fc2ff062a0d4c9758b7f15e10c565bf852316b64c145ab42ff85fe2dfc9708b5a841b1ee41c786c5097a423c10642ff86a650243aa81ef0c9a01e43c54243833e090c5bf82f38a7a4e249288b188487090c5bf8b18848751641218b0505e62d62121c24305fe215c6eb85e718c50bfe57885e716b10bce29a8725255d0b1e29a862926cd090e1218cc0855b48a4141c80f22a2093e8858cfe84930b44123c1d906d9090e46a8b048483017488e423f8eb2503211ec0dd273108de1a984f128221d52118d433285108ae03a826684370204787420d906a1c420d7c6c5235206ba05ac63b2342203c92284a509464e040e440af815e02d2105c3fb053d06be37794510d8a39cc3888365066e55e4448419f841636440cf92e11b31067e6cb819f167e08346ca8e29194d067e694933519da442c3cf9217035e36540cf8ca702aa229a0d7c20b1b2234a499a8ced2216454440781af1b26441c2298d60841b34a499a8ced22164544407820b248e3642105cd97137626e41058d952ba2329a105c20d167e082ca408d988417082c59f820d9d2234a2105c9bb137234a48de93351b2a33b4adf94da835f503c9ef86311b16358406e843b035d0826a148884840f118c6e8962d1b3235dc224903081db069c07641f785060cc20efc29f052e5804a7141bf86560cb40ef41a7a2c618d2094c1df23361bea076d4e913424fb4b0f40858c96021206bc76715fd032e8d8873681871de412340b388ca1a4a04ec211034d0116a1c80288083158c6864031839e4d12014c2db0052082ca2681e70c3e0a6c05987370062010409680d702261a4c11192eb008a4fb4ad0864506bd011601482db041651340f3861f0536010406b87370b42044c11192ad294214cc28e92eb025a1a4c31881d50d5602dc04f803103f2207c36c869f06be4d449c4804522a2203c2a180cb0c0501169718a6a8083392c014c03105b600a49678041008a00f40618a8d04120db409681250139030e42894630e6d027601e82db0d2a030c137800d26fd011601880290082011416d833101da04a48608231049241bc04e8f0882530b6c121824104563c7c04e908881db0b6c831904f049e08dc7799047013b04a4026937f0d290116018802905b601141b64041805200c402082db06da15f4022828506621a549928097847e418c779824f209d01161348271009a4dfc5e940418052082c01882db03ce01042d08045041a002c04b868f24de020c2998a4b26421ceca10835f0b6e07dc85a409785b60db416d8029259e01042d08045041a001401b860d012e1ccc3988007037e027204bc50b07b6119434a80970279027625b960d0105011602082db0da2178a020c2db00524b3c39b8041008a30ba020c737040e079c014803105b60274a9582ff008251841b680ed0986086c931872506bd086e39b861702de00740ae835e81db1cdc04e820728c2079c0188e1b01da086c9c883f124590276103873703ce00a401882db093e0db41b2871103aa13cc04e8e1b01da000c10d8851245a0c2c24286a500ad03b6018937f044e16e4076409d85b60db439b820703ce00a413784c3023201cc428830b013a088e1bd8314813b0b6c1b6811906ca1cdc30b820b0062088ca60809d0e721c9c17e409d8a0a142404e422385e647bc1af421fa14a0d2c84642079a162a3410480030062087c16d80291a162a341048037047a) (q (ReplayFast.packedGroup 6 0x81c0cf80a7055a11fc354872129024b8c3d288630e8e0dcc31888770c3e0b4439487370d261a3c2308079139217246d846a9910a067c6da8d7708c2112c0318f6b296a3c7223fc8850a5e081c3929145294203a40608c60879b066c0148885040e067c156852f0a520f3438d94a106e5066e156852f040e067c294819b16aa11fc5a48d030e3a221223fc3c7086e11fc5ad86238e4218e4625885b10be1f743f5934a88ff4cd44558b1883370ab4103819f033611fc27686230d521c8494c92e30dba1e943d18863239a32ea354c2ad13ca278cae88cc08c4713b4297857f0dd646f43d1892c88ff11fc44294810df6373223fc47f110a081c0cf871d1ba111fe1568207033e221438e847e833714bc0ea819b1a06188c35494811b611aa63908529078e4b8c72695708c4714bc68181d50336188c6d88db51b5e35a473d94908c47075431182150c621aa481187ef0f4a4b8a354cd710c6b05ecaac46239ba226d46bb447185a24ba21a6cb59055a0d3427684710c4627844ef8cff2462375c9478cbe8c470ab4103819f1b9e0dcc38e88850c3b075472545ef8dd61d5c2f74471855a0d34103819f08e223f42f0888515b202040538ec901820b4478482bf17bd11c62388dcf0c2f1c843464471855a0d3427689e113be375ca088e38869b1874103819f0a520ab423886170c4622146eb8dd319fe093c8a2817b067e1b943cf8db3243a0f341a6831c8c470ab430b8207033e075423690311bae45146d984331ae9185e2388dcf1ba633fc6ba824f0dca213c55344718c2e081c0cf8529055a188c4428dd7228a4de42388db28c474ce428393791bad185e30b861da902374a30bc2ad040e067c30b88850e3a373a30bcdd703aa4952156c617055a2d649708b5b266a2c6492884db166d0ebe10783ae8c2f2dfc156449f8a0a145439c42ad855a37245a98207033e127c67c910b24621e846e58833281e18c462d8cb91ce61b14ae386010e2237142de8d6f089219c224fd3351b964b8c3d2886318b632e4ae3879b1b890c562238d7485e7187c16b81f91ece0a6404780bd000600cc41c42ad893e0c541798207033e127c30b82ad005222140ec80a71e82532406042ad855a2d6230bd3350bc70d4c975831885e7127c9c48207033e178c5aa8b5929e6203c8ec82f30f362d6a179d33505e5178e5bf849f9b9232e46e38b530bc64cd434f8cf8880f14d43628e730c4616b21cbc4f113b2275c9478cb8865703441ce843f18590bfe22e86e3056e21b2104c47d0d260e5c1e8820885eb031c09c420785fe14b4a8b82ff040e0bd479b8b551ae25234442952d2a7a317217ac2ff040e075444282f50656119c2cf80830c420b4434986310e421d1c43091af25c62d62195c52d16aa05ec94c933f0dba37342768d0f27261c5c6b88daf086216f45fe42f585fe0cac1038dd116b631dc0bd859f05e90bfe195820707ba07dc6e28dcb080e0bfc1b682d118b50bfe4eb81cf110a48c467c80cf22361b743708dc709e257c44de82ff1b91101e1ee81f7080e127c62d440787ba07dc2f1832b840e0cac2969517080e0754442861716aa35c423f84ed1a1e4e4c3758daf086247d45fe4617910a119c2cf914501d235d46d98907087e3ef223fc88516aa35c46e680631b9e4cd49e4847f0141101e29693f70aa61554a468f3709a210c422d888516aa35c46e68daf02f62ff49f193c30e0213e21cbc69708020e5c203432b840e0f740fb8dc50f9a3722103c20706e6081c1ee81f718b5081e103961d0655142e2e0832d873a0b0c38c432b87ba07dc103832d0a160cac67c8dc71b9648bc42f88330c2e52e444246179b9635bc2e08457244d142e1ee81f7093f32e42f38dc8865b0f740fb8207093e371c196850b1c962212285c50b058618746b7432d865a142e1958dca893f08dc6e5825d065b1c840e78616840f081c1638b59065a127c354850b291a54f41b6808115b21d9c01686351e1d142e103832d093e1aa416381d5110a142c37d92e30f3e33ec67f47678cbe2e742ee950121b11bee8a98d728a1722148a98c9a893f1aa410382c7093e14b46879393033610c444284ed0dd61c5c2858b19166e2d240c396048a1716f42858884893f0b1c24f46a9840e0d4c196925506ca07541648ad90987020478a432d87ba07dc103832b858e3722103c32d040e0cac2618b5b1a02375434fd10b19f61e7a261c2070656130a31ac33b19f9187622b944e8987130c9188b18898748c40bd933f19f90cae19683dd03ee179c19593f71b910cae19685e707ba07dc195888503aa3722195c20707ba07dc1958b5b1a02372c0bf852d09da343c9c98d771b6a10c427193e323ce2ff2195c32d0bce081c1ee81f71b9214b46879393086248c43e88cf4840f197c1ee81f709860cac30e863516b6372c103817b1b6a18f4a3a8d768c6b0cac1ee81f709861874a468b532902371a30ec1d50bc5180e22b95088657180c2968885065618a439d871b0f9e2d6c8a98d768657375c19586178f9e2212301c4c307ba07dc2f1cb531b8e52046e544c3865a0f740fb85e70986372429684692725130e19685e70dde2214261852d09da343c9c98717086216f42f18b5b1aee2ff46da45e38a161f445a4450b9aea2ff46d944c3865a179c24fc3dd03ee3722196c32d07ba07dc65c8cc1160a) (ReplayFast.packedGroup 6 0x22a2263c4c7106d209e22b882680d70174035443f887e2ff24fecc451e7203dc57649e58a56139c14f8299011e56f24f1c0912b792786a74829693bf03cc76d49dd8da656da4ecc1d723191f860b587e093af139c2e449d188c64dc24e7c6d10e6d0ffe32183fe8eff14e437c877e934f0f1c4d3493ba2a2136c49d49c996fe2daa4ddd1e516d926e688886328d8f1bac36386cb0d6e1bac3ac9576936b4ab443b482da9fe20b24bcc1d12ad5245637584ed0eae2452420c4f10d9605a461e88410366424c4bc46c789d21b1c2e7870e935f027c72a49a788664e92145c6cb051526960b387e0851746a414549a1889a44924bec48118dd0a2e3658169108230f4a03828b0e2125e6145871492bf1b2c9ad89cf0dde1c524a8c4812c0245924a6c72524b9252e4d7847513a124d6214807890a70df442946a78dde467230ac6150d4d24b626a843315c9249e30f8877059a4cca48dc4472159219e4338308922f1b3c4be47718ee256a2489c44725a1242690a8d8e91e71bb43748bfa91b7214419b43bf89160efa46ac44b00ca249a467d231014122be3778a42822f1bbc0c6811691571b9ca1748a790a20cd2450c043122d224605b876c90df01cc41c486d82ca080c18746098a5a1822433d2a1060d215e22d939c90a3133c8cd95b2907720ec7e7483f8e2620fc38b40eb8dce442c0c380ea909f0e7421992b280d30ef42e280688c4f189c7b644cd89761334a5748358c3e07e4166944d28de529c0478af50ad2000c113822a902f0e742198816903f0594af6423d887a08f2404d1311d69201e296845b264d1fe63928c3a8fdf4d7c3099266833710e40cd47db8066555c05e47d395ea0a723e8c2992a9e0a6a3e0c53b261e38c441047b58aee4b8a3d9c6890cfa33849c947ab86f627723d4c52f26cd1cd63ab852f0d821cd231fc56b0c7d1e66905940c8ecf027c1be83d115f11d4661880e88df7457c46d46f380ba20e2371c15500ba501a31fc5710cad188e2e286788bc7184492d45c988d248ca2c6c3c701ba30b425793da8ab70374a7c44fb8d8a3a4a0fbc34d005235140148b2b09ca4b8c8a8880f0ab635241ed84fb1a8207dc9fe91031a6913ee3928029228a13ec69a8d1b0dee03741ce8c2d08661f340cf455b80525204595434d869a12160148d42882b0f1c21b85290c450ffe069855a869b0d340148d44879b13bc74c4397ab3209c21a6c39700520f6c1e68d49069a14bc1ff841511090ffe2778f4503a2067c2a88d1b08c61f6c69a434d80520f346a48d41069a07da1e6c3db072e00a41ff84ef1c1a074444283cd110a033c29787251d32346c73d8d3501d2170431e832b1f7e1d447d743ff87b60e5c0148d4103ee1374a79881b0efa11341ff8885014e52721ffc02f09ba53cc40792b1222634d48a8910b19ba205441988130fb21ff422685230e4a072c01180c70de21a0425883ff175e170c16087050cf619e435586010c621cf42828d1b0bba10ac1dd8133025a0fa470843ff92f625e403b8c8f0596433c1c781f90432444414c829f294e17f4096864f08550e5e014839719ba350c6a2802907fe2caa15ac2c305690ffe372910b0f3e1ff45538d1a872f00a46a283db07fe00a46a18b2b072e52046a444158c06346a1cbc02912f625e4595872523c624c40bd8397033e556469a8c8f0ca2193cad093c8872f00a4595817b072e346c36f8d3520d2008a1ffc02916562dfc6a0431788ae18fc3ec8316872f00a4595839711090f6e0148d46862f13940318316872f454c68d434d8a42113420a43338a421374af5431583a60d9a179c4f10d8a39cc95e8d5f25562df4344836e85071bcc19941a38b86068a127ce6d0755081e0fc8f67037753bc14c418b831606ea038c16500e100a6014824f069a081c7488045110a0a0c97084848507275c4ec8dcb019e446c3708dc7223e32e2103c24f069a01144428207033e0a0c227858c8507093c99a80291d220d34022820719f20e5c8858dc70f3e487465c8b7518b60bcc5ed424f869a00a412781d3200a11b418a424f8dc60d340148283049e074c802831588c203a44838f90849f0a0c4428dd7069a3724103819f2692203c8a885e3049d0a0e1a68029039e570c6eb8029039e0d342fb828309e24d0c9698e6123a60f6a141c0290bee081c0cf8dc9062a0a0c67e8d7309b6509a141c4dd050653d21a6c029069a0ffc6e78e910b910ffe1ff86fa8b934b846e243ff80520ffc1a68e9125c2172238cc15f218d0ffe6e7834d0052073c103819f0dc60ffc37184ef1aea11246e985c103462f7c1b98cbf03f21f4a371d2e11b910ffe9cb95cf08c633fc6ba83ff1b650d36014834d1d221b8c44287191b8a271c6b847198dc61bee442820707991b8e01481cf0dc6392c62e46e38052073c3718e4b18c51b8e1a693350052073c103819f0a521b8c2268545101e45448858e4b18291b8e0148e910b9352e462d447f858243021a6c207069a22146e783cd8e3a067a1a6cdd71b9e00a40e78207069a401492a8463033e33fc4558db2869b00a40e79255040e067c2948dc9089a0a0c2a242ad800650520cdc0a70a520f1c117962e80530d341568207033e066c0148885014e0f3459b85c9169211fc2308b5b1d121c845ab86a9983a4eba2e4c88501a3034447f8c2a879b0f340cd8029110a)))) (q (q (ReplayFast.packedGroup 6 0x443440a883316fe2d445b4844127e137260148dc7a21a203c8a892e125c62dba6c8cb7f143905960b28d909b8b07e45fe4349a6360d2240bc38b1c32205a6dbd5552bc6347a221c4431a7136d60f692d6837706ec14f4a93867a4092189d025203a0c4c80346d5a22e2a4a2bcd3312a9e1cda2b3c1ed0ace079c2bc86d506111a662b586991ead16767ab859d147136ce01e80bc963b2c74014441780c20b1420b4a5b94c21e6c52d4db188a61704a654daf8c521cda61dc61f016e30ea6d6d391061d369e47c8d7711ad051e0ab814695f3458c57c4d69816e35a204ec2e901393666392940f0e724644388428385e20a0a6cbc61b294d36561a0833f1749364e15f90aa9b2307fc1874b1da2621e4cb018b1d11c9363e9e088389b1b15ec90593850bf217b414c4d8b80420c626bbc6ab1aeb05541874cbd89d632f2437c65f10dd1b6e2e686da9ae71354acb42ff85fe47526b8d51d26f914962198524926f24d449b4c3381de30ca076c52b01d9016e0c8805a8067049401948d9a5fa23620fac6e903e928ce3938a3285af0cc416b8022884350642104981930209ba0f9c31103e50d168da834485ff22cc17f49a385a6268a6b7c6ed25a9281e1ee8a0692bf13a44af432d88ae0cb239ac4ed0e69208e35586d1104535ae101830f00760a5a6b4c627053d358631493332961027619e809c9a5311042268b5120d22d1a58bcb1520d22c5a411c823005123fe06e88fe9a1f1704269852303921bc42588d0d8776122c8d34a3d888e29da423c4b914790d3e39288468487073c16d824306be0d3a175d28d16d501ce0398df281870884061414785d6051a3f9c7f3248d174636485d09a171b245df4d0389b638ca680c33b2a1933fe35c93cc90a70f0c429819c871b05a41c64a21867a43621c6c531071920de22b80630ffa1f6490b8a21106d33f60bc802899f71714473455b8ab62ca267ccc932afa325267ac50706551e5e3cb877b2939211e498938a8a4b0dfc2928846998333041aa484f909e1f7a676c2c31e113386218937100511dcea1287730e211fee19d955087d70f1c1ce84330ff61f7c1f54cc1aa5e140c39784ed0a6e4b3413d818d1576579a636c4d518d9277e4ef8ec8997f056457f4aaba9662aaa423c39d108d32f60d5958099771bbc0c6833487ff0ffc9a0930891ff23fc11e443f89ca05ec9e1843f0e0248ea65cd3572779013e027913c917f22fc19a404b8096013c8a04cb389b205640ce4cb189c24a1a653c45b07a250f264dc4ef282d30160ca914f0676338a437c86f180901460288192955739a413882670b622aaa63ecae91b4d31be0aa95a898db14949154c6381f6040475d40ff81fe3c9a62fd14f187d0b860bd84df22b9089e14882e0809b013402382270101312e62f8447086a34625c9cb591a8524de49b8d791b3610cc6db47838f0609a24dfcd5f23e51d3e29d874f189524d64df8b928f2b0de41bd8934801b00343ca4c618ba601f262fcd1d086634da62ed31f26bd21ae2cc956e8fdf18943f7428984ae165c91c4279851209e2113d2cd10d6089a62dc313149d315604782892905066626d8198989b331419f8b069897146c04c865a8bff1d4c2ff92668e1b1c3442c4c499a0e143c5b04c45950a01946914c438a0e45d261dd1d50a2a302261bc59722d930d61da89469867115c4a34c2d9eae0bda600c4811801307639393551c2530562fc93ea81db139c07641b1801606c24d5d3ed13561f420d8c019116602f20d4c1b10352133a35bc1e7121107d635b81f4981b16ac2d98716942b15ac50a46db8db61c42605c5ab0b2e176a537d4b70bf217f45374bfd84d216dc8e34409a2c210225eec85709723a62072c0e517ba45ca5efc4c10a261d4a42cc07d010213c442c4bdd80a20392341c68317b52576227895c97b716ac131931297ab337c1088bb0979b2ec41608d4a978b34ac6a0837f1a3917ee2fd940097272e4c6b584491b192f0e5068b2500ca2b525ddc0cf01ba29ea5cecb412b3e2ce25cdc613236117ce2f985fd231e0a025c5c5291a612e1e0178d58967f018c27187d9242e2cfa18dc31b10a12df66ff930896b7322c1bf8c8896b3347c1bf8d2c96af1de45ca489d913a3ad217ac09f05e92d5659e850b16a127864f0914c93c712044f148d5858a23525a9cb1119c61fdc5314b4b9692289c0338a769693018c0308ba890df18ec3218d388007000c0fd886e967f4ec45bc4b378c76190c659417582ea00a258ec09f27552c660e982432b9d2c168b48fa295bf029c5d549fb8df227ea0bac17102e909ae0fc82cd04d51dc60fc8ade845713ac3b8927a842f07e430f82cd053e513404781f904560c9410b923f060d2c0e46b8a6495f330bc14f422b83f2433c115950a95eb149c294819e95e31184333460992ee18221d8c3b10f392bb6898837d11c92b9687892bb1ed52b7e67b95288a1711142854ad9a7de385a4dcd2ad137123869ee88e090e7139c29594c7017a27e443948f588723152019c03311e92b4e9878c48954f0dbc74349bd8dde26f254cc6f7293108be21c822e949301148814a4386a64692519c6e91819239629388e4934b13ac4d2403f807e2c72518c6490c8a193403c857a9453503c322864927be01e48d84123824649da510c4e12765281e2448bba91533a84ae5483788ae) (ReplayFast.packedGroup 6 0x15c7008a5f127b073c1898c84849f011c8cf824e91372dfc5b64823904620ee9708dea9047011c97085b90a62476c66a47b9867a434a0c1d2e119a5051e0c181468f5b493c60d478b84520cf410886f520f51e1e0fc8d608ecf2bdc9828afa809b01340dc471989e21bbc13d818d0f0e06e4026833522b61ba6007893c8d5f1b5caf787368c4f38dc3628ca10dd23d5c37691a91b6a0c2ca0382fd0f5a0074afa42278d8a4af4739830f06da098411342f985f2150a1e7c157079d16762e08d0c8acf4b846c444f58d5e00a21dfc3bf06c24d921dfc18d0dde22bc19b83bf230e09ea1dfc18d009a501a023c0290d5e011a1cbc813242e20443c9880f22a205640bd934f2b22580a17ac02d06d90bce694942683ff07fc03a839702c900c601881550cd60bd40e54141a49e0282023c04700520504179804510764cd4a258a4e85e70504014859d0eb24de43b34141808e00a40a082f3266a1f34022944b14ce28eca4786ab16050bce02381410052011488692e1101e226c8a881cb01ba2ac417f8aa5149a523c35588d7152d050627a804700520504a1c910d101e45448858a7307aa193448381ca828313d417980470f1600a416d8071039e4434970880f1022204c8a891310fb207240e584af0962031c6f58d89028211ac6d583930e31050688688130fb21ff4269813f0282027c02e80770cd62fd42e383bf0e0913d6023802909ea01142b3933516fe512c5054567808a4b8450f8a4d1046523a27ac047005216e427a853d03b21ee41b344f580520b6c3dc836482bf12e40af91b485e7011c01484d305e6159c313823f046e1934a1c8a4f14a613d452a462785e6011c313883b808a4b84530456785e600a42b382f302e2011c014853d0c4e01140ec92e11075189e179859da5c23352179c0470c4e50e417989590f56225c41042f385e61b1471b8e731942571c94b815f0dd20bf42ce4959a8721e2e9708ace8c4f011c014853d024204e431387ab0f721e2a426cb3b03322d123dcd44b135d189e023853d027216e6970820196fe2dba09cc04503b2511a023c1390052011c100910d101e454488585b9266a293ca5c8bf68b73148c01484d30272011c100910d102244c44079151221616e440a883314be1d9c3138ccc8ecf44343adc80f22a2442c6424627839e1d6437b83530eb618c46688ca312b249aa2dcc7591c4a237c73082370d5646e452784911cda073c4264201808e080409c4567a21a203c8a8824f266a0b565bf8a6a849f2dfc58642018eb200a49bc8b7f28962bf2023c1390052011c100910d101e454488580a1266a16e45634201805244344079151221602841a9853d0ecd011e09c8029049e011c886880f22a2442c2b39335040229c451d82c714ce11343dc8a648403073c725836d05aa2a6c10045678052443440791512216011c2dc8a730272093c02385b90ace0d4c1cf8a4305e2226418c8a0304320b240fc83631b1a1584a5395610c4e57940d58e2c94070d4c5658a351367170c501405380a6344223fc5c31441011e09c8029221a203c8a8910b008e364499a92e31415011e014910d101e4544885824f0272011c99a8b7f03962c7c06e8ae7162e11343dc8b12808f00a4886880f22a2442c5bf8b2102721bdc014910d101e454488589af049e0c6416788c9024244344079151039205dc1418337008e07e44fd8d69168a369c59d404796d62b842e182c1215e4c8c02382891b590d162e1847e849f04e4014824f1c4a13c47148e61046e1aac886880f101a45440aa910b14e6073ca5c81b30f5a0d12127c0290a7a093c886880f22a2442c4d7876786ce1d9c0ec49af86a62dfc590476786ce41541b2424fa81e4af436293350b564d546cc85d92a7a1dc403981d88273093c01481390ece4434970880f1022204c6678a61256244c43ec8cd3039e329444e8caf19aa14f411e8cb720d228923b3d2e116fe2c3a09cc24f0052321c09c876725c22b345648a9708a64b84567910d10261f644089131101e454426985230396037468787b9156219ac97a8aa507a2027c1be8fb68ecf321c1278a41027300a4886880f22a2442c97081392972307a09cc1cf0052443440987d9102244c4407915125c231d409c8de91b06072c06e81c91b8212bc638906918fa46ec38cc37f2482407a09ccc75039e443440987d9101e454497084d30ece0b3c0e581c9018e04e42e084531a1e0f044d7866a8273073c45b82cf13662f24018806d0e3204e25e4cbc90bba170c800476798ea073c88688130fb22044898880f2562454497084d30a463104229889d0632313c11e8d0f18b219ac97a845f0ecd31d60e792e11c9631d2643c029221a4b844079151190e4b8c50f4c87849e2dfc0148dc725c22db45b4946d25c234a4886880f22a2072c06e8b5120d22d1c59e87b9a21a204c3ec880f22a2343c47c449f8546425a127c24f0052127c88692e1101e4544530910b039e0974643449f849e00a488692e1101e47a4587424f893e00a43dc92bd194238dc9aa86ed049e4b84a258a74849f073c12747b9893e4b8456784f10052073c886880f102645443ec910b1a2a4cac88e805d1bd22fd46c485c508a657ea24fcdc90052372c970910d101e45445bf86c5093e39cc95e910b16461ee425c88052392072a6e5ce730c024af42de802925c2)) (q (ReplayFast.packedGroup 6 0xc4c180822c862b1f1418a82c50062409419d8b6083e708440f943158062341a17ec33b20490b1617a8315058a2c64162831506ce0d7c89f85072992270473091b90bb10b1618a82c5299200c4663838d004a0efc71f91e1223a00d43778858858b0c540188d07158253246ed82c5198e0bf46f1863b06c71ec488542fdabb6341c27892d323a61ae417e94290422033c3d08ffd16e250d218ac315005a0e0c1b1835329922fd45f68e4314690c561c188d3299213bc1ef831506a637ac5658de50b7650a4516874b1b850f7e1c188d31906055464d805d29920c541a984ef12761c84945885b10c246bca149131158e068c21891550aa200a428e852d08f6135c3ee92f507be2a8a49dcde9159e170c37f8d8891a7225c1c1836706a600c4463cac1118752246f1483ba5de00a21c1c2f510760e0c68884ef0a6e545c45bc5032b910e0e41d94c92a2e14b45498382907720ec44bc0311bbd20ee01887bb1a0d20de98887068f771b943dd422da00e3fe4116902483fb15840fe8d968f7b1ef45ba4823aa4633223f0cdaf17a11f160188be68ed300c466340438d86244496d8737008618a461747658c3e139c468875b81da2792348c61f0bee28a439b462f858e1c9429d84810a6613ac4f193670be62782310cacf14e62b2c50e8dfb0b8e2a52101c203000a139c29587e1049d17de00b800903ce07ac1f980bd0c420a622ddcde50e3a36a22dcc42908560e8c8cc456780862be22a2cac5155a18d4550453d8e3a376228bcbf311562e8a1b4c02d06d1125e563885514e50fe627291208413119c310852d0411082e1fc820a882f2b7438e8ad6875323c4071438d857e0b0455e4333819e105a16dc04717c90a0e295817d1d3258044f24277a8ce2db2127d5bd03bd09264ab88b6847f02344a842019bce344c25b8acc83e317b414d41b789be05ec84291d0806300c40db8cad03e2061c13b41f1836e32140db85231c7207c49828cd483e306dc71c8057107506de0f88201006208fc26e9247036e203c8a8910b19e63c6c539423f83e2080411f8057006236a4688910b287245446f68aca83e3080402392fb039e07c402b803125c237ac6d58333159d0806100824f09ba4914407915122164b8c59042018a7a08040ec82488403148c1279305047e0b6c9748200849f015c4e4423f847e093c141875b248d0a0e02b8cd0849f00c41278283036e08fc923880f22a2442c1c1ccf301421c7453941b7808e05a427581cf036e05dc9119246850708fc02b80310a4636a46f28d11089a44a2127c23f00620ea211fc23f0a464c141278e3919a9093e1278523047e4c14018804725f607c40e78dab1bd21c74567424f847e00c41419247101e454412792e316ce1c7450e4283847e137418880570a46491c407881322a21f641418319059e16e41a9838d118e230c5b3844d0396072437880d501b212c40c08b3b0b820eec6d883830ec21f141a18229058211562ee90ae871b08fc9079246850708fc923880f22a200c4127d2e3168908fe02b804725c237ac11f81f119a108fe02b8de5006236a4226852324222daa0f8c16909d656a40c684810a7608941a9839f0506466c0f8830f0da60e3202bc04700a6467c3ac940d0c621bac01880570f564d44127823f1296270a127c24f00a5015e0238053233e1d543ac9379281a1bac27480310902148c1d48e611c0216f48dc8057127a115466686310a4611342a2880f102a4544419910b0cf20b0c5394455954633cc25b8da487532dfc29195d716ce2d144d081c88703461c8ad86e9037109de0cc8ca280a700c49708dab00a634540c381991b11014e970804716fe2dbc18f8cd48063014c01889c71945057641b881280a7011c29e803101de014c0ae84f3138e3612124d2e124aa08020aec53102ba476c12440538062011c13b8c3d0a621d94355816909d612641be8d5f01de0e0402983a9248e203c4099151221602843b4862f19d50ea66f28d851a0634421c0c52325c2159c6f48deb0702234a13bc03104ee13cc4e442778062011c291824f0d9640ac24b815506fa159c97088d308aa09dc5b7438d8a76357c1a986f71c5e0e7cad48b770b761a441d4438188b21704961881285d7137c0bd922084ef2cfc409423f8d8e38920aec5170d4e1b2c8159387147207d40b182fc8063011c0ae86fd047e13749709245101e45448858277287200c213bcacf112e29cc52f8053873e13ac2408e2f0b760e041c690e080631374922880f22a2442c02384eb25c212040188c8514063352018c1cf09ba491440987d90ffa203c8a886fd008e14c43b2803125f609dc3558053014201743828ceb08a6477a11fcb7f047e057437e82eb248e2dbc40791510396031c06e8ef1169d08fe0ae84dd248a203c8a892e302ba287426e924516ce204c3ec80470a62148c59d85c108a60c6405b88ff0de22d3c1dd83d108be50f20aec9af008e208c4ac815d159617dc6888d85032724ec885415d8dd6467c3d58759047e4d449bc815d134a3894730934327da1a145ab415d847e192437585170a7614c40ae80110036064c1d48c0082bb08fc27486c729a205724acc82312b226bc02384eb09022b2c6f28a031b0a272c6884a038a7606341cf86f7265621424d7c823139225660238481233e1d543ac93790dd613a41278e612372) (q (ReplayFast.packedGroup 6 0x1a9c0fc84e7090214dc101818b13ba498455583632a9206449e0436389020c3ca59926100f60644aa44333aa0a0a04577431580b20b241b681d303f25254a53956127220c52194c1f905920c3c082950519ee57546b594dd1ecd0c569e094b2806b0c3c1848cf706520c9c19280352485082e9b884e703f20b2446889e50d12228a0a4c16b00b20b249b884e7090207e429b818b13ba082c0a48e6885fb14ac27381f90592414c70b8aaf000e082c9ba8d711c5905260fc82c9114655240a494b2829f12040fc830720a6053caa488a285ef0b246c7424f800e003c164807b107107c602c81f90d320b241b681d3238e1acc9c88d8e807f0164164836d03a6273429586db09da14dc3ac86eb1d2650346078717184e00fc70b870b105900fe9b8803f03e2093a142c2f728161a94389424f89ce195c74c9163031714ac273818b000a093a13ad1c70baa5594a34423f8b9a451a0c5c52b0a6e279411f81de80df01bc0c5425980b20b240fac1d306d907ce53a8ac913962a5a0f7c2c3198506762db85b5035209ba082c30f029a0c22061c45926b101660f98059018628d40ce81d315c207bc168847117ea52045f88c77020a2f3c5e38ad1005107be5f69153178d067602c87c48247281413a8a36818701640f98123174a28d40188be703a62b840bf81c90f421dec0618bf50dce22ac31880cf16fa2f5c5ee8bc7299a2f3a061c8ef11da0b448a280e9120e030c7d48d9517e1041663b85f7020a1d6a061c6eb09da3a4c0618716824701645d28a3517da07cc0918bf50dce06745f381d327062b820cec523096d048e02c8a3503e6048c0188be703a63a4c57086ab172a4704142412380b22e9451a8bed03e62fc409181d315c21e345e3412380b22e9451a8bed17ce116426e9426820b13b4af889cd03ea2fea061d1b70f664a3c2b889ab294d01660f98259018607bc02c810523ae1aac09191c10051048e27689bd0dde1c5c8eb81d30a6e14ac35381f512fa02ac12282d106c248e4a35410583de0164091817b00c20bf47c592990eee1e1415f80cf094604140ce412383de016403080c303e60964238831500c2074c1a0821a80b307bc06181f304b2074c02c84ed119223144e98b6f0666188202cc1ef018607cc12c81d316d6033ca1487a510c64a2c5b7847106a64de41ea80591f660d9428384bd0246153a18ac4971bc90bf603083831bd508863708c2483df07cc12c81d303de2874061822123ae1aac5678ae90fe2297c0bc8285842200a2110c1d3143a05ec567933f159507be06181f304b2074c1a981ef21a6088444c8e0e844328741a08aca84231b2c8ce87110dda240a061c1f304b2074c29b80c305a20d8410884ed0441084614280c306c2074c10882fd06c614040308f14850b030c1b081d30a6e40f410884ed0dd63a4c86683150e2d0846061836103a6084414280a1073e018424b439f873e434a142c1d301860d846808211a93e2c82061c1d301860844119c35f06c908460e9823308aa0e7c85582c1158e45140748fa914e60844155907b050a436a119ca1d16420afc855833d16d50886110823300c20d840e984c2892f05ec067934f0f3e1e8490b877b19663384a0e423394e60cec74b95212a19088659082111151030e27685bb0a9a31dcaf880810442030c07685a300521c340308497043608cc77e470d8a1e299ca9a8a648a9b16ec2a68a73158e0cec16090aa8b7728742a6c2bf092f14dc8558e8b2a421e040408f0886c70d8c17e4455857e01840e98f092a7254fca11439f86820cec538436395962b3c272849686270d0485542fd96ce0c4c590425984b207cc0ec84f100620bf411b8ac11bc61c843e78ddb06670b4419942fd806209640f981d909e20bf41b088a90422341a17ec4f106c614ec7128e6123a60bf43bc838d03ce1eac9478cc686c72b046f18d0706c618ec6ed8333abe2153212cc03108aa0b4412c8ac10666378a12cc5bb03e611541b081ef05a207641cf8e3907aa09641fe85b70026438410285dd1e6111560188455118e377a22ac0310b7611c46ef838d06a6376c2e184548baf45448e781ca8b7716ec1af80311bbe1ee468345bb8b7607cc01882bf0bae341c1b0903d293d175e0188ddf0062341c19e90aa8b7700c453687bb157d153615f80cf160a15322a8c5d721d1153615f80cf215641bc7d187810476200c78490c10092318202cd3790e5a145428983d50dee14ec54c8f4b07fa16dc42880590cae153421443158eaa342c8cf812085fb42ac3bc8e8b0f023c2401b870c83e707cc17a42c582f60bf43cf41f3862a53240f982c50aa216ec08686219c862d9a2ddcb6f021b05ec03082bf019e4d3c3cf87a1242e1dec659883b02191546a6481f3058a2b3c50e8617158d0fe60bd868d22321b845624315a9920c521efcac3142e520455f4315858a07cc0188ac1062a0cce7218dda862b37a46f1833316dd0bf690b8cb283e7495417a82c507f207cc53980612a6507ce1fc82fd062a0b140f983df0c410fe61628b2105fa0c54a6482c507be0c4c5b343df8a6e44fc27688b686270c4c5b543bf80c2344c1c1c0cf06820fe2190cb690e3a2d1a189cb6f067a0844a2e88550642217217ec315058a4634014831305fa056453980611f9e3bbc9c892a886272c84812833d161a2dac2768e9323a6) (ReplayFast.packedGroup 6 0x1c1638725030e076429793c910ee15fc9b386ab0c4a536c5048a1910d2284435e95590fde30c450940c5821a001c74880c5031629b468294891a11062e062810d000e3a440d48abf03e6062a0d4c1a90dca031408680071d22061c0e4879f243a0d7c97594a316ea086c6128be8835303140038e91040d06761598a8e831708346ec40c5821a00b40038e9100421c94163836102820314536894f19de033c38e80a70142187c39b8c7f106a2a3435e8b9f14620afc34984312af50506003802106c20b1c392853b03390316086802d000e3a44885879d22621e7c3fe802106c20b1c01481410c3e1cdc35580c5004b00946ce40c58dca135c38285bd018905060c3810d000e3a4488587a50f3a44c43cf87fd243a0504163818b0a7a36720c5c02d0052001c748802106c20b1c0d481f11b36029c23c818b18222b920f8c4d722161e7c3fe8b850e3a2f2c06782c303f23e8ca388c7b22f106a6661871d19510506016800700420d840868e91058e14ec55f888f11162a74372878b0a5228bc52c92fd03f200a423d84d70966219c0ff839b05d22f640dd83230c4a184c10792670352433a086c0071d2207c40f98141021907ce1af92ea83e300b4003853b00421c941638361008e0676240853325fa13ac1f88a9f0e7615fc31789e30c260fcc933857b0fde46e40ce41418b1202849fc852323ca0802086c52303e2050456240c39eae15ac2ec405984522a6c23f402d821a001c02c802d06ce0db406182c905ea472ca6484f5019e0d7c9b28f91123e200ca52816f1dde089c0308b06821b001c02c802d06ce0db406191cb299203ac0868abd06be4d9430b8a16821b0164003802d06ce030c02340eb808e2b0a061d1bf06bd00b60038059299200b406180eb03e6390c6ec8e91021a2d920f9cde11d2204345b640eb805a532456282f52a7a1b5495a40c3805a07cc02c94c901d6011c2919225137613aca0b805d25c2030c6f340eb805a01649708acc805b001c02c822d005a03aca4494c91bba3a445b4810d821a0bd2075d4c905ea54f4075402d845a001c02c94c9046e00b455e8e9129022862016c00703e608b402c82370fce1fc43ea86e12992092431d87490476216c430888b07be46bc52c872103964cfc1c792fd018e129425580290a4e1f740a48369005a28bc0fc8a8f10ce170444e8325156e2a741348ffb0d562fe44bb8e1284774e6c21881a305e905261e2888b111a2224370863b0e92217c419885b2262001c1c685c3034619cc55b843107c218042f286ab0b0a1ab454e860b0a6a2fe420088250e520df42ae92f50b4e05540a44237800e2b0c5c18e91231a134450f82f5005205641a0938c845b13cc003805925c2011c5bf8a1f25fa298210dd2311bb908360c381c922a21e944078863041a51746f0420ba8ca1862103d2312216265456141f380b2551a0a0c4dd028107c610381f103e6519c56141f3901607ca103cacd28ce29c20f8ca6d0fe629d202cc007266a0db417a82c90dea016429781f080b3001c1b682c905ea0b1ca64805883e34d9c148822c80b34cd40f88059040e5444818820992ba062a103d40f25a61ad43608203019e3e42101d30712ae1d4202cd33503e2080c27882071522286402c80a0840f13a427895112a620204818902d186a3bba101c6eb25a61e8c36181f5808e29620f8c6f5153640dc812823b200d074e5aa8b68831730cc6bc844b1b3506265e5837f1781018e0318938829f11244a34149861e0c2c10293288187033c43280c2828f35d45bc40eb8b864ad2044c2b31aee23e202cc2290676019c10d403fab62277c07b80fd1e5d00961598d7a800f0164164803f000e009404481f523ae23f4a5186a70d560d4c01482a707050226012800700b200fc0fc82c900622b0412386ef046e30a46f18d7d1bb6115c06782c30c7655ec15c809f04e626b2012c007007e016401294a306be07e48cf824f20a64e4417b4025800e1bf402c803f03f20b24114819509e20a2c014804708f6149c0fa8d071afa2b044f689f109aa174411f818722161e743cf87930f9244c490e8147014a219c17480251bc61c8437380eb0fba0d4418e83a101120d22012c9f313de1bac712920b06561e648f9864f1b75001e01f802500b20b2400381490312528c1a9814f03161204273852b26e2082c230912f037e433a0c5c1fd03f200d41048e7f292a0cca0a7c059029200fca518189000e07e4164818b062a00d20a4c189000e016401f814903e24dc4105816b05f9052601f800703e206240038059007e009416484e70a5605241018aaf029d062612c8007800e01640188ac11bbe528c1a988c2800f0164164824700b200fc0fc802505920db401889ef158227cc6ef8d070dca061c885879d0f3e44c490e81d3090213ac0b49529060e414c36986bf05d2003c00381890646083c6be924909c213e49f395491b7615ec5fd86471ece081ca938b7283a71b940fc82c90052149c26b886705d20c8c1079249219e06ac359403f80b20b243b4836306da074c5868a5f007e0e7c47e8ccd22a6328a1cfcb0d25c632143d28863297500fe3b4805905920d8c1b681d3161a4b8c01f857700510e0e50e862116dd0d8e1b18383161a334471c948119a90e0e1b18769161a3214668833f208600a4273852b1c0d0d8e12c87688317))))) (q (q (q (ReplayFast.packedGroup 6 0xa4406141f3a1da0abc84e41f1805a051c1b082c901d6001c01281d909e207c43618047288622a20f8c2d1049200b41b0804b000e009435781d3a60e291a0cecb3721d9051e11980eb8096001c012802d266a008439282c70dd607641b08ca11c021b5c72c88df0d2228cc8dc801701d61ccc23c940f04061c948dc8881120a44e414c8bdb15163c7485e80f71f7903ae392873b0afe444200bc017001202f41f9404b8096001c01280eb18e646fc44291d70d563a441538a0882470d94a3582c9247103ae0258007004a03ac0f9835f04920d94164804309da050409188a882833a4409095d08247434c1428c5b219103ae276852f0dd615fc3d188752379012e0038025005a012c8df81d91c6e07d2025c02d03b2001c01280eb06be4bac124804b0d864bf443a86ae81d7001c012802d1c5205040fa404b81d6011c536946715790096003804b266a009409181d3028e07fc168819d03e2379a0ffc007004a0d9402593350246074c0a38e91040e067430f820103fd06760bd80cf1f1647e43bb879d0f4a218c3cd872120ca36fc0ce8d81299a368a103c007266a4b8c3ce913103e2379c30f8737021a334a0f8d1531b0d051e7488b6d019e50a4390911b0f4a1f3c258886316ca41943a382d10c3e051c5a641d38246001c02580251d224cd450d8acd02f64b8c3d288630e420fe4832874705a2187c55681478c622ad2091c007005a012c99a80251d22051c16882c906c2048c0e982d9040d074ea448b6913662b8a091ce910246074c1a090d283a7287c50c945f0b8615420cec62908b64dc458e4147800e012c99a80251d220d940ce820103e2074ca408007004a0d9402593351d22067410081f103a64b8c3cf92170f3a44c40bd820d199e360c0fc810d028d08368a9871d194a1e1c6b341d3a9122da419082c303a62cf422d84572179080629b861f10ee17dc49381fd0e6e144c39381fb03f21b6427385472b3a23440df89b52a3e23842e5898083e307c401280071d22012c99a819d06ca4b8c3ce87a52262218c52d81f9021a358401a830f13ca39a4312935283e3001c02580251d224cd450f86e116fa284c50781f10b7a170450c861f08c21a5a0f8c007004a3a440259335143e1b845be8a13267e12945748843033a1c143558a0906521cdc0fc84e7050618a465a419d800e012c0128e91266a06740f882010c3e1d9439b80290d564702100c1f1000e012c99a80251d2206741008207a5c61e74898820729022fba103c221172e1c7408687e084030d046c941f1800e012c99a80251d2206740918341215607c430f81ff8eca1cdc01486ab054d07c6a4082c1159106760ce81f10c3e1d9439b80810b3e1aaca9881ff29122b8a0ffc2bf1d2a42ac78490bb04a22adc9da41f183e22b741108ae283e30afc85585dd2182170c380948716d1067650f8a05267e129450785c7156e1aaca478a190bba0d120c1c1f9059227dc8888f67294e027c2b089b900520ca4b01912d0219053e95694d2829307e41648f67052e51c430987ed05010316275916729d24fb44aa4025805a0764003804b266a03140a48de1157e27a47c580cf198a1c843f8911b25fa1f3c25880291bb24194a478db905fe1aac0124149800e012c99a804725fa060a062c02d03b2012c0f880c529121b84003802d03b2222c52c92fd15d22df401487f11552149c0a4948f05fe1aac0ce8a9c82931c849458861267e12ac3ff885b0f921b8488d84a515d220bc3f8888f000e2af40a4863b145e0b240fc886705d20d4413982a3053218043148677029e2a72062c00700964cd401681d903e206344fb89f515863324067942925fa1e74ad791310a4e135c0ff82d10c3e4baca4785190d561ebc248821717d20afc7d181c101d23d5417f80c483ff001c0259335158650a43d08b71019e33240168ddd0e3a0b0c6d0862903fe0d84a588fa31ac21cdc2fd8301043d07fe003862900964cd45618ddd071e033c4fa89f71f6603a40ff82c917d252c439b85c30e521b3c874858312320cda0ffc3d10c5214d416180cf03fe55ec04f8409053d07fe31490b10a6a10c433686631812100485782bb216623042ca820f219e45aa0f8c04b000e148c99a9305000e011c97e9247101e4544a148a60835353a4a63829e821b1aac3688cfc818b0ab4a93404b821a0314025835f25d602841b282c903e206a40ff86171a2507fea4083bf174d06a60d48a7083e3282c58f925f184a2c8a025c10d018a00b4003853b00421c94163836103b214bc9e488770afe4d9c35580a10c4a184c0f881ff238200a427383f113c60fcc3f79267040600fc025864083ff001c31282c710f2299c15387ef0c6a00a453483f1186107c6505871d162906a653a929d27050436062810d03520d7c975836521a60b240f8833b17d62fcc31d851683e309dc5b241a9800e1c9416381f10a5e4f2443b857f26ce1aac0d481ff238200a4931882883ff2d9438e8b428353189450d88930a8a1fbc61886bd14b90436062810d06be4bac1b282c9035229f491887bd15c506a61af8a7d035107c60ec802c8353287ca338a18821b0314016800700421c941638361021a076429793c910ee15fc9b386ab0c4a184ca6d81a924c61af401481210af6135c3f791b9106e371420b41a996121c74580418b8fde46e45fe410d805a) (ReplayFast.packedGroup 6 0x2f4a01ac03f009a00d201fc007004a01140184035800e00940228cc6804b001c167803f00960d94a5c802500861b140ea81f90ee200d40394043800e52e40268043160e00fc02580072972306401482cf009a010c153806d0d560762036c15903a64b8a012c007059e00fc02594b9009a010c0129335237e00a403685e71ce64af41c786250c26160c4028773020a4b8c82180eb0f3a44c447281890496019c11c8d7f1af218ec836410596ba2d8c56d8b9d058218ec85c406d807e012c01291bf0052001ca5c8043009a0b3c583815902e20a9c82180eb19862e3c35582c104721c447e99355247100960f7806d009600fca078e73004a4af2036c007007e012ca5c804d008630640148b0720862e3c19d8c7e809700fc026804303164cd4091804b1bb22d7c30b8de08097068c0828007007e0b3c0c5804d008605d40fc8e4502465204390814715d222ec45e8b4110b61fc429487c90096387c18386ab0da205549c484910051012e0fc806d009504160ba81f90316001c036803f1c8a048c1c782cf266a013402189f513ee2d8c6ee8da125c6060c31a879d0ad208646de9131294e1e0c1d1810d0292041486341a3824600fc0c59335009a010c0f881a329022d720d1c043007e01340c58123266a07c40fa81a303e507d6a408ada8347170c0ba803f0a66001c026804302465204574882f0c760b040d1867308621804319851514ae2d04aaf8b3883e700fc0c59335000e048c026804303e21b8401481f327062b6a0f9c5c30a4e11ec1098721028e2ba431d82c10346216c41784310fba19cc1e2860107c22d0405b8c0883e301340218007059e2d8c6ee8be905820c4a0ecc0b70c521db48b0829e83170134021812303b234145af818b1bc240bc917418b808600fc0268b5f1a0a05d4471818b0052143c16d41d983b207be00382cf046507660918175007e013402188e30052062c0f781d8831705d401f88e30242001c7258725059e07e40f888390266046409287951ece062c13a41f1801e4e4482941ef805207bc58d8213173d07be02c8adb067e0cba0eccb5d04262f8a0bac04d00863314091803f02ea4cd40268043104505d60268043198a048c026804302ea07645838cc918fe139419f8cc30e421d8c64e41d9807e14cc02680430e4a1ce463f9583160d05d6091804d008631fc5838c4d02e9074e64e8ca9015320243ce4043807e02a40e9804325c2011c97e91bf266a226a021c03f0152010a0e9c0a9007e148c02191e503a507563688db50a6639cc48884e90c4a0ddc2d641d3808e238c97e81d311c61b446da84891ce627543128ab883a7344ca2c8b6c8087011c00394b900862dfc58540a9a51a001c01f81d3266a048c92388110f26203c8a8804703aa148c1888b7f0392072c46588cd16d212bc2588181030a035406e8b5120d20e1c5a381551c1602a43ae87bf03b20d0c6d88b3c83b3491c40a883310261f64408879309ba170c69482c101ba19ec5a89069070e2d1c59e815507760fa470541d58a46491c4079151260a4b8c58741d3800e00fc09181d5251a1bf40e941d583aa00fc3929263008d07560919247101e454416a41d396fe2db45b48b2309ba0bca0d7c53112a9063e1608622828344c43c996032c462392028d3cf25c500fe018818f000e01440ea81cf007e367c5b0814125c61e748988cc7233e00a4b138d7c832311242e28ea6831f001c02881d5039e00fc0c880310282001c05b82cf233e0d940148353031e07e46248be6831f063c00a950520a506763f392848323001c02881d5007e015c66341418282378a0c7c615053d051e3cd8b5c8283376c30b8b6081d70b14971403f807e03ac0918de51bd6185c5b54123a972001a075c04d007e001ca5c803127ae2d8201fc03f009a225a01fc03f000e0b3c974403f807e013401880eb0d3e341a075c031009a001c061c051039e2d82028ce4b000d013630e800680970ba41778351218e556a01fc007059e2712016c5cd04dd0096312916c8043149c0679429076255ea00bccf10b3d001e0038025005a013427680170dde31cc8eb89bd0e2e1ad401082d106c2048a010c025009a13b40038017137a14bc9c980210bee57c4230807913690086003802506ca013400b91d70d6a1aac8df8e9118e613b43778717005226f499a852f0a6e012c124802101d6053c11f85b101020cd40c8818f075200fc2bc9569048a2e4438e8b8c804307b419386651ade053a00bc02d009a001c012801705a20b241b0802104920144108814080a30094026802d002e0b44003836100420924164852f09da3a440258043050a00a451980c30d561b04075814f0dda1c5c8b685af028e014439d828703e622a2028c515182610bc48f8050828f06748e08b0e81d7470445240c385a200b400383610042092401284ed00961c4439b871326aa184c0e99214802f13b4003852f06ca0d7c163940f27924d9c2bf85e9002e16ac5cd404d800e009401680c301d60b241b081d9035e1bbc278818d04f622bc19b86b52a4a0132075c02501861bbc00391bf01d600b40ec84f11c6e063413d814718521c64af88381120239ba0a3c025000e13c44de92cd261e063471b91bf009609240a394b108f2082485e804703dd051e289850d27ce4ab2061c007004a051c16882c903e21b1473992bd0c4a)) (q (ReplayFast.packedGroup 6 0x15e03c837706f657fa029c0570016006402980bc80af01e429c8e3100160de400c80130f56038c05d80bd000e44f4358887f1316260c25b894280a701e4124845d110100c614e8022804b05742d4402386e600940188053121a008c18c8377056e2ae2011c37300a6300c4868031004a008c18c82b71ce64af4362839900ae020c1b68e2b114238d202bd2bd06ee13c431384072859014e011802500ae011c274848100620ddc02986c30a6601643d18e73056e20746da84c50be2485202cc023004a015c1b98a2480af011c4a6805680630094011803100b2011c488805680b3009402c83190d8a3662018c373004600c40238c0306e6008c018804718d601b40418071004a13c437787a3063101b601183730062011c635837300da01c69188c1680db0dcc01280230632097409c8af30c2e3192018c02512220c62012c031004a01661b98c028063008c021802517ee494c6038025804601b41b9802518ce011c2918c5725fa2bdc26f87ac804b0dcc03680250062305c34f8af28063494c0129247101e4764011804700da2b9c62b88e31bfa307a012c37300da008c0128031182d00961b980230062161c0368373004600c402c8071004a0c6426b86e500e630e4049929518c9024e61c8023004a08a416b80450f9a54dc52280c110e2311a039c37300da008c18c87250062061c02c8071004a149c37286ab02ca1cdc39c853522e21c9435587390a6a311c39b860109ae11ec486890f18720dfc86b83eb0e0631448799355237255943069316806300c497e804680b301640128071a5fa0c6202cc33109ae0c640388c6500b22e1479a8c6a80e30cc418c80710f1631aa038c33106322a3426b922f10ba1ff490e87070d56027451c406d86e6008c021807115e6319ca40806c80e3008c0218c6700e2073c52280730126362c63540938046010ca448a4480e70d4ca448c6a80e301cc0118043121a243c63392fb004a11ec293809306a631ac390928b15d250c406e80cf10b61f543f8831918a229143ee804500e20f1461c8c65113a311c29a845f070a10a4070815f015d024e1b3802280e7008c02180c718ce008ca18806d98d60d4c6c5404d9ada00d60de81ca804b00a401140178dee063484787250dee4d7c11284eb002a2a7c299873b07e2450a00ac06d09d615ac01292fd0a6601cc00a8035009a549417d87c70dd2430c0ee801705c9013600a807300da00d40c686f901260b74172861f090213ac3bf804d0671024e01a86f9031a13ac24083351d46466a01ac01500e601b437c856b004a063427592fd01260d8404c9417006a507a049c04325fa001c2998015018a01cc2758481031a1dfc37c8337233603a4049409986c25494a0f401580da1be42b5818d25fa08644fd8335002a0d84a92927a802b063497e856b0df2086419a80152a4a08aa00ac06d0df2063410c83350ad64bf48a0801504be54941e540158abe13ac240818d0efe01cc04c806d059a026c37c91410b6a14dc9f38219066a27ec2b7856d0ad615a497e853304da030c17d801506b60a0439285fe818711cc65e9154813713ac314847327a50266036807304520b5c171407380da1be40c684eb25fa120403982cb043201dc0d688d9066a047c136933d27ce16ac75b8eb880e7063403684eb09021be42b592fd0a6603140398007039e010ca0b927b0236279c8cd809386623824515407389d601b4049809b004a14cc3e384990df20634039941b013101ce39d8c1300e6310a04dc12b024e06ca04cc62905bd024e97e818d090213ac0b0856b2a4a1be44538ea32a3101ce09a813720f901b60c684eb090201b446c807301264f9c2be4093831a120427580730efe14dc20783310afa099c2e585ab00ee28fc23b8ea91d0a0aa473340738df2086418d833080db01b429980730a1a1cea039c06d0ad2529c24084eb031a1be48cd856b25fa14cc06289fb066a01cca92818d090213ac37c84cf074e001c2b7856d004a14cc24c87c707ea55a40a8851b0e4a0d6a039c4eb031a12048cd86f9066a01b42b5856925fa0a6c99d828080db13ac240818d0efe009497e85330c3e18a403680c50126086403993e70f8e09bc759807708e62a22039ce8d1cfa0a84735406d8c520094299806d051a01ccac4895480e701b4314861f0df215bc2b68025031a13ac29984810e6201cc04884cf0f8e0e9c0b090c721fd01ce1468e8d1cfa07841528eb880db14cc0128629052e0264398806d0a6e187c2758481031a1dfc2378072813318a429992590ace2552039c4eb090206343bf80250a661cc49e9806d126e3ab2036c4eb090206343bf809b0df215bc2b684cf0a361f1c1d3809924fd00960c68533004901ae0358f1c809b1434299873a8087010c99a8007008e46fc026852316fe1d9a026c04700864bf400393351445010e0038318804b13ac012403f81d23f0201ac669066900960b395ac800f00d40268007004a011401f806d28722d846be92e30f3a44c402186a70052268c0ac8eb51b3d010e01f8007004a0114026806d28722d84971879f242e05ec6be8d0700e6010c5f3407389c61fea036c03f009a001c012804500da11c46f18ddf2902030a036c03f000e0094022804d1a0e377c01a81230d3e2d82021c025006a001c93782cf03f2174c0218e2c8097575c426404397fa) (q (ReplayFast.packedGroup 6 0x58400f41d98a7613c49cf927d03b238ba0a1c6eb00a6503c9b081430c6232346458475191109f61e388950c02205a078c69d1f3e03c47a84277814a1cda13ac1390e21049e2b483d3024d04fe09f8775027909ce02b8b2e84d70414057873c8353015c000cc931aae4b8400081a91aa6355c6aa92fd29022cba0d4cd571aaa4b840f081f50001008e0d480228007000c01141fd83fa008a134c5f7004507560ea8022837706ec01142679876008a12ec2c7004509663b8802284a309ac01141a38346008a127c927004506660cc8022849722440114249922e008a123c86d0045091670f80228317062c01142438fa6008a11dc7d1004508e68348022846f268c0114233aa52008a116c91d004508a63598022844f1014011422591e2008a111c8830045087e43b8022843b5574011421ba19e008a057c0af0045085e309802284230a5401141fb83f6008a107c28f004508361498022817302e401140b18162008a0fcc1f9004508263078022840f0b4c0114205859a008a101c29f00450806312802283e3186c01141e5840a008a0e2c297004503261658022815b02b4011400180ae00046aa40a58c52008a000c057038a350c0f081f11aae0094467831107ba355c6398d530dc2149c4c4898508f61c8499f93e915d250c4945818503021e44064885b014a1f243ee876100021edc1ba85590bd607941a841c580ae350c0f081f11aae03bc6aa8d2d0a4e029c01282011aa6135c10184ef267e48c457484af01421f543c881c502aa56a402e8d1f12162d641de42038402354c59786e10e4205049444201930e07fe362801282ff1b9c0bf921316f107d69b8839525b5002e005802283e70adc3668e6883bf077c01141f183e2015c0f08d57004a355463988ce83e3015c540805703c207c40e88b2f1aa652046ab41f180ae00bc6a940b7816e008a0f7c0571aa9078602b8d4a83b312e426584c9114d053e2fc809c8017002c0a741d5801655a20e9c00b0bc5073e0058c1c837b002c4df41b7801631720d9c00b0d6d06c60058798835b002c48441a3801626d20d0c00b0d8d066600588f28317002c3f740cb8016032a0c4c00b1209060e00587f882eb002c5df416580164d7206fc00b01bd057e00595a082bb002c263415180162b4a0a4c00b0e7d051e00592ec8277002c42441398016385209ac00b1c1d049e00588ea8247002ca10411b801630c2086c00b1041041600592ac81c3002c94740db801647ca066c00b2361031600592668187002c90540c18016087205dc00b0c2102be0059110813b002c2bd401f8016007a003c319000e353a04dc0db1a3a34dc21e8d4a8133393c9b48a7e810713c438a40798e6e01b630f802280a7015c490404780ae25fa022c3f30045010e14c8022804b015c649401d8abe539200cc0571921004e005873710d614bc27685ac8017015c0418043008e002c009854703b5004e0418013008d002e041804710fe002c009d2fd1245002e005898b008e020c29980430a8e22c44b380251305002e03c8083008e567400580451306010c26e80130a42150c40791512c16088a009c08300160114036400b801615cc00c82808017002c00c8083116602f4023801d0026008c30f803100b20b344e794488097139c74c4043809627fc025804313d602640294043808e14cc02580530086148c2bf895b140244a445584310c620dba04cc607008f011c041c0571335014e0258992808f012c029808313d6011c4c9408380a6020c02b8983133e491c40791510fce3e2c0e5898b10fe031c11140538106014c288824880a714bc03c88b308c24f4c27780528107015c392808312de14d403c85391e31020e4bd80831316012c4c983770ada15942ea92e712cd020e03c837706f60de4459813b12de06c443f887112cd014e03c84610f2a031c4409339116225bc4bd8967269e0564054404b80ae012c02980790106117c04c8e890199026602980790106117c1b7804b0ae615b43ca8655018e260c4c580991cee05dc4b3845311d1020e1bb899b1222020c4c1804b131625bc4bd844d1f4e203c8a88377122225ec26980790a72509c97189431c6222c204cc98305c222c2041c04b00a601e42b9856508c63a243ca836f0c564e5c089811f00e752dc02c404b80a601e4232804b0bc23a244cd406382821e72025c0630096015c4c1817b00e5012e029804b130601144f9404b80a6020c4588043008e01141b5804a8107018c03c8053116a14e471882431286061c039c99b033201b6459896e80c7014c4b380451361014e02b808313060264029800b002601b403d807300ae01e41bb8c7708c24dc44b3896f1c42018a04cc05710fd024eae38022810701cc26f806d00ae0ddc43f899b122222cc4bd896f072e45f2039c05700a622c2036c05700a601b4458407187663c4a036c05710fe01b40aa837702b225ec24e892280db014c005801300f6015c4c581a100da260c35881b680db015c029807906ee002c00e89cd02de259c77084571c42116c771405380ae266c02991cb06ee244403c85391c62260c4a1944b12f5014e0298057800e008a029c1dd00a613c403c85391c620dec2b98379003215b42b2801300ae038c440842f08c2195473b86eb034a396441f89231c5218ac0368be103f209f402c406d803a414a02cc29b0045) (ReplayFast.packedGroup 6 0x7c89f854f026a0c14041809d02ea14ec09740838ad21cb40d886830106016401e81d702ba06e209ac01f0f523a4c0cb80e117be04d42c98483273e0b5c0fc8c36826b1bac016c4ed0e2d007e00f802389da1bac3ab8e93032e038474c85ef0d6a062200fc01f09da008c89f86eb0eae015c00e81970a761c5c09a802d018604be9f38c5303ad00b627686eb0e2e0384a0691b91351008e0708507122a503200fc4ed1d26065c5ef8c0d04a9007600e8057003d007627680e10b9204bc2f7801d1d2614ec29593710d9654bc01684630eb20aa402c940d004617e421040ad85ae0b12016c4ed227e04b42a7401f89da03842e4812f0bde007474981970dd60b7c016961508c6153c28285070a1255b4a0686510c9e036c0b88355058a2dec09e8059007a02b400f813b02a504f61628279296e04f421484cb117d00b616f8cc105be13b407085c9025e007474986ab032e14ec15385070a261cb43ac913f0a9e0d5406d8133037e35bc016817705ba07242bb8d46854f13b42e48e930d560b9c171819f054e2c9a173c0e104e61ed46a142e38dd6156c97187a10aee1facb0c42df832e04d2097c4ed1d26065c37587250a5e1cd4a0786b5181a002a00ec4ed0b92038400e85ef239604dc744401d8dd60074276854f0a0e503407089c10e2e03248b6401d81c21bac276812f026e118c89f8507281a18fc00e8717181a020c5f0803085bb09cc0148ad5164e2c9467d8b2885b71fac20d42d984e6410c6a142d78bf217b4021419780a613ec0d040e18286065c276809301c204340d0c057132d038609080e0832f0404375852b13b6065c65a805303410b5602b8a0c85a7015c69842d1910a0b0c6a1429d950a0b0c6aa402980522caa13dc169129109b618781428483116c7a391550c110766aa4826c8287015c14e8c9104822bfc26f81d900a605ec0a18c9923f21e848a887eb101e45f444f8c8b192e0bfc6464143853a324413d8143192d09061208c8b053a0764077805303ba033c64b87cd05fe0d6c0748f86848309ec0298241191e292c64b4241853a324426981d9089e09ec07780a703ba033c9c78413048231e214ec27b09da0a74646846127a6325a14ec2d103b109ee0ec829d191a09ec64882d18202322c11788f50fbe0554afc837d1c2e2d6c647429d84f632440ec80ef15e2325a13dcc9503b209ec1668c9884f7137413d8c8b0f9a325a13dcf1b03b1018e03192e283b30b3c02b81d9192211b40298c97040e01b414e869683b3015c16792e116fe326457f81d9192a491c4079151039603746468a49192d07663ac805302861bac9a195a5259a09ec2e781a103b10b3e02b8a50859b3e2c40794fd09ee1aa2165ceb50d360fba164c0b702790336a0792d3181a193c06642c789b6244a093c561024d000e064800283fb08140fe426788d6099a162c3f7008505f60be87f68577015c3fb412380a6048a15cc1132a25020e0f580828243048402942b783da1a8c04e42af8782214a0d9c563036503f62d98a1481ef56ac2d192bb040503ce21c837f01e603f407b884f224d013606e804c81e724b40798c6c852705a4149852b09de069c65e951f060e56a455942a98a56008ca8f42a381a634f214fcc5f053e30fa150c16f061904560778114853f3014598404f87a214b4027429b89c20b9a145c0571a7900d632180350e91088e02b81d68203119c111810084a3015c542422780ae2cca111c46726e2089c8b08222835b04c4040411596962f0a05fc0bf1a6103fe081846101fd040e02b8c968077118401d81018a5a015602b829e8077015c57880551a8e015c5788a8500ae2bc45c59145007634c46ae80a71f1650a43c887df0f4a4a0c4318155275e385c27e837d07da02fe2258d2280ab02fc01dc05500ae2bc401d8461228a35646988a85014e033c9668d2306ba112c7d681151eb902fe244805715e2135c6988a85171650a464b879d0f3e1e4c89887d925060554497848d0d56348c40c8233176d015602b81d708c22bc401d8a8500aa02fc14f855701f7141494f40bf83ae455404a88032a7e0e4c07a4055840a015404a92372a7e094464b405598d252b414580551e4604047c0405581f654ea01dc05708c200ec342814f053e02542828ba0807711848a280550076025440181bb100a0a8a01dc46100760a84214403b80aa02fc0dd8005040652ac01d84610972132c2ab81b903ad03d66918d31125e2a145db8c45127102fe2309145100a053a02ac0550b2e02fc23081eb01ea06b401b89b70206302c3748aa6835b02fc578846101e22a12081c46103d613b40a785f9035903d613181f914a203c60788f1d020603d202ac461012a038c02a829a85472e84150c505053f153c3298554853b01b410f81cf839e1a4a14dc3d7280103d607a8ed0853311840a742978c9629ba07fd3d309720f5ca0084290a2a087a078c0f101fd0a565d4844b17550a4e35f87e4829f10b421584b928a5040e081869d1e39040e34e8c62810716ac0a7407b8dde020a027c04f197201ea027c049009d03e68a8880f0f421fac9fe84a1272903d607d80f51d8103c607c80f081ff3e7c08180fe852309cc1618a0c851f112468e428d8a72107a145d0131e7a03cc7c442879bf2113c51e42858506110c5404283850634dc2228a7e850711642208a7a82c3)))) (q (q (ReplayFast.packedGroup 6 0x48602b8bb900ae09745db40e798e60302071c057176d038602b8bbc8183015c5cc40bb80ae0f9a00dc0572c2d002602b872503da002400d81e700a6263c71486c524c60a8205cc05704a634e42a0841901ba23ec40740b78ca2057a001c057129a35044bf940f0e4a39cc71486c50c0217b4596815903220b2c5d880a704ea096453f8cff000502c602b8d4f27ea2cca052c05706a9016e1e89060802313bc0da4001814a016c00083dd002101be02b886e80233fac82e909d002243aa02dc25d0097015c1ad40118df60bb2007c0570095000605287370176029401880010022015c05b800f0172010c0b7805b02e60b9402b80b703ba02c4070405b814a00c405c800102de00440ea8057016e003c0ee80b10606016c0378147014a015c01880b703ba0d54813405b81760294018805700b502ee0528031016e003c05d4011814a00c405b800f0002004421880bb00ae25fc0298155018205a413b86ab0d8a3a941a640c1817202940b787368023029401880b7001e004405dc7cd036d00460088057006202dc0ee80b1130e038c4bf80bb08a6116453b40bb83d2254c805405b816e0b94021400f80ae040405287a9000200c405c80b700860b941ad80bb01d2039c09081d7034a06ac277800f0e4e1ca428980a50f52040429b80b90162016c12282490d8a030409481d880b707b449981d50816132402d412181ce1c9c39480a50f52015c1ad8031016e010c08082e5000202e40588535024e0fec09081ed230e24cc0ea80c11cd2169420595d504ca0eaa090c0a5006214d4000812707f6039c39480b9038e048402981732306004c0b34127a2aa56e4aea40e7814a00c405880b9016e090a05dc057016e040405287a906b602c405c845b07a24c3409d93d903ae1e3c4bb80bb092a45da05dc729017603046168309001f012c0b94001814a00c40dc800101761cda000c1bf0296006c24381b90a6e049c02b80a50f5205340078031016202dc0738001024302943d48057020200c405b804305ca02e405881210489000608080010cb23234055886f0c5906fe02b81b9020202943d480010cb20d5c0df41c7814a1ea402b8359204d06fe43790ec837309740528031016e06de02b81dd06b6409a0b7c53f02dd04ee080824082431b440db818d024204ea0dbc6c505ca00040db83350df2057c4c7899d12c6180c05541b783d208640af41b18d561b444068d448123015c05582510f52024433f86668123015c048887d036e1ea20d7cd2714f234bc68b843f164d04b62a7812d0aa5065e674817083131bc4acd41759a3a34dc47f81e082db0324138416782da06bc0b9416198f22e2419e8c948017008c9aa800a82bb44dc0b841538bba169209ec4dd091d04e6ac783c7100101c60388f1d21ba0edc871407180e23c441dc90de80e30ed403841358d761b3404e40e181c213ac037412f850a0a0c0f04123889a0a3a07ec2070d2d03962408e4681c3059c0b040c582860092061cadf144d018621c806080271b3435d80150139002e29784ed047e004c35a800a81774c3422d9371240502be0f381eb008502b62f680c48157024453f92e1150d024654280ab01222212055c0ad150e2a0c370848901562a045788b7d14f502b60568a6318e62942056d231150d02460fa80908157221454184d7150e29dc2e08ab7267e2ba435584af0faa35cc13b8a788123024454292fd14a102460488a82812b358c3a4409185aa5204543408f94fe2dfc16a4083871e02ba030c529014e23d411781550fbe2b62025c04b03ea325a025cc951912012c646805309ce14ac0a1854f2a5e2944239947318f2325c29581f307e2005408280bb0e75012e4bc8a510286009464b81f5192a012c64584510a52029c04180611c2e49641be86ab011e322427092c305361c143cf87e310620e6c257884b07da071c2ef83c512c9023e0a18cf881071b843728c99002e31e2030c97914a2012c64580a70286009422881550f2e4a0a028c307028500b63508123002a1b62011c6ef0059007e14a8a26803b11b434b400580ae13b40cb801d000a03841728051281a007c749864f0ca2036c01187a9192d007e07084ed032e007400282e500a2468c74986eb00c20b9400f835503ae56a4966818d2432400a030c4ed049a155a028c6eb0e561cb409c8716803f099438b4005803a3a4c0cb80e10dd613b402b801f0f52020c283852d0a56468ca0680050d721b2408d80ad16f62a1438b8c150512016401e8aeb017a07e41aa8cbb03ae54e45db82a31666018476540058106141ca06801f1d26023c02893ed0476001432d405189da1bac04780ab010614ac00f87a90a0e503407e850300ae0074070853b00a2016489c8091012a2942055c9b70e2d0256078854b13f9024621280951701014627686eb0e2e023c12b80830a5600740478e93003e1ea45bd850718aa027c8d1851d00ae03841aa8cbb03ae40241688cbf00a20a42047c01f0106141c056940c8107007c04180ad003e020c0218203011e50343968280810713b437587171d26168409a84ed0a9e007c3d48057003a065c07086eb0a7605d404185cd0362030c0558059007a024409780e517760a747d1412f9d3202f2055cc15083a1d3a041c0831d2613b400f87a901c21bac055856b107d020e74981970b421ae4276801d00ae) (q (ReplayFast.packedGroup 6 0x136c229813b1aa6052e02b804f1506491440791512c16015c1e88c21274e18c48d08d5a809f013c0a3812d938e00d2079d13111c9013e02b80f31aa6013c0a488ff0069013e02b80f31aa6013c38e813a809f015c077804f079a075a079c057009e03bc09689291ab1013e02780f30291013e02b80ef029604ec080852d08b6354cadc8035009e2cc422b8eea8297029c02b803507ba46347a08d45257651f2079c05701de03cc09d81010a5a354c8cb9275006a18f49e88b3081e7015c8c68d450a4e0ad46a98035002203cc6408d5a8293015c69d414780ae353209dc0571a5d04b602b81011a5e14a42308d3b006a01840948d44821f10ec01a4029a2164544407887b0069004602b801119d21cbc048918d0202001401a802f00c234bca398cd90dee0cac14987588023015c8a28035002204b40eb802900ae13bc048810115ea001409d8d45033e51cc08788f519ba0174637413b80ae02440808129027504b600280350e5e07dc02b8101005e04b409dc96b02860524698412d80ae1cbc0968159197e22b40a48b32825b10cc103827c805f015c8a2802992e6050c0a48d3c8023015c8a28005006a0044422872f03ee34f402b8101000a00a40178d2e8053015cada84bb08da155428387530c621cbc002812707160564598401180ae02448a28101006a00446938d35014e0dfc503902d2b9a3d02008c0570122040457a8005006a00446a281291a5d004601a839d0122040457a9473087e04b4087860511ea04a402e817702aa0044014412d80ae02448a28101000a00d40d78cd924ea1bdc67a4129814e08bc1bf87df2b25049e02b802e824307e464b410d84e206ac136410ba4f210b2073c72524c6014c0b240d1840e1a4a032c065003d030602b8356806b015c691805701a200d453b80c1164a074434340c180ae030469140e3a5fe2392060c0571912015c06880c10b36346a060c05701a2258c06081ff1a41030602b80d10a5e00d453b89630dfa520410980eb1a4a2ea402e81491cf607e40b6405f8a5e087201ac0571a46015c01a805700be346c06880ef13b1017e02b80cf12c2149c0608b2502f613649a791c10f3a1e7c3c99131242e580c4728cb30b162d2402f8371191207e41e782e910cd030602b8d2300ae00d606880c11a420014692803500ae1b746508c888183042c02b80c11a4a03444b1825d1a2e32240a4871d1a3d030602b86e11a4600d602b80cf01de034461280351a3e2bc406040d180ae03440718d21021a335c4058d2501ce13744b187bb2216509c5d4879f242e348c3e681651a2e346c62583e5050e4fcc9b08155099a2c92086c0571a46015c068852301c634849828d250dee039c3e6872526c2345c0608c4b0b19039e02b80d101c63484923880f1a3e1f9c692810b01ce335c37b9151039603740608c89071e043208ac5610d9e08040f28247058a0e4c0648152821b015c4b1935f02361b3c10087368217015c69140e780ae034407192531a41038e02b91ab00ae038c0738b2481db015c273852b231a33a40eb89d7034e04b2073c0572c41038e02b8c8900ae38a469140d180ae3472061c7e70215030602b8d1880b704340a1401f80ae03440618ad5003e2ec429188dd01c6030437b80e7176a491c407881322a21f64a1481cb0392289c0638745095e12c45db8725002e4d845d78bb317120e3c5d48db7234e0b1c3558bab03a6117c02d40e780ae007c5d880e7175e4434407915101862b5427880d111ba072c3a280cd176d039e02b80c315aa038c060831f1711038e02b801f1762148c8859151101e150c26d8ba881a3015c00f866f1761030e02b801f16fe2ec200fc057176e015c0718a2701a206540768ba916920204271801f175a0e740618bb3062e2ed40fa8e05175e0564772817f01ce05c2061c057003e2eb40688ba909c6038c0ca8081144e2d2446e81011756030c2948c6d0fae2ebc1be84e714962ffc5da86d110e65824761401f80ae038c5d48a2701a2045400f81012b3a2eac5688bae803f015c071801f01a206540408a2716922ecc17282c31e09045602b80e301a206540408a27169211845d982e519d9007e02b8ba9144e115c00f81011765034602b80e3144e2b542778115176604045d58ba9176e14bc2a7846101a22eb208ac0570cbe038c5138ba908ae04540908bb50bba36dc87c412180ae3a245db411580ae038c51381150e3a2eaa08ac05701da116c5d680e309fe289a071c05701c614bc08a952f15a9045602b80e30a5e03b408a8bb308da4e4ca408bb4822b015c08a8bab01c604845da8e8903ea118c5d78ba90cc22eb2090d36d01d9045602b80ed01c611a47448bb50dc204045d98f4527062b52076c0570242049c08a8bb9176600145da8db70bba04a4076813b025b139c2959371231a04b409b81de8277015c0908bb9024e2ecc0028bb51b6e177408a81290e4a498c5c4412980ae2ea45d58449175e0dfc5db93c92a621aac87788e708c62eb208ac057175204845d58bb90186289c08a8baf176e4f243d486ab0c02390208ac0570242030c5dc8005024e17745da8db70a6e14ac273811501c61c94931801713c605847ac411580ae139c2958a270242030c5dc8005024e17745da8db70a6e04540408ec713c61c945db412780ae2ee446e81270292038a093c0571711) (ReplayFast.packedGroup 6 0x140c0f3800d0a6e1a5c2cb809d020606cc0fc87c2806700e40198461001a03f202bc05702e9079602b8b928247015c09141e380ae0b6206bc05701ad023e02b808e817f015c05f40f580ae03d209fc057027d077e02b89868137015c04d412f80ae04ba04cc0570131077602b8cde83b7015c1a741d980ae076a0ebc0572bc1075602b892e83a7015c7e541d180ae25aa0e3c0571895071602b8b86837f015c5e641bd80ae2e2a0dcc057177506de02b8bd4836b015c5e241b180ae2d4a0d7c057045506b602b89308357015c33341a780ae46ca0d2c05719d1068e02b90e6833f015c979419980ae25d20cbc05712e1065602b81dc8323015c4b9417f80ae21f20bcc05705c905de02b8ce682e7015c672416f80ae25020b6c0571a65059e02b8d2682cb015c645416180ae33620aec0571a59056e02b896c82af015c4b4415380ae34aa0a7c05714c5053602b8a7e8297015c53c414980ae2a020a3c0571a69050602b8c8c8277015c69c413180ae34fa090c0571651047e02b8a7a8223015c66d410d80ae34da07fc0571a9103e602b8d4081d7015c59340db80ae2cb2042c057162101ce02b8b3480e3015c63c405d80ae2bfa02ac0571339014602b8c98808b015c6a9404180ae3542019c46127260404019804107b20114048805104c609846d980f080a3165c2ed8c0b0b5e10b2022c0570066165c230939303ce02142ed81a3024101062309363085100ce230800d00661a142aa8039022601ca01cc46100a900ce0198461272603fc2fe859711ee07e42ed4033807200cc2cb84612726003402c82610aaa153c2ed84ef11ee06b409d8057012200d42308101003e4ffc69840398066040401e94f0806711840068693023e1552006c0571256015c022800d0066174c02080390a5e11849b882288067010401c800d0cfa11842828427099223dc01985490b22176c38982090379011601c852f192d010623080390a0a23dc006867d029e4dc42c8868b0082176c022815d044a4f62022c00d0d160404230867d029e00cc15c8505084e13242a480450ede0712022c00d0cfa11848a4814e8083015c006868b0202118433e814f00660ae4020872f008a065a020c05702021184006867d029e00cc15c80390a5e1a2c01d8041192d01168a4804183f2071201cc461001a19f4019814f0b22153c25c84ef07ae00e4024811901024f042e5826304da0adc028403980ae003433e84610a9e12e4213851507ae13bc25e84bb096a4e4c019814f0b221a2c29b85f30072044c0e2806d192e07e4020801f0b060cdc14f9077214e08d4785403988c2153c277939326e2024401a810100da015c0fb8d3115a22cca019c5570aaa12e449f400d80ae24ac2308101001a4dc4ad580710069003600681f1042200ca006c461007208240f8804500ba003404082050d2a196c0e2405d88c213bc802854f03561414136805111ee0ada022c46100da00e401b804509de153c02e804900fa07e40a1405d80ae141401b8429074a048403e404580ae0484040403988c24dc4080872f0072017407c811902620a6404280450bda01b4075819909da1c3c06d814281d707dc02b80eb166503ee02b8d5c81f3118407c8034806711840198111024a155c07d855480671184080806d0412083434a864b028240143ed826900662ff4086809d00a2008c17894d482830404a5a40ab80ae02aa049c093028504ee28285150e7503e681b9031076640b2079c1f90db101e61bf803480d31924322815f00f1013e02b8069029203740798431009e2a0c07c863d1aa611b42358147006a04ec29184db03c6269a07cc05700d2052406e80f30862013c5418389028e11b423480351aa604ec11e94970c6a4ac46718b31105e2aec0c7801e81e7015c03480f31be2356c0a4804d81ba01349848b7d09fa1e8425682da81e7015c079806902921c9407c93d3097600d4008839d1aa610f4acd40f980ae03cc0348149028e03740a08ce3221603e409d87cd0052354a0a0c05700d2052406e814701e6050409d87cd1aa6110431e814b05c2351400b8b308297134c886915d101e12bc9dc414180d2052406e80f9039503ce02b8d5880d3015c0278a8300d2118c07990f5166202a4971813b0f3a44c40a081790e361aac8fd8d588153118c29683d12c5a48cc25c8429018e044c9a7840315da1e72034c0570152051c0798fa7102244c4407915109a6509c0278a83131a26440348465029600d409d88f906fe05640ad8157192a072c04480d501b2458c3ae90d50f7e0d1a034c0571ab2015c0a380a901e6134c6a9803527ea3e9c3408181101e45440e580d901aa149c37888130fb2013c541898d132205340ad875d0ed608e409d837f00d235ca0a6c05701e602a40a38c95006a013c54188f9093606c409d837d049503ce01a80571a8a02a40278a8301e62cc44bc814709b6509c671814d002e35620a6c057009e2a0c0798b3112f2051c26d80a90a4615044078ae91ab503ce05480f327ea051a079c057009e274454140a980ae013c5418035029a02a48a28d53089204ec07989d71a8903ce02b804f15063d1459892e301d61e741da80f28153015c0a6804f1506356c054813b02023d146a98617166102a60a680350862015c0278a8321ea4dc45988d4502b202a4971414d80ae00d42188147088e))) (q (ReplayFast.packedGroup 6 0x454489887d90396072406780dd095e12c401d81110472075c01a92411b61027606e8388812f059402884150281024603781a8811f4bf4007408ba13e0d2c8654045814209cc19f8044810300d400d844902a501fe375814300b64d0c72c87c103ce1de400f40678096236a030c06701f601fc0308007010200ec5bf822709e2022c0b986ef031a00d426d819d248a06a4407820722a2175c8d081cb0c6202ec06382b10a7211942c78b73097e0b4c22387092116214409f827f0d25022e030800724a2136c01a408180c204b4003406181020a2c0458463006a01840f7807f00ce03ec04782d308920244113897903aa012c31d90dd21ca25dc1c8409185a61c84031923107b6040c0b9852b12bd023e045806701f61c8403081ef1e8a1a34113408b8116019c07d80610fce07ba045c06103de00ec161806701f618ec01a845701020a2c41786770c0201840f7806701f61c7406182d3013e201a040c06103de019c07d8639009901860068101051606f416980350102018401d408182020b4c01a843308da081c9b8808b07b6070413e406180c204a41ed407f80ce03ec02786e100fe001c04081a9001a2df4145408b85a64dc40ea8ae48103020401d806701f60884027408180ce01fc003804f01f61b8415d9383044d01fe03380fb009e1b8429194fd101e47648a8806701f61d240e5863101760aac06380cf0fce00ec0d4820716e6119401a82d3088e42f2033c10300fe001c291803509b6150c407915100ce442c0b9406780ce01fc0038523006a136c2a1880f22a2197c03f800703422dfc0e58227019e016c01d80498092013a033c07f000e148c01a84db0a862054419880f22a207bc22980670f1202c498480c7019e0a2c01d845f184218c40c7801f019201dc164406780fe001c01a81ef08a6136c1698067284e05ca033c07f000e00d40f784530102019c0588169035d019e003803503de114c29184db0a86206c3be801f0b8a235401d8067063e4bec27581690bba56a409990f880cf07bc2e2800708a6148c26d85431026485c3ec81d9044e013c03384e90d960aba040c07f000e00d40f784530a46136c2a188130fb2204489883db03aa02240fc801f0b8a461203fc07f007600140278103010205f4076408181020b4c002804f00fe00ec0ea808b0576089a045c0e307b5020603f803b1e8a089c0bd801103de00d408180ed07b602a436f828a80ff00d400881ef22a6089c38e88ff05a60f34145407d84e2025c00f406b8a3e3f0a01ec71b22ed00ee12880ab00761bdc0bf803d27921ea439285992aea06ac21882cf071e046c08f806b095e566a01dc03d015605fc01d825080eb170401a403d8156023c0ca814d007a01d40a782cf1082249203ac03d032a0544128403d829a05fc0ca804f007a0194923880f1026454403a8251002e221423d82cf071e072c0e480c7037212bc258807d02361b3c9aa883c80fb026401a810b0b82211a03ac14d248e203c8a8910b029d00f60a6817f007a094416780a5030500f626e852304a21bdc3e69361029600f408f406b81220524034c6df00690196018814880bf095c4438202809300c402f802f00ca0a2c232804907ba081c0348103000e049c0d3806b09d605a48b195a904da124c65e406b834e13ac0b4827b2b52141408c93a680d3001c01a844707ba0f6c0ea80f711ae23e481490b7018a1aac0aa81c104663d8c86a801f01c23afa032c03100be1bdc9af9361032201a4062405f8062019402f803100ca1f34073872500d61bdc20681c70b1901ae37b815315ea043c0c44065806201941698101000e137429193090e9a00d2032c0110a52001c26e803c80931bdc018804902ce4d841694049846e00c201ed3fd101e2044019d2b1086a0374a54939511f61042018c03d03c200cc0ae81ef0a4206a45bf8031008a491c407915109ba09cc39281df22160284aba8017090a02e4062864f0ca20e3c08a809c806309cc0d4872524ba13c40188484807b06a40f78725006614bca97827325c600943ce9263226212140f288e4807702943d493c90b324994056938a806f078c36880c4806306a400281e109a600c405c4033835209740f7403183be06a406681ee801b00340198037006202441038203024a32ac45c81c4806303bc01b8033001a040401e80490fb600ec018404980ea08140dd403d81de52d40408205040500de01e864b006e45142308049097229ba024c03d006611840808049074a019434293d3040e0814048801f07fa02fc0354065807a003401986470589012601e8461006e451414b403d806e00f401d404398460f241bf815901d500f6006846101a100de2309371006600340188101257600da01cc09100ca00d201bc033001a010c0188461006e4f4c45c84ef0256088a01bc033001a010c2308101040e081407a4033820200cc01a8461007a024401b8039040a007c9ff852f05a500e601e8091006e00e4230800d01e2047402c403d88c200dc01c800d040e108c02c403780661414230803d08520e9401b403d809200de01b800d08c200f403f872f00f900f6131825f0d2d00e6019852f007a00e40898cab038900e601e820708c200cc282842b0852132c25c8647007100f60198101007a141423080bd041e022c21584290c8e12e426584610066141401cc8f70a5e) (q (ReplayFast.packedGroup 6 0x54018809d002200542068056802b000c00a80610047197c0498048802b008c00a80608047008c29180350e86203c8ec92b10876190c06e937a804700440228040802b0044049804f0082148c26e9245101e2044019826702d900460308023009e009400a801f00221ea401486010c7a10dc16085c3005a19d2008c0250a52103401c806d043e012c01a871b00220e7401d81b901d2389c09c4039802a007c011804f004a10340d48091086e0b042e18679005b20bc958902300690056011802507ba10340018015005206a4036821f040a07f41278737015e1c9c082801103f207ec2e5802d0db221cca8f868f00b227e432d40298a5e08743d480650c02066a00ac023004a1034001865f0c7a00a439287a923c6180410b81ad0cae46e42db8015069a149401a4015802a4dc48c68223026604dc1374029804a10dc31e865f0046013c1ee840d006a0e7481185c109c21fa43ec8d7307760d341be84e717fe1b4404b4023804a000c011863d086e00d481192b1105e063c00f80610017002c63980528047008c00281a908da3a240304023800a0094001803b01a6029c01181a911fa007c15f803b087200e401a810925be269a012c40d004a010c0d4806f0cb200a407780d3007d00a60148025008606a4206806f0cb200ec23490fb087a00d2011c003006a142c196804f0b7a008a021c0ab005300940ae806100520084075817b00d1008600193c90d56001402784ef002e0aec9e9834d007610c426b82c3004100a6022816c804b04040e8802500760074030401188da081c349847d0bea004432e401d840e11b4036821f039e0072012c101002205b41ff80348007000c02d801100520094001805b0e5e00ec080807f0c321e843f5808502da190c02184a8810b30ac01a407f80520094001805b0e5e00ec069810102c205dc29483c70c86010c25381ca80e3024c030405b8006009406e805b030e07343d087a50fd6218c03f8085008200d44d3807102a50216321962a80ff00944a2803480b7000c02d803b040e009401481dd0a4601140bb807f009e491c407881100660584038c7cd00c1016e01280dd081a03bc026c1952b81000e012840d0006019401880a101a601340f0812f0289013600180a100ca06a40128005009e51cc01a4025806a000c026805b004a06a40068130804b00a402d80030022019405080cf1c061e74898802500220014030825d27924bf40ae86ab05660d3202dc04d0052000c038808509c2136c027804700b60782042c04d00e2000c047810d010a0782047c04d00e2000c92880a10222021632681db00c101c6020819302ed013602680710e820304042923103b9021600187410352148c26d823100c24914928803b0472203c0b0820708ca175c48d4071821a064c088404d80061d040d48029009a1cbc01d404d80061d040d48101001a059c22580030e8206a4080800d02ce029c0778111008603a40dc80c1221612a4794957b0f420a9415682bd057e1dec7cc801f020e09e437940438e36087c0304029800600a4021800509da06a40cf852f00c10116321804c808700a40018061006f024c032827305d60782014c04f0052076401d80cf006e021417081dc806f013c0ec803b019e061c88594c50f3e036c90b947f006900a6030852f009e000c01480a1010a087c10e817b0e36068c88c817680530184027800322161e7c90e8b75003e00a4036821f049e1cdc39381fd034a03ca014c1a9008a00dc9e4400380e2000c014808f015a018402782bb0cbe0d34293804f0dca00d42e080a504ba4f243558042814b029402740ad806a00ec038808f0052013c2e0865f069a135c37284570586149c23d8187019e442c37f957b0f3a1e7c0e083ac811f00a40018071000a00d4047803b0586115c38e80cf2742442c105957b0fea1e8407f816d013e070c0e087eb09aa14b411e92f5194e04c2047c08f000657dc030408f80e2000c00280ac8053000c014808f009d02b6056946700e502b600292e30f4a218ca2e805100aa07fc030408f83ea0182014c029006a01c404780a5a2161e7c3d287fd10c65634a2e8072811f00d42e080290006197c03086fd0a561c9473d926303a64362014c003011e0182001c071005202b4052865f02a61c7401d8003037e06dc03086f520de401c09b8081210d000e05681530e3a00ec05280b703b2013c01a80190006018205bc071030e02b40a99559021a1c7401d8047014a01dc885879f0ffa487403080a90192013c03a80350dca138438286ab003209141d7821a81631aac2c08060815b0294055c25d00c102a627880cc814b01c4a338029008101c6038803b0152018412e871d02c101c6054806102de0294297825d27921ea40b0952f0316085c042863500e202dc08840a5815201840ee8b7f010a02ac052804e815738a403840a9806a05dc05480ab033a0772055c0ef02ee02ac234846302c2105408840ab80c205dc744804f0362068c9c140a982ee00d4030803b0e3a180c27f819d02c2013c08881dd08b63a22052c075013a04440528070813b110431e809c814b491c40787e722a2442c0bb881122624bf432f86fd069a1374291823903ae1134054801f014a0b0431882f8815307e40448034814b38a402792fd0cbe0d3405287252ae9029629384d7248a512c40788111026) (ReplayFast.packedGroup 6 0x10016003c02080030012001400b8060800b000400381950076002c07c8527001a000c00780410dee002400294290f3a1e84898877b00c24d840f0871d02a602c4248809902aa568ca0e40078002002c00c80010016003c02080030dee00140089361000d00460058001001e01040048003000a001c11c838f00221bdc023811502364d7a008c0010016003c0208047001200142788010801b0004005800f00820014006804f09a2011c066806080230334003400f8002002c0018009001e0044009831f01f2135401a40138016000400c40118016000400c800f00e21d040d48061001e002c00086c5002200ec38e87cf007a054a008c00f00060024362807b0b7a0004005831f01f20634002823902a600d404081b50fce1f543f883c30dc63ad2007c74100160014000804f0dc2003c0d4863b0fce4d1c612884310c200ec8d780750392129438286ab00c208e439b81530c02048c04a400f80c2013c00794890075003e574884300da013c00686e1040e003c9408704801f000400580090b7a00d42e3801f00ee01f40fc8018801b138401a400b800a002c3a08061001a013c92382cd101e00ec3f391a1035218c403682070165003600580610e82024c05a81a880170184005852300120014006804f248e204440991310fb2003c01d823902da014497e80ff006a111c04481f9003e171c37882c6801f0034279804e801b002c29180090002000c04981a9001a00ec0ca80cf08b244746b28e52801b002c00480050472003497e8050801b05b400480ff006a000c47c88d702aa1aac025811680170024002800300164c3c054400b800a002c01d823900061bdc9b080650012005c027834d09ba491c03a880f1022204c8a891310ffa1f640e581c901b2035425784b103021c1409e8035003632c492083bb02ae056c24580270cd61d7c043400b8006002400080ef019e06540a8804f20a2491a004c0010012013c0ec803b09e60004004804f03b200ec06d800b0082001c00186f7019e4d3c3d0877b000200149b081e1104e00d2005c009009e0004a4080da8013018400080090016010406d817b03921e94431879b006d002e0048b7f25c201ca004c001000a00240038001008e000ca07864f0ca2032c041801880131bf4002800300c2503c004864f0ca22dfc065808300b9001603080110002043400292e1026100160088005024200040868003002e051c886880f22a2072c0dc80010022043400180050242005c0a3910d101e454440881c9030a1e4c0a08e29009e060425884af102a20cc40987d909a611ec29181970332008c018800b1c1601ac406802b0b1602c4356893502ce0f8c1f487cb0e46028c2df86370ce1002e01884d3006a026c2ce4005802200045bf810c80030044002800d0002018400581310c2e0482005c0010016003c0278001001a001401d80350c06454c039400f801e08e4000800b001a197c002801300aa05b403992e30f3a44c400a834d00f2239200ac46304721b443d3816b02c6037c55389771969004e23182390002002c0278005001a197c02587210c761e6caee943115d2520442d84ab018e20bc07585290fba0f1401a85b90892127caaf400f8002001400680510c2e0172005d1cb1d12118c111400180060004027800f00c231cc005400f8022000c012814080030014006865f0002003c04882bb0051003e00080610dfa0014006865f00ea002c97e800f069a132423d852710ae004c0b682bb0e3a00ea009c7210f36216c42f87dd10660f14213843108c6489c01d400b80c200140058050801f000c0c68537001e13bc26783a5006a001402589990efe003403a806101060cdc0338abb00760b0c22b80cf21d255ec04f805e801f00140258e9e80031bf4001818d001a197c002804b12ee01d400084c11d360cdc2d5916b04ae096c16b865480030034002865f0cb201d43c7897700c214bc37e84ef000606343bf86550aea09ac000800f22f5000632f878f0a5e19640c684ef0efe25dc32a857504d614dc89a91990096000400f806723260b042648c9f215e43140bc8ccb1c3a20aa000c5370a5e19640c684ef0efe195489a91991576207c0fc8001011a08b2006c061002a004400281a9001a064408081670096000c10f806d003a00d43948737037203a40099425028e0dfc7d54015802200140d4800d02621c8408081670242018c0d28146800b004400a8021000a0054001800d03be00c411180c500c21ea410a86510105001600a80030dee00140c684ef005a00340ef80610e4a4f243d493d30ea6080410b8651051a057c072402d802a0044010c02f0275005603080150cbe008200ac0030dee4d7c3d48217040218049e486ab04ba14bc32f8005002200d473d8015071e1b441a6802d02ce048497f82b2805b046c0f5802d03a10056002852f006a197c73d80030dee4d7c3d48217040218049e4825d0e4a14dc02980e50be600543288135069a0594016c005009e17043558449005a1c7c01d402d8ca2118c15b808a805306e401f400b800600340d4802900760b0c7c58c25105e1b84027800b1d124b3421894788053118c744804f0dc20aec9c1805c804b31cc030400b800607d400580d702e205e47f240158282004600a803b01a60044206804c802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37860 : (runProg 6 (evenMask 217) (s37860,get4 s37860 0) p37860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h29 h30 h64 h78 h79 h87 h92 h93 h100 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u31 := (R u29 (R u23 (R u15 Z1586 15) 23) 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have good : Claims4 f s37860 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R Z7314 u16 16),(R u1 Z18 1)⟩,⟨Z924,Z4728,Z924,Z924⟩,⟨Z1990,(R (R Z5437 u22 22) u26 26),Z1990,Z1990⟩,⟨Z2734,Z6016,Z2734,Z2734⟩⟩,⟨⟨(R Z192 u100 100),(R Z4016 u100 100),(R (R (R Z7545 u31 31) u64 64) u128 128),(R Z192 u100 100)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4864 u32 32),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5594 u26 26),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,(R Z6456 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z369,(R (R Z4334 u22 22) u100 100),Z369,Z369⟩,⟨Z1342,(R Z4983 u26 26),Z1342,Z1342⟩,⟨(R u109 Z2313 109),Z5697,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,(R Z6819 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R Z4571 u32 32),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1743,(R Z5324 u22 22),Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R Z5811 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3405,(R Z7056 u16 16),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R (R Z7357 u16 16) u92 92),Z35⟩,⟨(R Z984 u87 87),(R Z4784 u22 22),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2032,(R (R (R Z5464 u22 22) u32 32) u100 100),Z2032,Z2032⟩,⟨Z2776,Z6124,Z2776,Z2776⟩⟩,⟨⟨(R u14 Z249 14),(R Z4062 u22 22),(R (R Z7622 u64 64) u128 128),(R u14 Z249 14)⟩,⟨(R u23 Z1149 23),Z4880,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2212 43),(R (R Z5622 u26 26) u100 100),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z388,(R (R Z4430 u26 26) u32 32),Z388,Z388⟩,⟨(R Z1385 u31 31),(R Z5000 u62 62),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2331 45),(R (R Z5758 u32 32) u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4592 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1793 43),Z5359,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),Z5831,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7115,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7401 u92 92),(R u65 Z69 65)⟩,⟨Z1001,(R Z4806 u22 22),Z1001,Z1001⟩,⟨Z2057,(R (R Z5480 u22 22) u100 100),Z2057,Z2057⟩,⟨Z2804,(R Z6248 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z297 u78 78),Z4112,(R (R Z7681 u64 64) u128 128),(R Z297 u78 78)⟩,⟨(R u23 Z1208 23),(R Z4896 u62 62),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2233 107),(R Z5642 u26 26),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2983,Z6719,Z2983,Z2983⟩⟩,⟨⟨Z404,(R Z4474 u32 32),Z404,Z404⟩,⟨Z1433,Z5031,Z1433,Z1433⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5774 u32 32),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3211,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4640,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1862,(R Z5385 u100 100),Z1862,Z1862⟩,⟨Z2645,Z5849,Z2645,Z2645⟩,⟨Z3582,(R (R Z7171 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z158,Z3885,Z7474,Z158⟩,⟨Z1028,(R Z4837 u26 26),Z1028,Z1028⟩,⟨Z2083,(R (R Z5497 u22 22) u62 62),Z2083,Z2083⟩,⟨Z2841,Z6356,Z2841,Z2841⟩⟩,⟨⟨Z333,(R Z4280 u100 100),(R (R (R Z7802 u31 31) u64 64) u128 128),Z333⟩,⟨(R Z1250 u87 87),(R Z4950 u62 62),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2250 43),(R Z5668 u32 32),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),Z6757,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z489,(R (R Z4553 u32 32) u100 100),Z489,Z489⟩,⟨Z1659,(R Z5049 u62 62),Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z5790 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R (R (R Z7015 u31 31) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4688 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1946,Z5407,Z1946,Z1946⟩,⟨Z2681,Z5867,Z2681,Z2681⟩,⟨Z3672,(R Z7217 u92 92),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7320 u16 16),(R u65 Z22 65)⟩,⟨Z932,(R Z4738 u26 26),Z932,Z932⟩,⟨Z1994,(R (R (R Z5441 u22 22) u26 26) u62 62),Z1994,Z1994⟩,⟨(R Z2757 u22 22),Z6032,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z4029,(R (R Z7560 u64 64) u128 128),(R u1 Z213 1)⟩,⟨Z1127,(R Z4868 u100 100),Z1127,Z1127⟩,⟨Z2155,(R (R (R Z5608 u26 26) u32 32) u100 100),Z2155,Z2155⟩,⟨Z2878,Z6484,Z2878,Z2878⟩⟩,⟨⟨Z376,(R Z4346 u22 22),Z376,Z376⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4987 u26 26),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2317 109),Z5701,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3076,(R (R Z6828 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z542 107),(R Z4575 u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R (R Z5342 u26 26) u32 32),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z5816 u62 62) u100 100),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R Z7062 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7377 u16 16),(R u1 Z41 1)⟩,⟨Z989,(R Z4790 u100 100),Z989,Z989⟩,⟨Z2044,(R (R Z5468 u22 22) u32 32),Z2044,Z2044⟩,⟨Z2780,(R Z6140 u31 31),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z265 14),Z4076,(R Z7647 u92 92),(R u14 Z265 14)⟩,⟨(R u23 Z1155 23),Z4884,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2217 43),(R Z5627 u26 26),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2942,Z6664,Z2942,Z2942⟩⟩,⟨⟨Z392,(R Z4440 u26 26),Z392,Z392⟩,⟨Z1399,(R Z5014 u32 32),Z1399,Z1399⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5762 u32 32),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3139 109),(R Z6893 u31 31),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z596,(R Z4604 u100 100),Z596,Z596⟩,⟨(R Z1833 u100 100),(R (R Z5373 u32 32) u100 100),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u49 Z2576 49),(R Z5835 u62 62),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R (R (R Z7136 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7422 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1005,(R Z4810 u22 22),Z1005,Z1005⟩,⟨Z2061,(R Z5484 u22 22),Z2061,Z2061⟩,⟨Z2818,(R Z6276 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u15 Z302 15),(R Z4116 u62 62),(R (R (R Z7711 u31 31) u64 64) u128 128),(R u15 Z302 15)⟩,⟨Z1238,Z4900,Z1238,Z1238⟩,⟨(R u107 Z2238 107),(R Z5646 u26 26),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2987,(R (R Z6730 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z434 65),Z4488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1439 u26 26) u32 32),Z5036,(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨Z2474,(R Z5778 u32 32),Z2474,Z2474⟩,⟨(R (R (R Z3236 u31 31) u47 47) u64 64),Z6956,(R (R (R Z3236 u31 31) u47 47) u64 64),(R (R (R Z3236 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4650,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u45 Z1898 45),(R Z5389 u100 100),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,(R Z5855 u62 62),Z2659,Z2659⟩,⟨Z3591,(R Z7181 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z162,Z3974,Z7506,Z162⟩,⟨(R Z1037 u92 92),Z4842,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2090,(R (R Z5501 u22 22) u62 62),Z2090,Z2090⟩,⟨Z2847,Z6392,Z2847,Z2847⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4300,(R (R (R Z7811 u31 31) u64 64) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨Z1254,(R (R Z4956 u22 22) u32 32),Z1254,Z1254⟩,⟨(R u107 Z2271 107),(R Z5676 u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),(R (R Z6769 u16 16) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z501,(R Z4557 u32 32),Z501,Z501⟩,⟨(R (R Z1675 u94 94) u128 128),Z5053,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R Z5796 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4698,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,Z5411,Z1962,Z1962⟩,⟨(R u49 Z2692 49),(R Z5871 u62 62),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3683,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7332 u16 16),(R u65 Z26 65)⟩,⟨(R u23 Z941 23),Z4743,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z2008,(R Z5446 u22 22),Z2008,Z2008⟩,⟨Z2768,Z6073,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z4036,(R (R Z7587 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1134,(R Z4872 u100 100),Z1134,Z1134⟩,⟨Z2178,(R (R Z5612 u26 26) u32 32),Z2178,Z2178⟩,⟨Z2889,(R Z6552 u92 92),Z2889,Z2889⟩⟩,⟨⟨Z380,(R Z4356 u22 22),Z380,Z380⟩,⟨Z1360,(R Z4992 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z5705 u62 62),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6856 u31 31),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4579 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1778 u100 100),(R Z5348 u26 26),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2549 113),Z5823,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z993,Z4795,Z993,Z993⟩,⟨Z2049,(R (R Z5472 u22 22) u32 32),Z2049,Z2049⟩,⟨Z2787,(R (R Z6168 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z283,(R Z4084 u32 32),(R Z7663 u31 31),Z283⟩,⟨(R u23 Z1164 23),Z4888,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2224 43),(R Z5632 u26 26),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6680,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z396,(R Z4452 u26 26),Z396,Z396⟩,⟨(R Z1408 u92 92),(R Z5018 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2360 109),(R (R Z5766 u32 32) u62 62),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3189,Z6903,Z3189,Z3189⟩⟩,⟨⟨Z609,(R (R Z4616 u62 62) u100 100),Z609,Z609⟩,⟨Z1847,(R Z5377 u32 32),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z5840,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,(R Z7149 u31 31),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z7436 u31 31),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z4828 u26 26) u32 32),Z1009,Z1009⟩,⟨Z2065,(R Z5489 u22 22),Z2065,Z2065⟩,⟨Z2830,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u15 Z309 15),(R Z4254 u22 22),(R (R Z7743 u31 31) u92 92),(R u15 Z309 15)⟩,⟨Z1242,(R Z4937 u22 22),Z1242,Z1242⟩,⟨Z2242,(R (R Z5650 u26 26) u62 62),Z2242,Z2242⟩,⟨Z2991,Z6736,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),Z4496,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u29 (R Z1492 u13 13) 29) u31 31),Z5041,(R (R u29 (R Z1492 u13 13) 29) u31 31),(R (R u29 (R Z1492 u13 13) 29) u31 31)⟩,⟨Z2483,(R Z5782 u32 32),Z2483,Z2483⟩,⟨Z3255,Z6976,Z3255,Z3255⟩⟩,⟨⟨Z821,(R Z4666 u62 62),Z821,Z821⟩,⟨(R u109 Z1918 109),Z5396,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,Z5859,Z2669,Z2669⟩,⟨Z3637,Z7202,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z178,(R Z3990 u22 22),(R Z7512 u92 92),Z178⟩,⟨(R Z1041 u92 92),Z4846,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2097 u100 100),(R Z5505 u22 22),(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨(R Z2861 u64 64),(R Z6420 u31 31),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z354,Z4312,(R (R Z7822 u64 64) u128 128),Z354⟩,⟨Z1284,(R Z4960 u22 22),Z1284,Z1284⟩,⟨(R u107 Z2278 107),Z5683,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3037 107),(R Z6785 u31 31),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4561 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5314 u22 22) u26 26),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z5803 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R Z7037 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4703 u62 62),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1967,(R Z5415 u62 62),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z5960,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3707,(R (R Z7291 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z971,Z4747,Z971,Z971⟩,⟨(R Z2021 u47 47),(R Z5450 u22 22),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2772,(R Z6108 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z237 65),(R Z4044 u62 62),(R Z7607 u31 31),(R u65 Z237 65)⟩,⟨(R Z1143 u94 94),Z4876,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2203,(R (R Z5616 u26 26) u32 32),Z2203,Z2203⟩,⟨Z2893,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z384,(R (R Z4364 u22 22) u62 62),Z384,Z384⟩,⟨(R Z1381 u31 31),Z4996,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2327 109),(R (R Z5754 u32 32) u100 100),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6868 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z579,(R (R Z4583 u32 32) u62 62),Z579,Z579⟩,⟨Z1782,(R Z5353 u32 32),Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z5827,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7099 u31 31),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z997,(R (R Z4800 u22 22) u26 26),Z997,Z997⟩,⟨Z2053,(R (R Z5476 u22 22) u100 100),Z2053,Z2053⟩,⟨Z2795,(R (R Z6232 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z292,Z4100,Z7670,Z292⟩,⟨(R (R u23 Z1172 23) u31 31),(R Z4892 u62 62),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨(R u107 Z2228 107),(R Z5638 u26 26),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2976,(R (R Z6708 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z400,(R Z4460 u26 26),Z400,Z400⟩,⟨Z1412,(R Z5024 u100 100),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5770 u32 32),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6920 u16 16),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4626,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1856,(R Z5381 u32 32),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z5844,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z130 65)⟩,⟨Z1021,(R Z4833 u26 26),Z1021,Z1021⟩,⟨Z2069,(R Z5493 u22 22),Z2069,Z2069⟩,⟨(R Z2837 u87 87),Z6332,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R Z4263 u26 26),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u23 (R u15 Z317 15) 23)⟩,⟨Z1246,Z4946,Z1246,Z1246⟩,⟨(R u43 Z2246 43),(R Z5664 u32 32),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2996,Z6745,Z2996,Z2996⟩⟩,⟨⟨(R u14 Z472 14),Z4500,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5045 u62 62),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u49 Z2499 49),(R (R Z5786 u32 32) u62 62),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3262 u128 128),(R Z6996 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z825 u78 78) u79 79),Z4676,(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨(R u109 Z1931 109),Z5402,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u100 100),Z5863,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3654,Z7210,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z188,Z4002,(R Z7526 u92 92),Z188⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4860 u32 32),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2101 u100 100),(R (R Z5588 u26 26) u32 32),(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨(R Z2865 u64 64),Z6440,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z360,(R (R Z4329 u22 22) u32 32),(R (R Z7836 u64 64) u128 128),Z360⟩,⟨Z1304,(R (R Z4964 u22 22) u62 62),Z1304,Z1304⟩,⟨(R u45 Z2306 45),Z5693,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),Z6800,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4566 u32 32),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5319 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5807 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,(R (R Z7052 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨Z920,Z4712,Z920,Z920⟩,⟨Z1981,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z5984,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3715,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7315 u16 16),(R u65 Z19 65)⟩,⟨Z926,(R Z4732 u62 62),Z926,Z926⟩,⟨Z1991,(R (R Z5438 u22 22) u26 26),Z1991,Z1991⟩,⟨Z2737,Z6020,Z2737,Z2737⟩⟩,⟨⟨(R Z193 u100 100),Z4020,Z7546,(R Z193 u100 100)⟩,⟨Z1122,(R Z4865 u32 32),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5595 u26 26),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z6464 u31 31),Z2872,Z2872⟩⟩,⟨⟨Z372,(R (R Z4336 u22 22) u100 100),Z372,Z372⟩,⟨Z1343,(R Z4984 u26 26),Z1343,Z1343⟩,⟨(R u109 Z2314 109),Z5698,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R Z6821 u31 31),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z528 43),(R Z4572 u32 32),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1744,(R (R Z5325 u22 22) u62 62),Z1744,Z1744⟩,⟨(R u49 Z2526 49),(R Z5813 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3412,(R Z7057 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R (R Z7358 u16 16) u92 92),(R u1 Z37 1)⟩,⟨(R Z985 u87 87),(R Z4786 u26 26),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2038,(R (R Z5465 u22 22) u32 32),Z2038,Z2038⟩,⟨Z2777,(R Z6129 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z256 14),(R Z4064 u22 22),Z7624,(R u14 Z256 14)⟩,⟨(R u23 Z1151 23),(R Z4881 u62 62),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2213 43),(R (R (R Z5623 u26 26) u62 62) u100 100),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z6640,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,(R (R Z4432 u26 26) u32 32),Z389,Z389⟩,⟨(R Z1386 u31 31),Z5001,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z5759 u32 32) u62 62) u100 100),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6885 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4596 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1827 107),Z5360,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z5832,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R (R Z7117 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7405,(R u65 Z70 65)⟩,⟨Z1002,(R Z4807 u22 22),Z1002,Z1002⟩,⟨Z2058,(R Z5481 u22 22),Z2058,Z2058⟩,⟨(R u23 Z2807 23),(R (R Z6256 u16 16) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4113 u62 62),(R Z7706 u31 31),(R Z298 u78 78)⟩,⟨(R u23 Z1211 23),Z4897,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2234 107),(R Z5643 u26 26),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2984,(R Z6721 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z405,(R Z4476 u32 32),Z405,Z405⟩,⟨(R (R Z1434 u26 26) u32 32),Z5033,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5775 u32 32),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6941,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z691 14) 30),(R Z4642 u62 62),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1863,(R Z5386 u100 100),Z1863,Z1863⟩,⟨Z2646,(R Z5850 u62 62),Z2646,Z2646⟩,⟨Z3585,(R Z7174 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R (R Z7482 u64 64) u128 128),Z159⟩,⟨Z1031,(R Z4839 u32 32),Z1031,Z1031⟩,⟨Z2084,(R Z5498 u22 22),Z2084,Z2084⟩,⟨Z2843,(R Z6364 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4284,(R Z7803 u31 31),(R (R Z347 u79 79) u87 87)⟩,⟨(R Z1251 u87 87),Z4951,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2251 43),(R Z5669 u32 32),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3007 43),Z6758,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z495,(R (R Z4554 u32 32) u100 100),Z495,Z495⟩,⟨(R (R Z1672 u92 92) u94 94),Z5050,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2508 113),(R Z5791 u100 100),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z7016,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4690,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,Z5408,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R Z5868 u62 62),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3674,Z7235,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7326 u16 16),(R u65 Z23 65)⟩,⟨Z933,Z4739,Z933,Z933⟩,⟨Z1995,(R (R Z5442 u22 22) u26 26),Z1995,Z1995⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z6040 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4030,Z7572,(R u65 Z221 65)⟩,⟨Z1128,(R Z4869 u100 100),Z1128,Z1128⟩,⟨Z2175,(R (R Z5609 u26 26) u32 32),Z2175,Z2175⟩,⟨Z2879,(R (R Z6490 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z377 u16 16),(R Z4348 u22 22),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4988 u26 26),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2319 109),Z5702,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3077 u64 64),(R (R Z6840 u31 31) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4576 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R (R Z5343 u26 26) u100 100),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z5817,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,(R Z7063 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R Z7378 u16 16),(R u1 Z42 1)⟩,⟨Z990,Z4792,Z990,Z990⟩,⟨Z2046,(R (R Z5469 u22 22) u32 32),Z2046,Z2046⟩,⟨Z2781,Z6148,Z2781,Z2781⟩⟩,⟨⟨(R Z270 u22 22),(R Z4081 u32 32),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z270 u22 22)⟩,⟨(R u23 Z1158 23),Z4885,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2218 43),(R Z5629 u26 26),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2946,(R (R Z6669 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z393,(R Z4444 u26 26),Z393,Z393⟩,⟨Z1403,(R Z5015 u32 32),Z1403,Z1403⟩,⟨(R u109 Z2356 109),(R Z5763 u32 32),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),Z6895,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z602,(R Z4608 u100 100),Z602,Z602⟩,⟨Z1838,(R Z5374 u32 32),Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R Z5837 u62 62),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,(R Z7145 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R Z7424 u92 92),(R u65 Z116 65)⟩,⟨Z1006,(R (R Z4811 u22 22) u62 62),Z1006,Z1006⟩,⟨Z2062,(R Z5485 u22 22),Z2062,Z2062⟩,⟨Z2819,(R Z6284 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z304,Z4117,Z7718,Z304⟩,⟨Z1239,(R Z4901 u62 62),Z1239,Z1239⟩,⟨(R u107 Z2239 107),(R Z5647 u26 26),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2988,(R Z6732 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z437 65),Z4490,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5037,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨Z2476,(R Z5779 u32 32),Z2476,Z2476⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z6958 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4652,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u45 Z1899 45),Z5392,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2661,Z5856,Z2661,Z2661⟩,⟨Z3613,(R Z7183 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z172,Z3976,Z7507,Z172⟩,⟨Z1038,Z4843,Z1038,Z1038⟩,⟨Z2091,(R Z5502 u22 22),Z2091,Z2091⟩,⟨Z2850,(R (R Z6400 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4304,(R (R (R Z7814 u31 31) u64 64) u128 128),(R (R Z351 u79 79) u87 87)⟩,⟨(R u29 Z1266 29),(R (R Z4957 u22 22) u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2272 107),(R (R Z5678 u62 62) u100 100),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3031 107),(R Z6773 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z505,(R Z4558 u32 32),Z505,Z505⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5054 u62 62),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2512 113),(R Z5797 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R (R Z7026 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4700,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1964,Z5412,Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R Z5872 u62 62),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3684,(R (R (R Z7271 u31 31) u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7337 u16 16),(R u65 Z27 65)⟩,⟨(R u23 Z953 23),Z4744,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z2017 u47 47),(R Z5447 u22 22),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2769,Z6084,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z231 65),Z4038,(R (R Z7589 u31 31) u92 92),(R u65 Z231 65)⟩,⟨Z1137,(R Z4873 u100 100),Z1137,Z1137⟩,⟨Z2198,(R (R Z5613 u26 26) u32 32),Z2198,Z2198⟩,⟨(R Z2890 u128 128),(R Z6556 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z381,(R Z4357 u22 22),Z381,Z381⟩,⟨Z1362,(R Z4993 u100 100),Z1362,Z1362⟩,⟨(R u109 Z2323 109),Z5706,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6858 u31 31),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4580 u32 32),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1779 u100 100),(R Z5349 u26 26),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2550 113),Z5824,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R (R Z7081 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7389 u16 16),(R u65 Z62 65)⟩,⟨Z994,Z4796,Z994,Z994⟩,⟨Z2050,(R (R Z5473 u22 22) u100 100),Z2050,Z2050⟩,⟨Z2790,Z6184,Z2790,Z2790⟩⟩,⟨⟨Z285,(R Z4088 u100 100),(R Z7664 u31 31),Z285⟩,⟨(R u23 Z1167 23),Z4889,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5634 u26 26),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z6688 u64 64) u128 128),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z397,(R Z4454 u26 26),Z397,Z397⟩,⟨(R Z1409 u92 92),(R (R Z5019 u32 32) u62 62),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2361 109),(R Z5767 u32 32),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3201,Z6905,Z3201,Z3201⟩⟩,⟨⟨(R Z612 u92 92),(R Z4618 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1849,(R Z5378 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z5841 u62 62),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3546,(R (R (R Z7151 u31 31) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R Z7443 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1016,(R (R Z4829 u26 26) u100 100),Z1016,Z1016⟩,⟨Z2066,(R Z5490 u22 22),Z2066,Z2066⟩,⟨Z2834,Z6296,Z2834,Z2834⟩⟩,⟨⟨(R u23 Z310 23),(R Z4256 u22 22),(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),(R u23 Z310 23)⟩,⟨Z1243,(R Z4939 u26 26),Z1243,Z1243⟩,⟨(R u43 Z2243 43),(R Z5651 u26 26),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2992,Z6737,Z2992,Z2992⟩⟩,⟨⟨Z455,Z4497,Z455,Z455⟩,⟨Z1605,Z5042,Z1605,Z1605⟩,⟨(R Z2484 u128 128),(R Z5783 u32 32),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3258 u128 128),Z6977,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z822,(R Z4668 u62 62),Z822,Z822⟩,⟨(R u109 Z1924 109),Z5398,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,(R Z5860 u62 62),Z2672,Z2672⟩,⟨Z3641,Z7203,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z179,(R Z3992 u22 22),Z7517,Z179⟩,⟨Z1042,(R Z4847 u62 62),Z1042,Z1042⟩,⟨(R Z2098 u100 100),(R (R Z5506 u22 22) u62 62),(R Z2098 u100 100),(R Z2098 u100 100)⟩,⟨(R Z2862 u64 64),Z6424,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z356,(R (R Z4318 u22 22) u26 26),(R (R Z7826 u64 64) u128 128),Z356⟩,⟨Z1290,(R Z4961 u22 22),Z1290,Z1290⟩,⟨(R Z2294 u100 100),(R Z5685 u62 62),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u107 Z3041 107),(R (R Z6792 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4562 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5315 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5804 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,Z7041,Z3375,Z3375⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4704 u62 62),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1969,Z5416,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z5972,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,(R Z7293 u16 16),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R Z7348 u16 16),(R u65 Z31 65)⟩,⟨Z972,Z4748,Z972,Z972⟩,⟨(R Z2022 u47 47),(R Z5451 u22 22),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2773,Z6112,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R Z7609 u31 31),(R u65 Z239 65)⟩,⟨(R Z1145 u94 94),Z4877,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2204,(R (R Z5619 u26 26) u100 100),Z2204,Z2204⟩,⟨(R u49 Z2895 49),(R Z6610 u31 31),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z385,(R Z4366 u22 22),Z385,Z385⟩,⟨(R Z1382 u31 31),Z4997,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2328 109),(R (R Z5755 u32 32) u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,Z6869,Z3105,Z3105⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4584 u32 32) u62 62),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1784,(R Z5354 u100 100),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z5828,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,Z7101,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z998,(R Z4801 u22 22),Z998,Z998⟩,⟨Z2054,(R (R Z5477 u22 22) u100 100),Z2054,Z2054⟩,⟨(R u23 Z2796 23),(R Z6240 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z294 u78 78),Z4102,(R (R Z7672 u64 64) u128 128),(R Z294 u78 78)⟩,⟨(R (R u23 Z1173 23) u31 31),Z4893,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R u107 Z2229 107),(R Z5639 u26 26),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2978,Z6713,Z2978,Z2978⟩⟩,⟨⟨Z401,(R (R Z4462 u26 26) u62 62),Z401,Z401⟩,⟨Z1421,(R (R Z5027 u62 62) u100 100),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5771 u32 32),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6925 u16 16),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4628,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1858,(R Z5382 u100 100),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z5845 u62 62),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,Z7160,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3882,(R Z7463 u31 31),Z139⟩,⟨Z1022,(R Z4834 u26 26),Z1022,Z1022⟩,⟨Z2077,(R Z5494 u22 22),Z2077,Z2077⟩,⟨(R Z2838 u87 87),Z6340,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u15 Z318 15),Z4268,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u15 Z318 15)⟩,⟨Z1247,Z4947,Z1247,Z1247⟩,⟨(R u43 Z2247 43),(R Z5665 u32 32),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2997,(R (R Z6747 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z477 14),Z4504,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5046,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u49 Z2503 49),(R Z5787 u32 32),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3263,(R (R (R Z7000 u64 64) u92 92) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z4680,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1939,Z5403,Z1939,Z1939⟩,⟨(R Z2678 u100 100),(R Z5864 u62 62),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3656,Z7211,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4004,(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z189 u100 100)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4861 u32 32),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5590 u26 26),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),Z6444,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z363,(R (R Z4330 u22 22) u32 32),(R (R Z7841 u64 64) u128 128),Z363⟩,⟨(R Z1305 u93 93),(R Z4965 u22 22),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2307 45),Z5694,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3047,Z6801,Z3047,Z3047⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4568 u32 32),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5321 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5808 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z7053 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z921,(R Z4716 u62 62),Z921,Z921⟩,⟨Z1982,(R (R (R Z5434 u22 22) u26 26) u100 100),Z1982,Z1982⟩,⟨(R u113 Z2725 113),(R Z5992 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3716,(R Z7308 u16 16),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7317 u16 16),(R u65 Z20 65)⟩,⟨Z927,Z4735,Z927,Z927⟩,⟨Z1992,(R (R Z5439 u22 22) u26 26),Z1992,Z1992⟩,⟨Z2746,(R (R Z6025 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z194,Z4026,Z7552,Z194⟩,⟨Z1124,(R (R Z4866 u32 32) u62 62),Z1124,Z1124⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5596 u26 26) u62 62),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,Z6472,Z2873,Z2873⟩⟩,⟨⟨(R Z374 u16 16),(R Z4340 u22 22),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1353,(R Z4985 u26 26),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5699,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),Z6823,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4573 u32 32),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1745,(R Z5326 u22 22),Z1745,Z1745⟩,⟨(R u49 Z2527 49),(R (R Z5814 u62 62) u100 100),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R (R Z7058 u16 16) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u1 Z38 1)⟩,⟨Z986,Z4787,Z986,Z986⟩,⟨Z2041,(R (R Z5466 u22 22) u32 32),Z2041,Z2041⟩,⟨Z2778,(R Z6132 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z258 14),(R Z4070 u26 26),(R (R Z7642 u64 64) u128 128),(R u14 Z258 14)⟩,⟨(R u23 Z1152 23),Z4882,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2214 43),(R (R Z5624 u26 26) u100 100),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),Z6656,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z390,(R (R Z4436 u26 26) u100 100),Z390,Z390⟩,⟨Z1397,(R (R Z5012 u32 32) u100 100),Z1397,Z1397⟩,⟨(R u45 Z2334 45),(R (R Z5760 u32 32) u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3134 109),Z6887,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z592,(R Z4598 u100 100),Z592,Z592⟩,⟨(R u107 Z1828 107),(R Z5361 u62 62),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R Z5833 u62 62),Z2574,Z2574⟩,⟨Z3467,Z7125,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7406,(R u65 Z71 65)⟩,⟨Z1003,(R Z4808 u22 22),Z1003,Z1003⟩,⟨Z2059,(R Z5482 u22 22),Z2059,Z2059⟩,⟨Z2815,(R Z6273 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z299 u78 78),(R Z4114 u62 62),(R Z7707 u31 31),(R Z299 u78 78)⟩,⟨Z1220,Z4898,Z1220,Z1220⟩,⟨(R u107 Z2236 107),(R Z5644 u26 26),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2985,Z6725,Z2985,Z2985⟩⟩,⟨⟨Z406,(R Z4480 u100 100),Z406,Z406⟩,⟨(R (R Z1435 u26 26) u32 32),(R Z5034 u62 62),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5776 u32 32),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z6949 u92 92),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4644 u62 62),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1890,(R Z5387 u100 100),Z1890,Z1890⟩,⟨Z2647,Z5853,Z2647,Z2647⟩,⟨Z3586,(R Z7177 u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z160,(R Z3934 u32 32),(R Z7493 u31 31),Z160⟩,⟨Z1034,(R Z4840 u100 100),Z1034,Z1034⟩,⟨Z2085,(R Z5499 u22 22),Z2085,Z2085⟩,⟨Z2844,(R Z6372 u31 31),Z2844,Z2844⟩⟩,⟨⟨(R Z348 u79 79),Z4292,(R Z7805 u31 31),(R Z348 u79 79)⟩,⟨(R Z1252 u87 87),(R (R Z4953 u22 22) u26 26),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2252 43),(R (R Z5670 u32 32) u62 62),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3009 43),(R (R Z6763 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z499,(R (R Z4555 u32 32) u100 100),Z499,Z499⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5051,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z5792 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,Z7017,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4692,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1956,Z5409,Z1956,Z1956⟩,⟨(R u49 Z2687 49),(R Z5869 u62 62),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3675,(R (R Z7237 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7327 u16 16),(R u65 Z24 65)⟩,⟨Z934,(R Z4741 u32 32),Z934,Z934⟩,⟨Z1996,(R (R Z5444 u22 22) u32 32),Z1996,Z1996⟩,⟨Z2762,Z6048,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z225 65),Z4031,(R (R Z7577 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1131,(R Z4870 u100 100),Z1131,Z1131⟩,⟨Z2176,(R (R Z5610 u26 26) u32 32),Z2176,Z2176⟩,⟨Z2885,(R (R Z6492 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z378 u16 16),(R Z4350 u22 22),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),(R (R Z4989 u26 26) u62 62),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2320 109),(R Z5703 u62 62),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,(R Z6843 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z548 107),(R Z4577 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1774,(R Z5344 u26 26),Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z5818,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R Z7065 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z991,Z4793,Z991,Z991⟩,⟨Z2047,(R (R Z5470 u22 22) u32 32),Z2047,Z2047⟩,⟨Z2782,Z6152,Z2782,Z2782⟩⟩,⟨⟨Z276,(R Z4082 u32 32),(R Z7661 u31 31),Z276⟩,⟨(R u23 Z1160 23),Z4886,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2222 43),(R (R Z5630 u26 26) u62 62),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,(R (R Z6672 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z394,(R Z4446 u26 26),Z394,Z394⟩,⟨Z1404,(R Z5016 u32 32),Z1404,Z1404⟩,⟨(R u109 Z2357 109),(R Z5764 u32 32),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3145 109),Z6898,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z604,(R Z4612 u100 100),Z604,Z604⟩,⟨Z1841,(R Z5375 u32 32),Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z5838,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R Z7146 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,Z7429,(R u65 Z117 65)⟩,⟨Z1007,(R Z4812 u22 22),Z1007,Z1007⟩,⟨Z2063,(R (R Z5486 u22 22) u62 62),Z2063,Z2063⟩,⟨Z2821,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z307,Z4119,(R (R Z7722 u64 64) u128 128),Z307⟩,⟨Z1240,Z4902,Z1240,Z1240⟩,⟨(R u107 Z2240 107),(R (R Z5648 u26 26) u62 62),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2989,Z6734,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z5039,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨Z2479,(R Z5780 u32 32),Z2479,Z2479⟩,⟨Z3250,(R (R Z6970 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z4656,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u45 Z1905 45),Z5393,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2663,Z5857,Z2663,Z2663⟩,⟨Z3620,(R Z7185 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,Z3986,Z7509,Z173⟩,⟨(R Z1039 u92 92),Z4844,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2095,(R Z5503 u22 22),Z2095,Z2095⟩,⟨Z2852,Z6404,Z2852,Z2852⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4306 u62 62),(R (R (R Z7816 u31 31) u64 64) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1278 u26 26),(R Z4958 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2274 107),Z5681,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),(R Z6774 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4559 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5055,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2513 113),(R Z5798 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R Z7030 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4701 u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1965,(R Z5413 u62 62),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3686,Z7278,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7338 u16 16),(R u65 Z28 65)⟩,⟨(R u23 Z954 23),Z4745,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z2018 u47 47),(R Z5448 u22 22),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2770,Z6092,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z4874 u62 62) u100 100),Z1140,Z1140⟩,⟨Z2201,(R (R Z5614 u26 26) u32 32),Z2201,Z2201⟩,⟨(R Z2891 u128 128),(R Z6560 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z382,(R Z4360 u22 22),Z382,Z382⟩,⟨Z1364,Z4994,Z1364,Z1364⟩,⟨(R u109 Z2325 109),(R Z5707 u62 62),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z6862 u31 31) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z565,(R (R Z4581 u32 32) u62 62),Z565,Z565⟩,⟨(R Z1780 u100 100),(R (R Z5350 u26 26) u62 62),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2551 113),Z5825,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z7089,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7390 u16 16),(R u65 Z63 65)⟩,⟨Z995,(R Z4797 u62 62),Z995,Z995⟩,⟨Z2051,(R (R Z5474 u22 22) u100 100),Z2051,Z2051⟩,⟨Z2793,Z6188,Z2793,Z2793⟩⟩,⟨⟨Z286,Z4092,(R (R (R Z7666 u31 31) u64 64) u128 128),Z286⟩,⟨(R (R u23 Z1169 23) u31 31),Z4890,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨(R u107 Z2226 107),(R (R Z5636 u26 26) u62 62),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2973,Z6692,Z2973,Z2973⟩⟩,⟨⟨Z398,(R Z4456 u26 26),Z398,Z398⟩,⟨(R Z1410 u92 92),(R Z5020 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2363 109),(R Z5768 u32 32),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z6911,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z613,(R Z4620 u100 100),Z613,Z613⟩,⟨Z1850,(R Z5379 u32 32),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z5842,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3547,Z7152,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R Z7445 u31 31) u92 92),(R u65 Z127 65)⟩,⟨Z1018,(R Z4831 u26 26),Z1018,Z1018⟩,⟨Z2067,(R Z5491 u22 22),Z2067,Z2067⟩,⟨(R Z2835 u87 87),Z6304,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R Z4261 u26 26),(R Z7748 u92 92),(R u23 (R u15 Z314 15) 23)⟩,⟨Z1244,(R Z4942 u32 32),Z1244,Z1244⟩,⟨(R u43 Z2244 43),(R (R Z5652 u26 26) u62 62),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2993,(R Z6738 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5043,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z5784 u32 32) u62 62),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z6981 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z823,Z4672,Z823,Z823⟩,⟨(R u109 Z1925 109),Z5399,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2675 u100 100),Z5861,(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3652,(R Z7205 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z181,(R Z3998 u26 26),(R (R Z7521 u64 64) u128 128),Z181⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4848,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2099,(R Z5507 u22 22),Z2099,Z2099⟩,⟨Z2863,Z6428,Z2863,Z2863⟩⟩,⟨⟨Z357,(R (R Z4320 u22 22) u26 26),(R (R Z7831 u64 64) u128 128),Z357⟩,⟨(R Z1301 u93 93),(R Z4962 u22 22),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 Z2299 45),Z5687,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3042 107),Z6794,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4563 u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5317 u22 22) u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5805 u62 62) u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩,⟨⟨(R Z906 u22 22),Z4706,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1976,(R Z5417 u62 62),Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z5976,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3710,(R (R Z7297 u16 16) u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3765,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z982,(R Z4749 u62 62),Z982,Z982⟩,⟨Z2025,(R (R Z5452 u22 22) u62 62),Z2025,Z2025⟩,⟨Z2774,Z6116,Z2774,Z2774⟩⟩,⟨⟨Z244,Z4048,(R (R (R Z7611 u31 31) u64 64) u128 128),Z244⟩,⟨(R Z1146 u94 94),Z4878,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2205,(R (R Z5620 u26 26) u100 100),Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R Z6620 u31 31),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z386,(R Z4368 u22 22),Z386,Z386⟩,⟨(R Z1383 u31 31),Z4998,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2329,(R (R Z5756 u32 32) u100 100),Z2329,Z2329⟩,⟨(R u45 Z3117 45),(R (R Z6873 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4586 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1789 43),Z5357,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z5829,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7104,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z999,(R (R Z4803 u22 22) u32 32),Z999,Z999⟩,⟨Z2055,(R (R Z5478 u22 22) u100 100),Z2055,Z2055⟩,⟨(R u23 Z2797 23),(R Z6244 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z295 u78 78),Z4104,(R (R Z7677 u64 64) u128 128),(R Z295 u78 78)⟩,⟨Z1201,Z4894,Z1201,Z1201⟩,⟨(R u107 Z2230 107),(R Z5640 u26 26),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2979,Z6714,Z2979,Z2979⟩⟩,⟨⟨Z402,(R (R Z4464 u26 26) u62 62),Z402,Z402⟩,⟨Z1422,(R Z5028 u100 100),Z1422,Z1422⟩,⟨Z2435,(R (R Z5772 u32 32) u62 62),Z2435,Z2435⟩,⟨(R Z3209 u94 94),(R Z6926 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z617 u92 92),Z4632,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1859,(R Z5383 u100 100),Z1859,Z1859⟩,⟨Z2628,Z5846,Z2628,Z2628⟩,⟨Z3578,(R (R Z7162 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R (R (R Z7467 u31 31) u64 64) u128 128),Z141⟩,⟨Z1025,(R Z4835 u26 26),Z1025,Z1025⟩,⟨Z2078,(R Z5495 u22 22),Z2078,Z2078⟩,⟨(R Z2839 u87 87),(R (R Z6348 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R Z4274 u32 32),(R Z7797 u31 31),(R u23 (R u15 Z320 15) 23)⟩,⟨(R Z1248 u87 87),Z4948,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2248 43),(R Z5666 u32 32),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,Z6750,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u26 26),(R Z4508 u62 62),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5047,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u49 Z2505 49),(R (R Z5788 u32 32) u62 62),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R Z7010 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z4684,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1943,Z5404,Z1943,Z1943⟩,⟨(R Z2679 u100 100),Z5865,(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3670,Z7212,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4010 u32 32),(R Z7540 u31 31),(R Z190 u100 100)⟩,⟨(R Z1091 u87 87),(R Z4862 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5592 u26 26),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R (R Z6448 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z365,(R (R Z4331 u22 22) u32 32),(R (R Z7847 u64 64) u128 128),Z365⟩,⟨(R Z1306 u93 93),(R Z4979 u26 26),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2309 45),Z5695,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R (R Z6805 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z521 43),(R Z4569 u32 32),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1731,(R Z5322 u22 22),Z1731,Z1731⟩,⟨Z2522,(R (R Z5809 u62 62) u100 100),Z2522,Z2522⟩,⟨Z3399,(R Z7054 u16 16),Z3399,Z3399⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨Z1988,(R (R Z5435 u22 22) u26 26),Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z6008,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3719,(R Z7309 u16 16),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z931,(R Z4736 u22 22),Z931,Z931⟩,⟨Z1993,(R (R Z5440 u22 22) u26 26),Z1993,Z1993⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R Z6028 u64 64) u128 128),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4028,(R (R Z7556 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1125,(R Z4867 u32 32),Z1125,Z1125⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5597 u26 26),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,Z6476,Z2876,Z2876⟩⟩,⟨⟨(R Z375 u16 16),(R Z4344 u22 22),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4986 u26 26),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2316 109),(R Z5700 u62 62),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),Z6824,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4574 u32 32),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1746,(R Z5340 u26 26),Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R Z5815 u100 100),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R (R Z7060 u16 16) u31 31),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z988 u87 87),(R Z4789 u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2043,(R (R Z5467 u22 22) u32 32),Z2043,Z2043⟩,⟨Z2779,(R Z6137 u31 31),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z262 14),(R Z4072 u26 26),(R (R Z7644 u31 31) u92 92),(R u14 Z262 14)⟩,⟨(R u23 Z1154 23),Z4883,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2216 43),(R Z5626 u26 26),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),Z6660,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z391,(R Z4438 u26 26),Z391,Z391⟩,⟨Z1398,(R Z5013 u32 32),Z1398,Z1398⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5761 u32 32),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3137 109),Z6889,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z593,(R Z4600 u100 100),Z593,Z593⟩,⟨(R u107 Z1830 107),Z5362,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,Z5834,Z2575,Z2575⟩,⟨Z3489,(R (R Z7127 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R (R Z7410 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1004,(R Z4809 u22 22),Z1004,Z1004⟩,⟨Z2060,(R Z5483 u22 22),Z2060,Z2060⟩,⟨Z2816,(R Z6274 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z300,(R Z4115 u62 62),(R Z7708 u31 31),Z300⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z4899 u62 62),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u107 Z2237 107),(R (R Z5645 u26 26) u62 62),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,Z6726,Z2986,Z2986⟩⟩,⟨⟨(R Z429 u13 13),Z4484,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1436 u26 26) u32 32),Z5035,(R (R Z1436 u26 26) u32 32),(R (R Z1436 u26 26) u32 32)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z5777 u32 32) u62 62),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6954,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4648,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u45 Z1892 45),(R (R Z5388 u62 62) u100 100),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,Z5854,Z2648,Z2648⟩,⟨Z3587,(R (R Z7178 u16 16) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z161,(R Z3966 u62 62),(R Z7502 u92 92),Z161⟩,⟨(R Z1036 u92 92),Z4841,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2089,(R Z5500 u22 22),Z2089,Z2089⟩,⟨Z2846,Z6380,Z2846,Z2846⟩⟩,⟨⟨(R Z349 u87 87),Z4296,(R (R (R Z7807 u31 31) u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1253,(R Z4954 u22 22),Z1253,Z1253⟩,⟨(R u107 Z2269 107),(R Z5671 u32 32),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),(R Z6767 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z500,(R (R Z4556 u32 32) u100 100),Z500,Z500⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5052 u62 62),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z5795 u100 100),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,(R (R Z7021 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4696,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1959,(R Z5410 u62 62),Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z5870,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3680,(R (R Z7247 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z936,(R Z4742 u100 100),Z936,Z936⟩,⟨Z2006,(R (R Z5445 u22 22) u100 100),Z2006,Z2006⟩,⟨Z2764,(R Z6064 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z4032,(R Z7580 u31 31),(R u65 Z226 65)⟩,⟨Z1133,(R Z4871 u100 100),Z1133,Z1133⟩,⟨Z2177,(R (R Z5611 u26 26) u32 32),Z2177,Z2177⟩,⟨(R Z2888 u128 128),(R Z6548 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4352 u22 22),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4990 u26 26),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),Z5704,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4578 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1775,(R Z5347 u26 26),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z5819,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R Z7066 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7383 u16 16),(R u1 Z44 1)⟩,⟨Z992,Z4794,Z992,Z992⟩,⟨Z2048,(R (R (R Z5471 u22 22) u32 32) u62 62),Z2048,Z2048⟩,⟨Z2783,Z6160,Z2783,Z2783⟩⟩,⟨⟨Z277,(R Z4083 u32 32),(R Z7662 u31 31),Z277⟩,⟨(R u23 Z1161 23),(R Z4887 u62 62),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2223 43),(R Z5631 u26 26),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2960,Z6676,Z2960,Z2960⟩⟩,⟨⟨Z395,(R Z4448 u26 26),Z395,Z395⟩,⟨(R Z1407 u92 92),(R Z5017 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2358 109),(R Z5765 u32 32),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3153 u93 93),(R (R Z6900 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z606,(R (R Z4614 u62 62) u100 100),Z606,Z606⟩,⟨Z1844,(R Z5376 u32 32),Z1844,Z1844⟩,⟨(R u113 Z2604 113),Z5839,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,(R Z7147 u31 31),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R (R Z7433 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1008,(R Z4826 u26 26),Z1008,Z1008⟩,⟨Z2064,(R Z5487 u22 22),Z2064,Z2064⟩,⟨Z2827,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4120,(R (R Z7726 u64 64) u128 128),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1241,(R Z4903 u62 62),Z1241,Z1241⟩,⟨(R u107 Z2241 107),(R Z5649 u26 26),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2990,Z6735,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z5040 u62 62),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R Z2482 u128 128),(R (R Z5781 u32 32) u62 62),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3252,(R Z6972 u92 92),Z3252,Z3252⟩⟩,⟨⟨Z820,Z4664,Z820,Z820⟩,⟨Z1913,(R Z5395 u62 62),Z1913,Z1913⟩,⟨Z2665,(R Z5858 u62 62),Z2665,Z2665⟩,⟨Z3632,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z175,Z3988,(R (R Z7511 u64 64) u128 128),Z175⟩,⟨(R Z1040 u92 92),Z4845,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2096 u100 100),(R (R Z5504 u22 22) u62 62),(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨Z2856,(R Z6412 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z353,(R Z4308 u62 62),Z7818,Z353⟩,⟨Z1283,(R Z4959 u22 22),Z1283,Z1283⟩,⟨(R u107 Z2275 107),Z5682,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4560 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1678,(R Z5056 u62 62),Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R Z5802 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,(R (R Z7036 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z883,(R Z4702 u62 62),Z883,Z883⟩,⟨Z1966,Z5414,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z5956,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3688,(R (R Z7286 u64 64) u128 128),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7340 u16 16),(R u65 Z29 65)⟩,⟨Z970,Z4746,Z970,Z970⟩,⟨(R Z2020 u47 47),(R Z5449 u22 22),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2771,(R (R Z6100 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u62 62),(R Z7606 u31 31),(R u65 Z233 65)⟩,⟨(R Z1142 u94 94),(R Z4875 u100 100),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2202,(R (R (R Z5615 u26 26) u32 32) u62 62),Z2202,Z2202⟩,⟨(R Z2892 u128 128),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z383,(R (R Z4362 u22 22) u62 62),Z383,Z383⟩,⟨Z1369,Z4995,Z1369,Z1369⟩,⟨(R u109 Z2326 109),(R (R Z5753 u32 32) u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6863,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4582 u32 32) u62 62),Z573,Z573⟩,⟨(R Z1781 u100 100),(R Z5351 u26 26),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2552 113),(R Z5826 u62 62),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z7092,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z996,Z4798,Z996,Z996⟩,⟨Z2052,(R (R Z5475 u22 22) u100 100),Z2052,Z2052⟩,⟨(R u23 Z2794 23),Z6220,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z289,Z4096,Z7667,Z289⟩,⟨(R (R u23 Z1170 23) u31 31),Z4891,(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨(R u107 Z2227 107),(R Z5637 u26 26),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2975,Z6696,Z2975,Z2975⟩⟩,⟨⟨Z399,(R Z4458 u26 26),Z399,Z399⟩,⟨(R Z1411 u92 92),(R Z5023 u100 100),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5769 u32 32),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4624,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1853,(R (R Z5380 u32 32) u62 62),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z5843,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3560,Z7155,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7448 u92 92),(R u65 Z128 65)⟩,⟨Z1019,(R Z4832 u26 26),Z1019,Z1019⟩,⟨Z2068,(R (R Z5492 u22 22) u62 62),Z2068,Z2068⟩,⟨(R Z2836 u87 87),(R Z6312 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4262 u26 26),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u15 Z315 15)⟩,⟨Z1245,Z4944,Z1245,Z1245⟩,⟨(R u43 Z2245 43),(R (R Z5663 u32 32) u100 100),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2994,Z6742,Z2994,Z2994⟩⟩,⟨⟨(R u14 Z466 14),Z4499,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5044,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2486 u128 128),(R Z5785 u32 32),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3261 u128 128),(R Z6984 u31 31),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z824 u78 78) u79 79),Z4674,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨(R u109 Z1930 109),(R Z5401 u62 62),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,(R Z5862 u62 62),Z2676,Z2676⟩,⟨Z3653,Z7208,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z184,(R Z4000 u26 26),(R (R Z7523 u31 31) u92 92),Z184⟩,⟨(R u29 (R u23 Z1057 23) 29),(R (R Z4859 u32 32) u100 100),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R Z2100 u100 100),(R (R Z5508 u22 22) u62 62),(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨(R Z2864 u64 64),Z6432,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z359,(R Z4324 u22 22),Z7834,Z359⟩,⟨(R Z1302 u93 93),(R Z4963 u22 22),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 Z2300 45),Z5689,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3044 107),(R Z6796 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z512,(R Z4564 u32 32),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5318 u22 22) u100 100),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5806 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,Z7050,Z3392,Z3392⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4708,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1979,(R (R Z5431 u22 22) u26 26),Z1979,Z1979⟩,⟨(R u113 Z2719 113),Z5980,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3712,(R Z7302 u16 16),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3767,(R (R Z7355 u16 16) u92 92),(R u65 Z34 65)⟩,⟨(R Z983 u87 87),Z4750,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2028,(R Z5453 u22 22),Z2028,Z2028⟩,⟨Z2775,Z6120,Z2775,Z2775⟩⟩,⟨⟨Z247,Z4060,Z7618,Z247⟩,⟨(R Z1147 u94 94),Z4879,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2206,(R (R Z5621 u26 26) u100 100),Z2206,Z2206⟩,⟨(R u113 Z2921 113),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z387,(R Z4424 u26 26),Z387,Z387⟩,⟨Z1384,Z4999,Z1384,Z1384⟩,⟨(R u45 Z2330 45),(R (R Z5757 u32 32) u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R (R Z6877 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4588 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1792 43),Z5358,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R Z5830 u62 62),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,Z7112,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,Z7399,(R u65 Z68 65)⟩,⟨Z1000,(R (R Z4804 u22 22) u100 100),Z1000,Z1000⟩,⟨Z2056,(R (R (R Z5479 u22 22) u62 62) u100 100),Z2056,Z2056⟩,⟨Z2801,(R Z6246 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z296,Z4108,Z7679,Z296⟩,⟨(R u23 Z1207 23),Z4895,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2232 107),(R (R Z5641 u26 26) u62 62),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2982,(R Z6715 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z403,(R Z4468 u26 26),Z403,Z403⟩,⟨Z1423,Z5030,Z1423,Z1423⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5773 u32 32),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6927 u16 16),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z4636,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1861,(R Z5384 u100 100),Z1861,Z1861⟩,⟨Z2633,Z5847,Z2633,Z2633⟩,⟨Z3581,Z7164,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z146,Z3884,Z7468,Z146⟩,⟨Z1027,(R (R Z4836 u26 26) u62 62),Z1027,Z1027⟩,⟨Z2079,(R Z5496 u22 22),Z2079,Z2079⟩,⟨Z2840,Z6352,Z2840,Z2840⟩⟩,⟨⟨Z330,(R Z4276 u32 32),(R Z7798 u31 31),Z330⟩,⟨(R Z1249 u87 87),Z4949,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2249 43),(R Z5667 u32 32),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3002 43),(R Z6754 u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z488,Z4512,Z488,Z488⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5048,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2506 113),(R Z5789 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R Z7011 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R Z829 u78 78),(R Z4686 u62 62),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1944,(R Z5406 u62 62),Z1944,Z1944⟩,⟨(R Z2680 u100 100),(R Z5866 u62 62),(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3671,(R (R Z7214 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4012 u32 32),(R Z7543 u31 31),(R Z191 u100 100)⟩,⟨(R Z1093 u93 93),(R Z4863 u32 32),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5593 u26 26),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2869,Z6452,Z2869,Z2869⟩⟩,⟨⟨Z366,(R (R Z4332 u22 22) u32 32),Z366,Z366⟩,⟨Z1341,(R (R Z4981 u26 26) u32 32),Z1341,Z1341⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z5696 u62 62),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3056,Z6812,Z3056,Z3056⟩⟩,⟨⟨(R u43 Z522 43),(R Z4570 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1742,(R Z5323 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z5810 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3403,(R Z7055 u16 16),Z3403,Z3403⟩⟩,⟨⟨Z923,(R Z4724 u62 62),Z923,Z923⟩,⟨Z1989,(R (R Z5436 u22 22) u26 26),Z1989,Z1989⟩,⟨Z2731,Z6012,Z2731,Z2731⟩,⟨Z3722,(R (R Z7310 u16 16) u92 92),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37860 ok37860)
