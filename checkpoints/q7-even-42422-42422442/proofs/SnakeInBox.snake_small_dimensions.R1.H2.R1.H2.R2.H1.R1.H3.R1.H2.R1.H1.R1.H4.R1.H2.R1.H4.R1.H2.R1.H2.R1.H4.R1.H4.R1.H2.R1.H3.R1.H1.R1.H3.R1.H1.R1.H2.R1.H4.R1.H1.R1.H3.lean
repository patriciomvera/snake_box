import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s33650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1098981675520393272) (lf 57349)) (node (lf 1351843) (lf 9298239956233342550032) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 9372026952319524274228) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 7010501413119470108680) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884532266470469812234) (lf 86865713807388) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096333) (lf 1144024264971190336) (lf 7584096333) (lf 7584096333)) (node (lf 62129856946281) (lf 8707691942095406694412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593097067841052678) (lf 116561319460892) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 837768498751226002) (lf 1008919572671741980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1007709) (lf 950352989259120652) (lf 1007709) (lf 1007709)) (node (lf 1908921) (lf 127555966140436) (lf 1908921) (lf 1908921))) (node (node (lf 10330573028832560988180) (lf 1135039060579942512) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139100905971885) (lf 113260972589096) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990891) (lf 122608164323366) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 8560036937906308562980) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3408193) (lf 9003074065242245660740) (lf 1597579)) (node (lf 125906229436549) (lf 756688304577249304) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772262603) (lf 16107044928) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 882808890184990728) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 1144006672784883740) (lf 11611234469) (lf 11611234469)) (node (lf 64327135043605) (lf 1144037459110920256) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 801728704132038670) (lf 7986896947) (lf 7986896947))) (node (node (lf 7600770206283894702214) (lf 13087703092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 6862963501421172195358) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728667) (lf 1004392886386851854) (lf 1728667) (lf 1728667)) (node (lf 16846315707) (lf 765703206855852070) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 1143993478645252112) (lf 1269787) (lf 1269787)) (node (lf 139650796044446) (lf 7822338313941447966760) (lf 139650796044446) (lf 139650796044446)) (node (lf 7852564517) (lf 950360688390766642) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 1062952877159186468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 139648178307096) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 116562057658446) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 103363488415756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624270987) (lf 9663963152) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 13422362652) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038938879508502) (lf 8855446073854818779212) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936101521842143284) (lf 1098981672701820942) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 720655664502898824) (lf 15033172003) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953542169) (lf 139648580960286) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 127557509644308) (lf 15101305037) (lf 15101305037)) (node (lf 16980484317) (lf 1071950180540858410) (lf 16980484317) (lf 16980484317))) (node (node (lf 1279072873654468628) (lf 9297933711458680799248) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681079912863791333380) (lf 9371783753541599313964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 134154580099188) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1062952877293404198) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 8265060162915189489688) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998050958) (lf 927843783054721082) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438324303) (lf 7231862344203410636812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835723) (lf 918841536568459288) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417385) (lf 131948912050204) (lf 1417385) (lf 1417385)) (node (lf 6510288981) (lf 116007603699720) (lf 6510288981) (lf 6510288981)) (node (lf 2023667) (lf 103365099159572) (lf 2023667) (lf 2023667))) (node (node (lf 83418980840616371454885892) (lf 1080971125435793466) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105016045559987) (lf 7600977379558972555294) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101304993) (lf 129756533358700) (lf 15101304993) (lf 15101304993)) (node (lf 9408965512754617893054) (lf 104466222415934) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104910) (lf 900799095143661584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 123157382692916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282128667113555558440) (lf 846754804398145544) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260709) (lf 9003074050948594499626) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 1044939579771912254) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 927825091356753944) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 112162668904506) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960523) (lf 846767998537875464) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167038635) (lf 954849988058529820) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510157841) (lf 1135019264605519936) (lf 6510157841) (lf 6510157841)) (node (lf 1657386792662171752) (lf 882808890453426188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 1080980466318344220) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007643) (lf 950360685840629772) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 1099008059235991572) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349911) (lf 684626312492679184) (lf 101715631349911) (lf 101715631349911)) (node (lf 138551150198956) (lf 138549740404776) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990819) (lf 950360687853895722) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8781415881189735350308) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 7379508360984463310872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772246155) (lf 113263120072776) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1098981672299167752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1080958476085461020) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704738771141) (lf 7600977402648716738632) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 1062937482520002574) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 1144021519816441908) (lf 1140973577) (lf 1140973577)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956932425629850) (lf 116011094360078) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 882796797167697958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959660571) (lf 7600770206279531741200) (lf 3959660571) (lf 3959660571)) (node (lf 21475369022) (lf 7822230229749414133804) (lf 21475369022) (lf 21475369022)) (node (lf 15638241477) (lf 1098994319501459506) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 8707908128071660404772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 900803493190172696) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629901) (lf 139651802185806) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 747685508469276684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 89619861864464) (lf 1155085) (lf 1155085)) (node (lf 1564843) (lf 15033171996) (lf 1564843) (lf 1564843)) (node (lf 2023641) (lf 8855446074954330406990) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 97867272699924) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013756563) (lf 16107044899) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 9371783745845017919518) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353229) (lf 116009483894820) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 855781796473192498) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 102264245534736) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 9298077842039919706156) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1098994320709419076) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8781695105466144456742) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342749833) (lf 9298086838244058185752) (lf 11342749833) (lf 11342749833)) (node (lf 6510207053) (lf 1135009369000771642) (lf 6510207053) (lf 6510207053)) (node (lf 132507192058063) (lf 846767998806310924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 774698310208405636) (lf 1135014318682636312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1974441) (lf 927851479636181020) (lf 1974441) (lf 1974441)) (node (lf 6510288921) (lf 1004396184519131144) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 828755793682972692) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080579607) (lf 113260637044800) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393267) (lf 9371900839435329765406) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 950352990869733412) (lf 876645) (lf 876645)) (node (lf 2089201) (lf 130854501482606) (lf 2089201) (lf 2089201))) (node (node (lf 123705863954585) (lf 1080943082922835984) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490512007) (lf 837768491032854580) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 1062924286098046984) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 855787295239290930) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1044942878306795588) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 1134990677302804504) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8560262138234951729288) (lf 131953878499386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 846770197561163784) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 11274616860) (lf 1417261) (lf 1417261)) (node (lf 12396644405983100600336) (lf 1080977167783411776) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16175194345) (lf 1098981672567603212) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 13087604776) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 1135030259721961500) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810635) (lf 1004407179904008204) (lf 1810635) (lf 1810635)) (node (lf 8523833403) (lf 828752502127525924) (lf 8523833403) (lf 8523833403))) (node (node (lf 119309428072601) (lf 9663905808) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956091) (lf 900812289283194920) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315726437) (lf 950367284923760682) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9002812838871671652388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368224616482) (lf 10201071640) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551710733) (lf 138551887888456) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 9003074032256896827400) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 12684992677) (lf 98960341893148) (lf 12684992677) (lf 12684992677)) (node (lf 1098997070630109380) (lf 9298077857433082495048) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329415253) (lf 6789167509130851991566) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956877) (lf 13087752250) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460773) (lf 10603724830) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321693) (lf 14161281044) (lf 6510321693) (lf 6510321693)) (node (lf 1711436585663037532) (lf 1098969579281874982) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579283) (lf 7527028265980833103888) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1044951124375568440) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 6789167522324991524902) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 1080947480969347096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464460) (lf 139652204838996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 103364831576076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15944059559941) (lf 10939990040) (lf 15944059559941) (lf 15944059559941)) (node (lf 1368207) (lf 102258876825628) (lf 1368207) (lf 1368207)) (node (lf 1728663) (lf 8855446078252865290324) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 107762877497364) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801122323) (lf 16912769148) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416524441) (lf 954849988058808350) (lf 12416524441) (lf 12416524441)) (node (lf 1040479) (lf 122606956314666) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 1071954578587369522) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777367054) (lf 113259361976336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 8855446056262632734764) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1099008066416705644) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707691958588081111082) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524425) (lf 8855446045267516456984) (lf 12416524425) (lf 12416524425)) (node (lf 7583948873) (lf 9371873833230728282170) (lf 7583948873) (lf 7583948873)) (node (lf 17114718443) (lf 9002776796880513089548) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828891447050372) (lf 548892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131952939434128) (lf 1144024264971190300) (lf 131952939434128) (lf 131952939434128)) (node (lf 1777877) (lf 1004407179635572744) (lf 1777877) (lf 1777877)) (node (lf 2023609) (lf 1062947375842476052) (lf 2023609) (lf 2023609))) (node (node (lf 10268893319) (lf 927851487487967304) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 98967321215016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 116011094540324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072801) (lf 1062957274937262148) (lf 2072801) (lf 2072801))) (node (node (lf 123156108132504) (lf 7822320286348798918672) (lf 123156108132504) (lf 123156108132504)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 828750301493657608) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 1098981675117740082) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3244351) (lf 1071984267280367720) (lf 1335431)) (node (lf 99517413531813) (lf 8264852997332330070040) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 13690830912) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 7010591485112017682440) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187435657) (lf 3195253) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 927833887449874460) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 1135023662652096576) (lf 1728707) (lf 1728707)) (node (lf 1974509) (lf 103363622633486) (lf 1974509) (lf 1974509))) (node (node (lf 10671480967) (lf 11543273516) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 92369580261406) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 1062972117002059788) (lf 2056415) (lf 2056415)) (node (lf 16980598971) (lf 1044925284241702948) (lf 16980598971) (lf 16980598971))) (node (node (lf 972878685320454294) (lf 918813493921284112) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 1134999473396121640) (lf 12819325087) (lf 12819325087)) (node (lf 7852630117) (lf 1062972119015325738) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 9002839860469435924516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 11342766215) (lf 116558433779736) (lf 11342766215) (lf 11342766215)) (node (lf 59928551661581) (lf 123158993305676) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 87970325626892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 15906349229) (lf 1135006070465789980) (lf 15906349229) (lf 15906349229)) (node (lf 974931) (lf 8855446071655795523656) (lf 974931) (lf 974931)) (node (lf 68727329169461) (lf 846777894545326094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417976457) (lf 13825761358) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675319574692) (lf 116558836432926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369933) (lf 116010825220116) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245805) (lf 855777398426681386) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 127557510332520) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 8707691956389057855526) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 7822320290746845429784) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717255) (lf 138554572243056) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574827) (lf 1071944681640542220) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217805837) (lf 89620398735384) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958031) (lf 112155286831132) (lf 1958031) (lf 1958031)) (node (lf 2023623) (lf 9372081019704308629600) (lf 2023623) (lf 2023623)) (node (lf 9298262528114529304756) (lf 134151156957204) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509573) (lf 17046683715) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957909018) (lf 1144001175226941470) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2089183) (lf 14966816928) (lf 2089183) (lf 2089183)) (node (lf 17114816703) (lf 882806692772347960) (lf 17114816703) (lf 17114816703))) (node (node (lf 105014166282395) (lf 138548129792016) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172896167502018) (lf 109963242962996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 7010393326728413020168) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 1062952877561839658) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 9372080980121890029592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7583948817) (lf 927851479636181056) (lf 7583948817) (lf 7583948817)) (node (lf 16040911055) (lf 9002812825677532119052) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789794823) (lf 112155286593564) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031319405306755432466) (lf 1080976068271767580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101272217) (lf 122604941901836) (lf 15101272217) (lf 15101272217)) (node (lf 16443580633) (lf 1071957873766367252) (lf 16443580633) (lf 16443580633))) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 9371756729744811786280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1098994318561935396) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1071986464424575084) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 8265060158517142978576) (lf 303139) (lf 303139)) (node (lf 7047028745) (lf 9371864822732938641460) (lf 7047028745) (lf 7047028745)) (node (lf 16175145129) (lf 1062937482117349384) (lf 16175145129) (lf 16175145129)) (node (lf 3260715) (lf 882808893406216248) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 8707746009480191049784) (lf 90117)) (node (lf 1368227) (lf 10200776728) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 9372080995515052818484) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7231862342004387381256) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432583) (lf 3342697) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 900806791724777500) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510190609) (lf 927853678659469376) (lf 6510190609) (lf 6510190609)) (node (lf 7584211053) (lf 8781478918390379118604) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961593097067773902854) (lf 123158389325852) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1089973376486105250) (lf 1135020364117164060) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 761883) (lf 1004396184787566604) (lf 761883) (lf 761883)) (node (lf 1777849) (lf 129754989428756) (lf 1777849) (lf 1777849))) (node (node (lf 10330573028832560988168) (lf 1144052856904466556) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916332548268) (lf 116559507521576) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925315) (lf 1004407181648838694) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 7822176175558769311768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 16912449600) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1044938476770623496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992683) (lf 11543085084) (lf 12684992683) (lf 12684992683)) (node (lf 102762089264516544363790356) (lf 1135039055815114816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 828750301896310798) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 1008905283517022260) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 7527046288075924013086) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056395) (lf 1004393985898496014) (lf 2056395) (lf 2056395)) (node (lf 16846250171) (lf 801732003874881574) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080612379) (lf 6346391609265000529936) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028280) (lf 8855446054063609479208) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 116011094655026) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 1071960076413943844) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 837753097870065688) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 123159127523406) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1062926485121302540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476885643) (lf 10939924496) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 13690830876) (lf 130304812884109) (lf 130304812884109)) (node (lf 1777875) (lf 9298167931624653324364) (lf 1777875) (lf 1777875)) (node (lf 16980549875) (lf 90170691190804) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 837756396404949022) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980386013) (lf 129756532932628) (lf 16980386013) (lf 16980386013)) (node (lf 16980484285) (lf 1098971778305130538) (lf 16980484285) (lf 16980484285))) (node (node (lf 1279072873654468620) (lf 9371720687753653223440) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115941660810297348) (lf 7527172396562072010796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1062972120357503038) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 1071960076548161574) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 8855355973274968883224) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998018190) (lf 954865381221597242) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438291535) (lf 8781388846397831544844) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112709673787525) (lf 954870333587488792) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417361) (lf 138546787123228) (lf 1417361) (lf 1417361)) (node (lf 5973385289) (lf 122606285029384) (lf 5973385289) (lf 5973385289)) (node (lf 2089207) (lf 1062939679260966932) (lf 2089207) (lf 2089207))) (node (node (lf 83418980840616371656237060) (lf 109962102112320) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105016045559979) (lf 8265060166213724373022) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272225) (lf 129757338665068) (lf 15101272225) (lf 15101272225)) (node (lf 2089213) (lf 107764757299268) (lf 2089213) (lf 2089213))) (node (node (lf 8191210140627843072142) (lf 918813493921579024) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 131953475846196) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960348811304) (lf 7010402333927667777544) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309861) (lf 846777896961245234) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1062953978281427006) (lf 1106053)) (node (lf 29140078370853) (lf 954846689523630104) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296258756) (lf 113262180548666) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960491) (lf 8560036922513145774088) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261111943) (lf 3162479) (lf 110512261111943) (lf 110512261111943)) (node (lf 12550758539) (lf 1008893184392282140) (lf 12550758539) (lf 12550758539)) (node (lf 7583899665) (lf 1144026463994478656) (lf 7583899665) (lf 7583899665)) (node (lf 132507192107241) (lf 1044938477039058956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 1135023662652096540) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 116011094343692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 747687708834709540) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715094462601) (lf 7526956208386795044880) (lf 101715094462601) (lf 101715094462601)) (node (lf 138551150149804) (lf 139649252048936) (lf 138551150149804) (lf 138551150149804)) (node (lf 1597603) (lf 116011094589482) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 9002776810074652622884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7822230218754297856024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 116561655005256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 8560145008904202862600) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 1144008871808172060) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 7822338331533634011208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 1098966279539032078) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 12482723875) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447589) (lf 98966650126366) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 122608164126734) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756268) (lf 1044926383753330726) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080595987) (lf 8264852992934283558928) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 9371756731943835041836) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 116011094704184) (lf 15638241445) (lf 15638241445)) (node (lf 3326223) (lf 8781695104366632828964) (lf 3326223) (lf 3326223)))) (node (node (node (lf 882795696314450053) (lf 3342673) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727112241161) (lf 918817891968090136) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 123159530176596) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 765699906978791436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15944059559947) (lf 1144021517400522768) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400975) (lf 16107044892) (lf 1400975) (lf 1400975)) (node (lf 1777815) (lf 9298167932724164952142) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 101165807632404) (lf 16980549861) (lf 16980549861))) (node (node (lf 945853788618670227) (lf 16107462768) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101716973658265) (lf 900806791725056030) (lf 101716973658265) (lf 101716973658265)) (node (lf 1135030266232471756) (lf 122606553661476) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089087) (lf 882803394237464626) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 9664200720) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 8265069181109560524844) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 846777896424374314) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134925950983) (lf 3490145) (lf 40134925950983) (lf 40134925950983)) (node (lf 15637749925) (lf 8265096191712208519192) (lf 15637749925) (lf 15637749925)) (node (lf 7583948877) (lf 1144016568389730362) (lf 7583948877) (lf 7583948877)) (node (lf 16175194343) (lf 6789167508031340363788) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 1144021517937393688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1974417) (lf 954873077803057180) (lf 1974417) (lf 1974417)) (node (lf 5973286937) (lf 950360685572194312) (lf 5973286937) (lf 5973286937)) (node (lf 2023669) (lf 103365501861908) (lf 2023669) (lf 2023669))) (node (node (lf 1677910023) (lf 113254932701248) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 9371954882630858309662) (lf 103916399583387) (lf 103916399583387)) (node (lf 827459) (lf 1004396186398179364) (lf 827459) (lf 827459)) (node (lf 2089185) (lf 134153036365940) (lf 2089185) (lf 2089185))) (node (node (lf 123705863954577) (lf 1134986279256588304) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503843527) (lf 9371783757939645825076) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 738678308946083848) (lf 15638257833) (lf 15638257833)) (node (lf 3227943) (lf 882808893003563058) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1062957276816310340) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1143997876691763224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874296258696) (lf 138550948364346) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726091) (lf 846774595607740424) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370117) (lf 3457393) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 837761893560287260) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716463577138528272) (lf 1144027563506122816) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1974511) (lf 8781713105571002810380) (lf 1974511) (lf 1974511))) (node (node (lf 10671480971) (lf 918841537642201128) (lf 10671480971) (lf 10671480971)) (node (lf 29140480991253) (lf 1144037459110920220) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056413) (lf 950367282910494732) (lf 2056413) (lf 2056413)) (node (lf 17114833147) (lf 103365100175396) (lf 17114833147) (lf 17114833147))) (node (node (lf 119309428007049) (lf 837748699420655632) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956063) (lf 918826688061112360) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852597349) (lf 1044951123436044330) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 846777896021721124) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 109961363914776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7315497029) (lf 139651399532616) (lf 7315497029) (lf 7315497029)) (node (lf 110016382146554406048989228) (lf 6789041407241773760524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 11611185293) (lf 918833285130780700) (lf 11611185293) (lf 11611185293)) (node (lf 1098999269653364932) (lf 8265069196502723313736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329415221) (lf 846770197963816974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88520417992841) (lf 1335360) (lf 88520417992841) (lf 88520417992841)) (node (lf 846777897163571364) (lf 109961766567966) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241820749) (lf 14966587412) (lf 6241820749) (lf 6241820749)) (node (lf 16980599029) (lf 801734202898137130) (lf 16980599029) (lf 16980599029))) (node (node (lf 10671579275) (lf 7600815242275805528080) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 112161729380396) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1062965522885083192) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 846770199574429734) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 1134990677303099416) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 882793497290637324) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957921293) (lf 10201096216) (lf 24740957921293) (lf 24740957921293)) (node (lf 1958055) (lf 918836583665713180) (lf 1958055) (lf 1958055)) (node (lf 1827015) (lf 9371954912317672259668) (lf 1827015) (lf 1827015)) (node (lf 16443547829) (lf 127554087092244) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716906541208) (lf 1008893184392560670) (lf 101716906541208) (lf 101716906541208)) (node (lf 778271) (lf 122607493185586) (lf 778271) (lf 778271)) (node (lf 14093884494345342271550) (lf 1098976176351641650) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 86441664369572064459407374) (lf 116557896908816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 9298239971626505338924) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 720652915320127496) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 855787294702420010) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637881001) (lf 9298167903037351002136) (lf 15637881001) (lf 15637881001)) (node (lf 5302198289) (lf 9371954898024021098554) (lf 5302198289) (lf 5302198289)) (node (lf 16040943823) (lf 6789203536828359393292) (lf 16040943823) (lf 16040943823))) (node (node (lf 918828891648401540) (lf 1597468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 1062972116733624328) (lf 14564368537) (lf 14564368537)) (node (lf 16577798329) (lf 1098976173398310932) (lf 16577798329) (lf 16577798329))) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 810740296198815784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 122608164306980) (lf 1892581) (lf 1892581)) (node (lf 16980517089) (lf 1098986071956291652) (lf 16980517089) (lf 16980517089))) (node (node (lf 123156108132496) (lf 8265042144118633463824) (lf 123156108132496) (lf 123156108132496)) (node (lf 7047028805) (lf 7822320306140008218676) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 103364831543304) (lf 15638241449) (lf 15638241449)) (node (lf 3162411) (lf 8707746006181656166450) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3309887) (lf 1099005865044639848) (lf 1597575)) (node (lf 125905692598437) (lf 9297870665461944008728) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181295691) (lf 13825065024) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155))) (node (node (lf 110512261177481) (lf 3277173) (lf 110512261177481) (lf 110512261177481)) (node (lf 1351104630041640972) (lf 954855485616750620) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1990867) (lf 1144030862041055296) (lf 1990867) (lf 1990867)) (node (lf 1974505) (lf 738678309348737038) (lf 1974505) (lf 1974505))) (node (node (lf 113810124955783) (lf 13087637548) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864357) (lf 756691603112132638) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 1071979316256817164) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 1062939682751217700) (lf 17114816755) (lf 17114816755))) (node (node (lf 972878684850667656) (lf 927820693310242832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325179) (lf 1144006672785080360) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 1071972721200316458) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 855787294299766820) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 15503532199) (lf 123155503644696) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939107644646129676) (lf 131955086458956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 738667307118788620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 1144013269854748700) (lf 15906218125) (lf 15906218125)) (node (lf 679959) (lf 9298167929425630068808) (lf 679959) (lf 679959)) (node (lf 13724936101522781798452) (lf 882808890587643918) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 13826023502) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520925860) (lf 123155906297886) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241755165) (lf 14161510420) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 882798996190953514) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 837756402512576650) (lf 94567664025616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 129756533588076) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 855787294433984550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 12416524455) (lf 9371846792941266337816) (lf 12416524455) (lf 12416524455)) (node (lf 131405532684431) (lf 139654083887216) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574823) (lf 1098966279404814348) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000833945388945089052676) (lf 83567380529176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11476983951) (lf 113254932676636) (lf 11476983951) (lf 11476983951)) (node (lf 1630359) (lf 9372081028500401651824) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 765702099425329172) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 7527172388865490616350) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826975) (lf 122608298491966) (lf 1826975) (lf 1826975)) (node (lf 17114783983) (lf 1044936279357980728) (lf 17114783983) (lf 17114783983))) (node (node (lf 88521357582479) (lf 139647641436176) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 112162266251316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040712) (lf 7231754255613330292744) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178789) (lf 1071960076816597034) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 756691601501437980) (lf 1400875) (lf 1400875)) (node (lf 6510190665) (lf 954873077803057216) (lf 6510190665) (lf 6510190665)) (node (lf 17114718415) (lf 846777894411108364) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961376916589078724614) (lf 112155286855708) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 102816485367955) (lf 1135019264605519900) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777865) (lf 122606285062156) (lf 1777865) (lf 1777865)) (node (lf 16443580601) (lf 1098979471933243412) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759285257) (lf 1080980471888609364) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399665325) (lf 102265856147496) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876131) (lf 950352991003951142) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1099008062188847212) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 8855355968876922372112) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 8855364995867386429492) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789159081) (lf 1071944681372106760) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309867) (lf 1044938479991849016) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3195187) (lf 8707908139066776682552) (lf 90119)) (node (lf 1400995) (lf 83567178907672) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 12482773050) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742795) (lf 8560027915313891016712) (lf 7315742795) (lf 7315742795))) (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550774955) (lf 918821190502694940) (lf 12550774955) (lf 12550774955)) (node (lf 7583932433) (lf 1008918473160097856) (lf 7583932433) (lf 7583932433)) (node (lf 7584211049) (lf 9002839847275296391180) (lf 7584211049) (lf 7584211049))) (node (node (lf 87420906365067) (lf 131954482479132) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089970077883973778) (lf 1144027563506122780) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007691) (lf 950357387305697292) (lf 1007691) (lf 1007691)) (node (lf 15638143161) (lf 134153036005396) (lf 15638143161) (lf 15638143161))) (node (node (lf 10330573028832560971784) (lf 684626310076760080) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1135011022429913260) (lf 123156577386536) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1925283) (lf 1062972118746890278) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 6789167521225479897124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 94568200896536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772278987) (lf 17046683712) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478765) (lf 1062952875280138248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 918828887084204060) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632852) (lf 1144046255204073536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 103364831592462) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 1008913530995081268) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 8855211861385427648542) (lf 103915996995749) (lf 103915996995749)) (node (lf 1663131) (lf 950352989393338382) (lf 1663131) (lf 1663131)) (node (lf 9372081034555501134010) (lf 828753601639153702) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1946378259) (lf 86871082516496) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028280) (lf 9298167911833444024360) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 950367285460631602) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 1098981674178215972) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 8855274908481676066840) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 131955220676686) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1098955282677137420) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 9664225296) (lf 13624500363) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 13825064988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827033) (lf 9372081008709192351820) (lf 1827033) (lf 1827033)) (node (lf 16443662549) (lf 91270202834964) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 8855274911780210950174) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832804045) (lf 129757338238996) (lf 14832804045) (lf 14832804045)) (node (lf 16980353213) (lf 828760198708920370) (lf 16980353213) (lf 16980353213))) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 7822320301741961707564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1099000917376532542) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 1098981674312433702) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 9298077831044803428376) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 1008908577555349562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 9002749775282748817420) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 112711552868493) (lf 1008913529116033048) (lf 112711552868493) (lf 112711552868493)) (node (lf 1974445) (lf 139646432968732) (lf 1974445) (lf 1974445)) (node (lf 5973385241) (lf 950350789967396872) (lf 5973385241) (lf 5973385241)) (node (lf 2023655) (lf 1098968476816801812) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 112161125400640) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 8265069173412979130398) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976714764448) (lf 130856850292846) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114833137) (lf 127555966599272) (lf 17114833137) (lf 17114833137))) (node (node (lf 8191210140077751713934) (lf 927820693310537744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 138550545711156) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960214593576) (lf 87970057191432) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326245) (lf 8707691962986127622194) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1071961177536184382) (lf 1138821)) (node (lf 55528894341157) (lf 1008889885857382424) (lf 55528894341157) (lf 55528894341157)) (node (lf 972888033719779464) (lf 116560715481146) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7181262891) (lf 8781397851398063046664) (lf 7181262891) (lf 7181262891))) (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772115115) (lf 1134993975837704220) (lf 15772115115) (lf 15772115115)) (node (lf 7584096273) (lf 954876376337989696) (lf 7584096273) (lf 7584096273)) (node (lf 16175194349) (lf 1062952875548573708) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671497359) (lf 10603749406) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579237) (lf 1144030862041055260) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 122608164110348) (lf 1827037) (lf 1827037)) (node (lf 8389615723) (lf 765702107344224292) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715631349897) (lf 7822104113566684741648) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 837761893963087912) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 122608164356138) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 6789203550022498926628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 8707908112678497615880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 12080021532) (lf 130303739125925) (lf 130303739125925)) (node (lf 990910679573217476) (lf 8265060189303468556360) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9224480056519836713138) (lf 846766899428884494) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 12483584058) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859493557) (lf 6862999530218191224862) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510321749) (lf 1004407180038225934) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065756252) (lf 1062940782262845478) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080595979) (lf 92368640737296) (lf 2080595979) (lf 2080595979)) (node (lf 21475369016) (lf 102266124582956) (lf 21475369016) (lf 21475369016)) (node (lf 16443613413) (lf 1004407182856798264) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 8781713118765142343716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 927825091357048856) (lf 31338833158153) (lf 31338833158153)) (node (lf 990904631520952460) (lf 131955623329876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167084) (lf 801728703997820940) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42332338626571) (lf 107212584484888) (lf 42332338626571) (lf 42332338626571)) (node (lf 1958059) (lf 16912449564) (lf 1958059) (lf 1958059)) (node (lf 1728711) (lf 9371954909019137376334) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 12617777172) (lf 16980549845) (lf 16980549845))) (node (node (lf 46730922074131) (lf 16107044931) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622761) (lf 918821190502973470) (lf 12416622761) (lf 12416622761)) (node (lf 794719) (lf 122606687879206) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 1044932980823097394) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399830) (lf 109960827043856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 9298086849239174463532) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1071986468652433516) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 7231952432688632627242) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168319113) (lf 8855392002071987912728) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231057) (lf 8265042167208377647162) (lf 5302231057) (lf 5302231057)) (node (lf 17114734831) (lf 846770197829599244) (lf 17114734831) (lf 17114734831))) (node (node (lf 7527046280383705464964) (lf 286748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611218065) (lf 1008916274136809500) (lf 11611218065) (lf 11611218065)) (node (lf 15101272277) (lf 116011094310920) (lf 15101272277) (lf 15101272277)) (node (lf 16577896681) (lf 828760191729549332) (lf 16577896681) (lf 16577896681))) (node (node (lf 10268893331) (lf 131952334995520) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 9372026940224896368670) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 950357388916310052) (lf 876647) (lf 876647)) (node (lf 17114734817) (lf 1062953976402378814) (lf 17114734817) (lf 17114734817))) (node (node (lf 123705863905425) (lf 1143993478645547024) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893165191) (lf 1008905279020466228) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 747685508200841224) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260711) (lf 1044938479589195826) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1071964476071067716) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 86871619387416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044953874296242312) (lf 139650460008506) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726059) (lf 8707664918298619166728) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964965) (lf 92363272028188) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 1008922871206674496) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 9003074034455920082956) (lf 16175177961) (lf 16175177961))) (node (node (lf 113810124955787) (lf 810742501865848876) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412517) (lf 1135039055815114780) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 1004410478438940684) (lf 1810587) (lf 1810587)) (node (lf 16980599027) (lf 855774099891798052) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278472) (lf 79169132396560) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823216705567) (lf 954855485616947240) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258181) (lf 1044957720505810986) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8560118002699601379364) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 112160387203096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167947789) (lf 113263388508236) (lf 5167947789) (lf 5167947789)) (node (lf 132507057873101) (lf 846754804666581004) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 15906218149) (lf 927840484519739420) (lf 15906218149) (lf 15906218149)) (node (lf 974937) (lf 8855365006862502707272) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 7010528438015769264142) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956873) (lf 1597504) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675520925874) (lf 112160789856286) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8389369941) (lf 116009617113108) (lf 8389369941) (lf 8389369941)) (node (lf 16980599021) (lf 828755800662409258) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550660251) (lf 7822176171160722800656) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 113261241024556) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1098994319904112696) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 846777896155938854) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 1143997876692058136) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097415308) (lf 138553498501216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007367613317292) (lf 1044923083876270092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564815) (lf 1144016568389681180) (lf 1564815) (lf 1564815)) (node (lf 2023647) (lf 9298239993616737894484) (lf 2023647) (lf 2023647)) (node (lf 16443416757) (lf 129753110380564) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190542357) (lf 17046683683) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1080950779504230430) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 122607895838776) (lf 1843423) (lf 1843423)) (node (lf 17114816759) (lf 103366442352696) (lf 17114816759) (lf 17114816759))) (node (node (lf 88521357615255) (lf 123154966773776) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311429) (lf 102266661453876) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 6789032397843495747592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 882808892466692138) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749897) (lf 9371954879332323426328) (lf 15637749897) (lf 15637749897)) (node (lf 7584096335) (lf 9372026955618059157562) (lf 7584096335) (lf 7584096335)) (node (lf 140203773452495) (lf 846774595876175884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 10939269148) (lf 1171471) (lf 1171471)) (node (lf 11289668610479358230546) (lf 954875276826345500) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15101272265) (lf 1004380791624548364) (lf 15101272265) (lf 15101272265)) (node (lf 2007273) (lf 103366441500692) (lf 2007273) (lf 2007273))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150619963546) (lf 7527082322370501181480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1004407181514620964) (lf 1925349) (lf 1925349)) (node (lf 1974497) (lf 1062977066146562152) (lf 1974497) (lf 1974497))) (node (node (lf 1008894837821472912) (lf 8855337954478412857360) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4899512329) (lf 9371846808334429126708) (lf 4899512329) (lf 4899512329)) (node (lf 128108474212521) (lf 882793497022201864) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195179) (lf 9003074055346641010738) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1071986466303623276) (lf 1204363)) (node (lf 99517413499013) (lf 6641584554839210524696) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 14227767360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 8707691939896383438856) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261243017) (lf 3309941) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351139264859291684) (lf 1008898681950502940) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1728659) (lf 1080987063388209216) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 747685508603494414) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 12080021539) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 7379454321087469649950) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 1098994316951322636) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 1071946882005975076) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969822190145161576584) (lf 1008885487810871312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551866527) (lf 7822320299542938452008) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693605) (lf 1071979318270083114) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 882808892064038948) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 1035920284480454790) (lf 131951596797976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 138552156323916) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 801717702841499660) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 12482723868) (lf 103915460010125) (lf 103915460010125)) (node (lf 778263) (lf 8265069198701746569292) (lf 778263) (lf 778263)) (node (lf 13724904574675183108148) (lf 1062952875682791438) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805715085) (lf 14228414548) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 122608297689108) (lf 8389369885) (lf 8389369885)) (node (lf 16980549869) (lf 1044928582776586282) (lf 16980549869) (lf 16980549869))) (node (node (lf 1279038238836817932) (lf 6862963493724590800912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 138550008840236) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 129757338894444) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 882808892198256678) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 7600977376260437671960) (lf 11342766217) (lf 11342766217)) (node (lf 1071978770998051014) (lf 139654889193596) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856897103) (lf 6789140486433576091660) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017446539126980612) (lf 107212584779800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819193999) (lf 116553870213148) (lf 12819193999) (lf 12819193999)) (node (lf 2023575) (lf 1004379691844468744) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 801730896981164052) (lf 8523800691) (lf 8523800691))) (node (node (lf 83418980732527781374738436) (lf 102265520652346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 7600959365160463040542) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 122608701145156) (lf 1843297) (lf 1843297)) (node (lf 17114718399) (lf 1062950677867495480) (lf 17114718399) (lf 17114718399))) (node (node (lf 8191075032088930599054) (lf 837748699823554576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412634141899923931268) (lf 113261777895476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 8707493781512778776584) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 1098981674580869162) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380184383522) (lf 10603446300) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7583932489) (lf 1008916274136809536) (lf 7583932489) (lf 7583932489)) (node (lf 9372026984762366017742) (lf 7231952416195958210572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961593089371192508422) (lf 113260637044764) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133603213615283) (lf 1144026463994478620) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564270233) (lf 1004392886252634124) (lf 14564270233) (lf 14564270233)) (node (lf 16443449529) (lf 104466221613076) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330428896601853558792) (lf 1144030866671910996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021045) (lf 11274813480) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 1004396186532397094) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1099009161700474990) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 9298077826646756917264) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 8855446060660679245876) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 1098966279136378888) (lf 15638012073) (lf 15638012073)) (node (lf 3326251) (lf 1062952878501363768) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3227955) (lf 9003074058645175894072) (lf 155655)) (node (lf 1466531) (lf 918817891967795224) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 109963645616186) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8781388844198808289288) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325703) (lf 3195245) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234443) (lf 927828389891653660) (lf 11611234443) (lf 11611234443)) (node (lf 7584096329) (lf 1080976068271767616) (lf 7584096329) (lf 7584096329)) (node (lf 7584194665) (lf 855787292689154060) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956875) (lf 138551552344092) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 1008922871206674460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 614427) (lf 1004400582834143244) (lf 614427) (lf 614427)) (node (lf 1108019664322756792) (lf 1062957271447273492) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88520954929289) (lf 83572547584016) (lf 88520954929289) (lf 88520954929289)) (node (lf 138551150198964) (lf 131952670539816) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990851) (lf 950357389318963242) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 846770199440212004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 98966247473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 112163608428616) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 1071960074534895624) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379454317793767399556) (lf 3375485) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218155) (lf 927836086473162780) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726246480931749908) (lf 1144052852273938496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 855771899660582926) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 1135014320561684532) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460787) (lf 9297933719155262193694) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056347) (lf 1004396184921784334) (lf 2056347) (lf 2056347)) (node (lf 2072701) (lf 103365234393126) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 711647910256951312) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 98967589650476) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 1062965522482430002) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 8560145024297365651492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 9297996766251510611992) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 138552290541646) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 738678309214519308) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400999) (lf 14227767324) (lf 1400999) (lf 1400999)) (node (lf 1777863) (lf 8265096221399022469198) (lf 1777863) (lf 1777863)) (node (lf 16443662517) (lf 93469226123284) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937314840) (lf 9297996769550045495326) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16980353237) (lf 134154579509268) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 103366039699506) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1279072873654419468) (lf 810727102059282448) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111747322053) (lf 7822338316140471222316) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 1062965523690389572) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 8707908129171172032550) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 12416524453) (lf 7822347312344609701912) (lf 12416524453) (lf 12416524453)) (node (lf 5302231113) (lf 1080966172667019322) (lf 5302231113) (lf 5302231113)) (node (lf 16175194347) (lf 6789149493632830849036) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552835717) (lf 1080971123154092056) (lf 112711552835717) (lf 112711552835717)) (node (lf 1384593) (lf 918844280247222300) (lf 1384593) (lf 1384593)) (node (lf 6510288969) (lf 950352988990685192) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 103365233393684) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910035) (lf 113254932676643) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648923) (lf 8855392005370522796062) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 134155385176180) (lf 843877) (lf 843877)) (node (lf 17114833121) (lf 129754989854828) (lf 17114833121) (lf 17114833121))) (node (node (lf 88521357598865) (lf 1008885487811166224) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503794375) (lf 139650057355316) (lf 15503794375) (lf 15503794375)) (node (lf 16175145191) (lf 103363219980296) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 9002839868166017318962) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1098982775300456510) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1080947480969052184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044945627757707400) (lf 123157785346106) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 6789167505832317108232) (lf 16040960235) (lf 16040960235))) (node (node (lf 110510650499205) (lf 3342703) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913990596238000266) (lf 1144001175226662940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716473472877428808) (lf 1008919572671742016) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 16175194345) (lf 1071960074803331084) (lf 16175194345) (lf 16175194345))) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579221) (lf 1080987063388209180) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 950363984375562252) (lf 1810643) (lf 1810643)) (node (lf 8389615675) (lf 801730904363253796) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307817394313) (lf 774698303697944592) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244511) (lf 8264979106917989695528) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 1004407181917274154) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 846774597486788644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 1324080283297005574) (lf 102264782405656) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 42336231399437) (lf 131954818023496) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 8781695088973470040072) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033271307) (lf 3473789) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059277) (lf 837768490630152220) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269854716114) (lf 8855355999663247949896) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007157) (lf 846767998940528654) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 12482797626) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 102265185058846) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389402717) (lf 1062972117136277518) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065690716) (lf 1071947981517602854) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3959676955) (lf 756683906530738192) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 11543248940) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 950367285863284792) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 9003074047650059616292) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 954846689523925016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062962225558880396) (lf 138552693194836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855504637150434525356) (lf 828750301762093068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 24740957888523) (lf 10200834072) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564839) (lf 17046683676) (lf 1564839) (lf 1564839)) (node (lf 2023635) (lf 9372081009808703979598) (lf 2023635) (lf 2023635)) (node (lf 16980549813) (lf 104464342564884) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190509587) (lf 16107724912) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622745) (lf 927828389891932190) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 116009886548010) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 1062947379332612146) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399822) (lf 112159850332176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907571875973) (lf 8855392013067104190508) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 1099008065611399276) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 8560118005998136262698) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 9371900836136794882072) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510207049) (lf 9371864826031473524794) (lf 6510207049) (lf 6510207049)) (node (lf 16175194319) (lf 8781415867995595816972) (lf 16175194319) (lf 16175194319))) (node (node (lf 918828891648401546) (lf 1335324) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174620817) (lf 1135017065582231580) (lf 16174620817) (lf 16174620817)) (node (lf 14564368585) (lf 122608164077576) (lf 14564368585) (lf 14564368585)) (node (lf 2023657) (lf 103366038798356) (lf 2023657) (lf 2023657))) (node (node (lf 10671562903) (lf 918844288233209928) (lf 10671562903) (lf 10671562903)) (node (lf 7010609527555859234970) (lf 94569274638376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 950360687451242532) (lf 942183) (lf 942183)) (node (lf 2072817) (lf 1044942876427747396) (lf 2072817) (lf 2072817))) (node (node (lf 88521290481808) (lf 7527172381168909221904) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 1080962874132135988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 765699906710355976) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 1062952878098710578) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3162431) (lf 1062977068025610344) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 711652308303462424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663051) (lf 13422362688) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 846777894142672904) (lf 16846282987) (lf 16846282987))) (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 918826688060915740) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 1080980466318344256) (lf 1745107) (lf 1745107)) (node (lf 16175177961) (lf 87970459844622) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 11543085091) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 1144052852273938460) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 1062965519932293132) (lf 1827019) (lf 1827019)) (node (lf 16980599019) (lf 882795697656070180) (lf 16980599019) (lf 16980599019))) (node (node (lf 972865490711134344) (lf 900799095143366672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1432213954964701214) (lf 1008898681950699560) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 7047258149) (lf 1062965521945559082) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 8707691955289546227748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368157466630) (lf 113259898847256) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7315496973) (lf 116561923440716) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639757) (lf 7010402336126691033100) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 12684992653) (lf 1008905279020367900) (lf 12684992653) (lf 12684992653)) (node (lf 729111) (lf 8265096218100487585864) (lf 729111) (lf 729111)) (node (lf 68727329300533) (lf 846774596010393614) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10805715087) (lf 13691805772) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296319140) (lf 113260301500446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241820701) (lf 116009885581332) (lf 6241820701) (lf 6241820701)) (node (lf 16980598973) (lf 103365502828586) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627475) (lf 8264898028930557345808) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 116011631607876) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 8560118003799113007142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 7527172385566955733016) (lf 101716168335525) (lf 101716168335525)) (node (lf 7449731087) (lf 139653010145376) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 1062937482385784844) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 83567178965016) (lf 42334217707533) (lf 42334217707533)) (node (lf 1958079) (lf 109955995140124) (lf 1958079) (lf 1958079)) (node (lf 1826967) (lf 9298240000213807661152) (lf 1826967) (lf 1826967)) (node (lf 139104664330421) (lf 130852622024724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 1134993975837982750) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827023) (lf 12617777235) (lf 1827023) (lf 1827023)) (node (lf 17114816751) (lf 855785095008075832) (lf 17114816751) (lf 17114816751))) (node (node (lf 88521357615247) (lf 131951059927056) (lf 88521357615247) (lf 88521357615247)) (node (lf 125908377182341) (lf 12080119860) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 846753704886501384) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1044938479052324906) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79790579942186610048679940) (lf 3260771) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 9298239960631389061144) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510206993) (lf 918844280247222336) (lf 6510206993) (lf 6510206993)) (node (lf 17114718439) (lf 8707664920497642422284) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789811215) (lf 109964249595932) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920812058490978322) (lf 1008918473160097820) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1843417) (lf 116007872135180) (lf 1843417) (lf 1843417)) (node (lf 2007225) (lf 1062950674377408532) (lf 2007225) (lf 2007225))) (node (node (lf 711652314142883974) (lf 927853686511222860) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224218816401005428890) (lf 7822230227550390878248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990885) (lf 1062972118612672548) (lf 1990885) (lf 1990885)) (node (lf 139654890127584) (lf 1099005863165591656) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 123156108083344) (lf 7600977371862391160848) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259970569) (lf 7600977391653600460852) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 1044923083607834632) (lf 16175145161) (lf 16175145161)) (node (lf 3244331) (lf 855787295641944120) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1099008064067895404) (lf 1335435)) (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 15033172032) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 855787292420718600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1351139264859242508) (lf 1134999473395925020) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1744981) (lf 1135030259721961536) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 765699907113009166) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837519) (lf 12080144436) (lf 13892837519) (lf 13892837519)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056403) (lf 122606285078542) (lf 2056403) (lf 2056403)) (node (lf 17114816699) (lf 1098968479770247204) (lf 17114816699) (lf 17114816699))) (node (node (lf 972878685320454280) (lf 1134986279256293392) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 9371846801737359360040) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1098994318964588586) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 1044938478649671716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 139651667968076) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 828739301008375820) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 524316) (lf 130304812884133) (lf 130304812884133)) (node (lf 974871) (lf 8855365009061525962828) (lf 974871) (lf 974871)) (node (lf 112434676543674628493180980) (lf 1071960074937548814) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805715081) (lf 14228676692) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542185) (lf 138549069316126) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 116011630624788) (lf 15101305045) (lf 15101305045)) (node (lf 16980549821) (lf 1062942981286101034) (lf 16980549821) (lf 16980549821))) (node (node (lf 10478164980977407000588) (lf 8264916043329066860560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926090784102505085681668) (lf 139649520484396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 130856850522222) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 1044938478783889446) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 7822338305145354944536) (lf 15637749927) (lf 15637749927)) (node (lf 999912930287337614) (lf 918836583665762362) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826572574799) (lf 846766899294666764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112709673787531) (lf 900827138058944536) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176328683662) (lf 123151745286172) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9076798002143725928598) (lf 1004380791356112904) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800679) (lf 828752495148040212) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 1008913531397734458) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 8265042151815214858270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457348696) (lf 127558315409512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310388927) (lf 1098979474886524984) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104918) (lf 7600896307069098344464) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 116560312827956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 720654014831771656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 8781713122063677227050) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014209030) (lf 3211625) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736873683535806474) (lf 837756396002066460) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5167980561) (lf 1080973869248479296) (lf 5167980561) (lf 5167980561)) (node (lf 1974385) (lf 8560117989505461846028) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067841052682) (lf 116559171977244) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 133602810945683) (lf 954876376337989660) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777817) (lf 1004393985764278284) (lf 1777817) (lf 1777817)) (node (lf 1908953) (lf 107764756545556) (lf 1908953) (lf 1908953))) (node (node (lf 10330573011789929414664) (lf 1135030264486920288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139100906021037) (lf 112161460944936) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990887) (lf 116011094556710) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 846768000416923684) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 8855364976076177129488) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 9298167918430513791028) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 846766899026231304) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391789) (lf 1071960077756121144) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p33650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc740bf5185821e40f28c1c49b0a5146062e685fea2ff380c013517d82a607028bdc07102fd43ee2d58224a1c3068c38583950382438487d51798362009a8bbc547095d45d6088903ca22f14c488b5173821a07da89ac81f104e22dc43687d310d644d40e6517187220d6a868c49721a145be88b816910de07343ecc82b0fb145b62a08564a2d714c4274911722d306048b3c8670f8322843e051658dca1b842c65163915622a43975161903e209c45b886d0fa621ac0e685030abd43ae87581cca1cf439c45a515f8ab60e6481351438aa214c48a1515d8ab6456e1cc90dea2b31c7438d858ca2af126c38d86aca103125c84051558ab21c7c1ce8760a2a7043c22f5151892e1514257514f892e12ba255c3c70955453620f844ca29716943265149892e12aa8a3c86d10d54516307868b21ad450e27491210abd45060d481c0a27f43b43df50e3834605a487181cca27b05a4886513b867a0eb2053c17507d2137a052c0a50016029a89cc7d3116e44de40f83a8a16f171c2d290b6a26b12dc2af51338d8a1b44898c6710cee1632897c6c70da61632896c15521f3125487c512b8e1e1cb2894c4ff0331449e2a89126a1f7154487d51278abe218c45b90fb8fa622d487d51138aa2444a87ec53d21f944960d9810503b9448e7309121874e447e435886d104d4476431911b916e22d288cc8631cc143f61c990fca22f13a42af51158e9e22d445b881f074d444e29790e521fe22a425a88ab10ca157a888c3e50825443e45588a8a21b154c1c781af0399442e4568851094944264328e60a20f214c43688b10e5944163969103a08e3982428c8a110a1440629b9051892a138425290511cc143fe2a8870b21ca1d3c45488ab1171213e42788ab0f7d43f62a8870b21ca22a445587d5117243ee0e684bf0e9d43e625290f790a222843e581c0a1eb1cb42af9047a08e22a2879c4970da218642c650f18d861b2c2c647d790da1f5a877d049038143b645587c8a1d70e9c874c7d321cf22dc40f50e58e161cb2871c1c10fa6438645b87c6a1bf05bc81346558aaa195286ec545078e12b23f3c4272065174e03d87e711461e3a2e8c5d30ba2137a031c2030ba6018a86dc5810b0a052418347c390da1f0a86cc7c50fb5435e2d2864e855f081405c82af051d09f60fc8357052a09f286ac13101d108c62e2823081e7030c29440ef81de003407950d38e7e0e2a864c4ff0feb1b8c383456d8c16434a119c05303f21fd411985670ada084486490d28feb07e43f387e9114622943ed87f5042215a4869c0b104fd434629f84aea19f13ec2fe8706846307e41208230a19b0ec421c83c4a19714a4701843f01e143263f987da906b218441a50c7a12e1f6a224c0f10882112429450c587ce104a861c25b047943062e185e0a17f0a9414750bd87d2009a85dc3b109420f0a85cc38f165542de34585fe80c7018c11e50b58c1e1932859c1b9036e009a3cdc8a50f351de63bc80088efb1df400450b18b621932857c899114a21fa1f0c3b5088e0f82856c3b10b3e12841e24803888610f429447c59146200a3c6c78d0f8942ae2918450a1531afc0b090a78f0e2272852c807113e1fda851c6ef09bd428602f84dea13f0ed41f0509d8b8e17fa84dc3b1078a1afc84cc8331137223444d477b828a1a7c0ff882d0ef6200c17b4781815a09fc3fb8781100e0bda836c201008a0af41114889840241b23c5c78b1111425e45187e6a12b080402485b7045122164428632a12342443f347eb8f021faa43dc5710f1621ea849c3b700be116c2e783ee84fb181c13e46118c22184c29450918ef6423e43e85dca11b080435385b50456003c182508b914a1fd2404c14505e91e0e3c18808a113200c451880ca10f1fcc3cc5085876a01242db83dca1070ed402485b707bd420627884b0a0ff170c83ec1fb04611ee60af87878f0e1ee23f9c8a30fe520164528804a0f7151c1c5445589961c1a227c4550a22113a83cc4fd08251e7e430879ea0ef1e74418c89f106141d63538306a0e7080402485b7044d1f7e44f87dea0e3167401c8216a0df1874062828ea0db16d43538307001e08aa43ac78110ea15c232ac53f09da1592328c6510aea1952835c1fd00a608ca834c8b70fa510560288414a0cf031429440c1817a030429450658aaa13d42b2503b8aaa40ea831c5572069418605c82a501d1344620183fd09bd343e6878d1109bd417e30c867ca0bb1c8c390858ca0b740a40f290598366009a20ac5c30469103e20a84c7081d186630c86170a51415e21285290c2e119282ac4fd0335414e27e819ca0a321942f2c8ab109d178e2f285670bc5413e0d980c6a09b14dc25181bf2097214445087caa0931f24823c8ab10c941162138464a087099c78b504184ce391a81fc55909be1d5429444bd897e12f43a7503d8aae0f9481dc41f08bd40e638c828506fe0dd281bc555206b0f94231503387ca155422f50318e321d22817c399148540b63a788478fae21b445d419f83520d620cac19f099606521b5c36b01860a3a1b8c82f114a211a1b7c3710a4e0dba815c5bd0c161992814c17303620792322c6370c86163231cc6390c8a1632813c1b503bd40963428683202d408e1a5819a9cc31534270852d0abd380e05b80bb0a51084e0fc82129bb7380c01a802f1bb5380e730802b1c05) (ReplayFast.packedGroup 6 0x4142446c53d22f9222e2ab9056814f156c0534887840a42fa441c59b219921e610190c2901307fc404441584961052436c1f920e1073e2a981ce845f07ec11742f783fe0bda17cc1ff05f10bd60ff82f4846f07ec11b427f83fa09fa140c1fd05010a0e0fe828287830ec41e043c387620f0a1dfc3b1077d0f161d883c4842307e4108421783f2085a252c4950949129e24a84a68e9f15443a741d38aa6074a0e5c553039507462a981d08ea315443a8474d8aa21d3210ac1f90429083e0fc820e90b321b442c47b190da1ec23e7c86d0f9d1dfe44f877e8f27227c3c9485b914a216a3bec8a50ef921de4528898905f229441747dd914a1f72421c8a5110d210644a88429003225440047af912a1eba41dc8ab10751ffe45587fe903b22dc4204811916e20423c4c81d0f1121ce40e888e90c32074441484b903a212a41bc81d106d20fe430883e8f5321843d4479590c21e52407c88d101d1ede44687b690bf228c42f441d914610723bcc8a30ef121c6451888a902f228c40b47a391461e8a2b8c8770ae1217e438857090bb21e42b8485b90e615c2285c85f0a15216642e850a90832164285483b90b6142a20ec83b083920fe41f841c907b20f420e478990821072004c78900111dfe3bf8008a40f170c11ac1fb046907362a981cca40b007418344ab89de1514255520382de077a3a9c5510ea521ae27e886aa15b00ec856456d83fa15b283ac20720e922261948888a11b0ca484650458aae4112115c201045508a6100822887b30ed41ec43df876a0f7a356c49b0d590dae102836a829712740a5422584020892113c201044d088e1008222847b080c11e45658aaa1592259c497096512b624b84ac8963125c258442b877210aa1edc3b507b50f761da83dc88bf155c22f43ef876e0fba147c205051d11862ab846088bb155c22e44638aae118a232c55708c91d862ac8760860f081c1834309840e0c22182c20706090c0610383008607081c18141e38ab6078a0eec55b03b9409e2ad902683bf156c0ef41e18ab607828abc4f522d91b9e3739156a0df081483750298ab640a2900c4fb0bee1c1a0f2c55b03c947fe1f384dea3fb107c22851fb807e027a8fcc55707ca137a8fbc74b0e161ddc39685f70d5e1c1a8fac31d063e3e4a8f9c24b1efd47c640987d4a24b156c89251ef8802137a8f6c0c907761884227510b8d72442a8b6c55522d947ae29e9140a1f31ae487c51e9916221164368844a217125429e910aa3cf214c45851e5834607028f1c70b0a7a1cb287ac54d21e9442e396815b2215445e2a69116820b041408480268cdb19b48aa50f98a7a43e28c4c16f2311157e2a6855ea3c30bac0fb51df883e47762a0844aa1bf15540f490de915322ac454872c8d431d8c35050fb8aa605a40e6482b8a6e05548a04829840243ea3e9c7c103051a86350877117711a865d787d316de2eb45df854d0e220e4435083a9096a20a43a7882b1179476e38b87150b19228628a85270e9120e64508838a3b3459c0be43a3874647168d98182a06b12d488a48b590de45043e8c82b0fa121ae0b781e70132065a3e4c66f20691e0645b8551116a1d3a350c1a90a62153438883910abe218c432886b116e22ac4368811116a1f24413835906b61d3c3a89141038647140ff81450d42182c3c04807913e201a8ebc5310e2247560d48395224f449c25b84b52059454e2ad83e522a5474e2ad91d2a38f13cc8e351d3873e077a81ac55b206947460718026a06b047c81a44a3892a128a8e7c55b071a04340f147d38ee21f4a8e6c153239746d41d651b1a1da20828d6c537234938360f690648fa71f4c5dc4ba989e245da3e9ce0d175e1f4c8e6839322de28923e9cbb90fa613845b78e0d175e472c5d484ff23622eda5d4c6cf0d9a2ea23e9ce0d175e473429885530ede2eec2af8863116e22d43e981a3072607340e784bf01ea1d4c32b865f176a121c8d651cba39647363b18bbea39714c40d18553072644d48e251c982b6070287cc15b21f11e1600488610f0945be29881a30aa645ba8e3c6d72361471619f83a6a38705a40c044af892e151c25751c18372108c29451bf937603545d951bd89b6065a8d5c111206538363b891aa90a721b442947b390561eca703ce2f1c0e09147064185807e03a20bec185096e05f28adc55503d2456a8ddc5090a0207028dcc317038146d60c091b38f82208a8bbc49722ed12ae24b84aaa1bb125c86e4893912a224a8d5c763177e2ebc8d58b1ea2ef1b348bb51ab87322ee40da855b16de46ac1a291b3144946ae2a891b5236e46ac51251b7836a156c813917303c946ae265816509a245ac0a98155174e46ac5db51b5836a156c8d9c16f21be07940f3811f137611dc5da518d89ca46328d8c49722ed46be0b781e7033146b68318bb0a3571b3c8bb51a990d621b441383aca34f46441d551a582aa0702875c55321d543a61c78169074e43a488651a3a21e20828d0c53d02a645f48cfd13f030140b62a8902ca22b154488a519d835245f28cdc41f0a5144762a6852f0e1644728ccc7cf10da22c2816d02d0399465e2798198a32b439c1d45193811a020c01348139156204a42bc03f01d9130645b8857098112be27984aea32320ac414518f80e2060a8c6c1550301462e06a8e56a23b1d3c88e855ea313156c1ce9026a30f)) (q (ReplayFast.packedGroup 6 0x425c11753519a5602c4119827f1b0a1fdc2ce87df04214d3e2e385570ab2183c345867ca69b171411a40838106244e2aa855b05c6244a68ac63b0b19244e0f98d4a857b014c903408381060aa41558d0c81070acc686934d05660af410c821f043a080428d85170aaa135c2ad850d098a0afc192833103e207cc68c814b229e0264041813307be031c2288d15004e10cc489534d857a155426b855b098a4d341959348a69b0acc686534b869e07c29a4c19b03e14d1e2aa8b84a68b15542ad81f2a68708d49a0c5df136f21843f849b18aae15544db89b308d226c268dc4d309aa135c2628d1b05ae343a15eccfb057a35627d3c035041d38ae18c8fa49c033804127824d1c5538067d382531c0141de01b83c120ee036a99fc02f04254cf62de8597260e00d4109533b80f64ce641b8796a66f02b413f504d82a60d0c826533589f207b48b653338d4e0c1298bc03f025e4c5a65accb5195e11bc65f4ca9890232a2998c46b08e232b2654c475090e32a265ac46908f632d2997c4f10a8e1b348a446698cd24cb61f5845ca657151420f863d07a2112a994c4070b52010c1ef513589f644d2993c4f3011a065a7dbc5312242157a7cac5f30e0d3e06383819b1c37010c2d4840707b9382e15681c69c0b382c7ca8f81048e3812705ce1b048209347054e1b9c36090c7db53258a8e152484f401f8022007c07453239e1e3c8c1228f4ca33b4c8c8ce8e6d052a397a8cec29723394c8e7468fa105263f62990c13108bd4c7e8058fd3052e3a1a98ec041263716c411351bfa37e2a8a98cc5b50449467e06c80d3139d467614c8f869fcf01141114f91852a3b527c6d2ab23393bce13482229ddb13a48cf4edd9dda3bcc7c8831d1db93bce18d83191de53bb67f38eed063e3e320e3c5b1044906f60de8503038d4c5e05a80eaa62b012425653138a2614541ba45fb8bf6104a988c427004d4c3e231846109b614940f250dd89de4372986c4ef08254c2e02384ac820b4bec0829059a5f6078c0f0817520b14b5602292d4a61313a42af53078bbe4c1643087e4a53b4a742ef53038a46112a980c1b503c14bfe26584db0821042e1f6810b08bd4bf67a38ecd06263c4a8f8d1f106b14bee0d8817303bd4be635c888ea44714b49115287a50e0f02905c1b124154bde2ef807b25eb1e5444052f390ca445a8cfc1530a62467c8ce52f1807e03aa977c28506dd4bb638c8372a5d706dc182522182ea4882974c10d03c54b9e0d190faa5c7189c97152e581aa14ec0e152e38e1e1cba970c5810c9d216642c88b0a20f441c25252df8c5a1cba96ec5b504554b6e280855e8b93172c2e484dea5b314b425252d78cf2118296ac5b1058208aa969c3bd0945479e8f390e4a5a30a141ba52cf85121632966c1a90a7a070a8f2c53123c94b2e0a9904ca59306a40e152c78f824632962c78110c54b0e2a4863f08954b060aa904ca57f047c81e52bd89f617dc20552a78a6e4a9c73052bba21e1f5295cc81d0f8d00261e0883700114ade02280e8817f02fc01352b58116009a41ec87510794ace08f8464a5631ff413f52af8e16442a42dc85b0bc142c630a90b0a55b47ac955d049222d4aa60aa8537222e4a9e43290ed23c94a960aa853703462ee4877d0ef222d4a8e02c91faa543010c84f529f877214a294ec86100114a6e35c912aa53313740f25297835e0e5438891268beb011411545ed8bda17d42c6529590ba20d41e05293883e0b6422e52918bea0f24205528f851a0dd2946c8310781493e0d7924ea517189c55252898b9a002c11e5287906e1f92942c5af07b94a0e0d181cca50306cc08981dca4ff18841dd8452a4fb0fb408e903aa4f7451c2af527982e2028a93bc0b501d149d638f8760a4e70f9422e527190ca486e876910f2435021e043817124b149be37086aca4db13740cc526b8a4a1142911d223094949a61ef85af08a1499e0f29265822604640135263883e48a2925d24b0e91498638c837d0e91221642f8884a4bf181440e42398472019292ec4c709b6066a92dc5f30b19496627f83510335495e2db909ea4ab05bc0ce52538dc20c0a928c60f0c9d493e1ca90faa49b011c1ee4729a3ce1ca2427c157109e14d40ab86b90949492e2918452a493010c050524780aa0282922c70b0e99490e021803f089d4906210858ca47f14243a7523d85160dd291dce0301d948e60da81e4a46f1abc8a7523587ca117a42dc85b10fd48ce2d68706a46316b4326522f884214a2916c11108c148ae0b481a3039548a63378460a44f14c42af81a310c641a40e55225813613ec2fe9110a4471794432855ea44305cc013521f8e161d3a90ec52508c9486e8dd872ca43313ec2fe9135a26a104290bc8ad0e5948562eb8706a42716cc1ee52118cae483e20f845ca41b165c109520b82e6052a904c78510b947de277914ea39b14f4895517d86aa0e22427c84f02fd45ae3bc87b4a2cf01242db822aa2c317f4209913589b21c1a879d0f301b944b620f845ea20b17f420750f38efe1e72871c3e5081543868b39116a19b010c25650c380b6137a85fc6210e5d426e39391f6a0e31b14879505b8682473282bc52f2209414629e90e0a09b15348b548b78a9a4582455c55321c5229629b912c9147153489a489f8b3e426a3bdc3110ef522662ad905a912b1254826488f8a5a) (ReplayFast.packedGroup 6 0x143667d82dd010633742864ce38a361464195832319f933766a68ce31afa092c5e08d5e8a1b244c1aa82dd061614342628ce31ab20cac190832d1a96453c6998d531ace00bc66e81450d3e436267ed30506e533ee489851b0a320b3c163837506420de267cc13b254533d616e813d268933ce022931a99bf04f40f94cdd8b1e168c2d0859d1b96374402383e0978316ac594c045044d2c862aa84d70ab613146d681989227363c4894a9fa3523982489c2dd12262a7c09e8d5a954304c416f49bd937a340c14a8d18937b0a4c14c8d98934733f46b582971aed0b7659489a305ba33ec6ac89bd15420df466e49a393462c845948d1f05aa356a594c2dd1b852c8616e8dc301062c8416e85170ab215542868cfb1aaa35641be8fa70eee26fc19886d50da61bd433f86931aba11446a58d5f1aca0f6412783f126790b764d185550ab60b749a58d1e964315642ad8b2116520e3c5e04b2187260e4459042dd9b7e337c19082dd0a3614646ad8d8f05960de266fcd59026e4d1216ec9a319be0cac6958cdf06460cac28d85190ab2156c1d082dd06ed337e4d18cdf05aa348266fc9a3071a020c16a8cf51a3e4d3c66f8d2719e62dbc1218cf89a4f0a4c1648d2685f31a7c17c49a3a69236fc4d150d985f2436410a534f8aaa156c0c6813f03e94d266e189a2a68f17e43bb53378b5609bc6c1c041044d09961328d82a60b0b241bb52a18bba4c1410a51d5a3aa1f8a6e1cdc3268947563ca8076a14b15f43274dc3827e155426b855b098a4d2266ec9bf1f4e358c19882991a95268e66e8cfb1346370c85289bd1ab142966ad8d8f06fa35626e1c5590aaa370a66ec9a301ea33726e1c2eb0eed33766ac8cfb19ba42941be89131b85429604185170ab215542868777137e3e9c6ae814108a21b4c36a92a099bb0c2c1958321065a352c6998d531ace00d42d08217028a1a7c66e87da9f4f13542ac8555098a37363bb869b0e0d268e67d8d591b9a049c4d14dcd99f6356404185170a1a26f4550837d137e37346b180d701a6049414c8ce31a9609a4839845315852a865508d5a9b9b135c28684c5137e358c14c8d4b06560cc40cc8d33229e274c4c88155130d26fe2ac85550d321dda4dec083137a1d0c6b18297059235424dec5590aaa0e243bb83630d32354414b8d629347020c2ac85550ab6268c4e1898f137e068c1c9853123ae449c4de870b06fa27026aecd5d19f6145c269850d098a1a6c34c8d5f0816358c22983f308722f0a6e2c69705e1020e04182e3268a35626e1cd8f1ab536fe1a78d2e9b5b07cc09c819a9b3b173411e408386f6363c0414d9596a20ef45a54d8f954215642ad8d759662309469ec3951809020e1bd85590ab60e840414cdd8f8a0bda108d0a505ed020e04182b11ae9020e0418291061608446d6832d1a7a371401c85a1042e1f6c3f98cdc9b071734687c0590479337614884d309aa135c26282a3056e0ae46c78d0f19ba370a678c60704fd08461268cf10422356a6becd4d1a96090c6714d4588ae40aa697c5550ab607c268dc125009e01da683d0c70c6133ce2aa855b069607c254fd3451ab5020e54f808297371c9c2d0869f0d752a862ad8aa1171b0e4c1c88b2e954315642ad8c15071e2d02041c0831ab1244e2ac855b07410af63f5907c8107020c15e8912953f15542ad82e303e52a4e34f880705ed0af61c0837b04320af42ac855b268e2e3453d8a9315422a7c0d7838f0e2214bc8934b8d8ab62c6415e8b8d17330e3c5bd4b8d834614c415e89b191460ea215ec5590aaa156c5cc8b1b17362e5c5c68a950a7a1c3c8ea408399e60a8c15e830b0522020c7d387e30f3e00d42aa855b0572341c05682e303e6347c09280dd085a0b844d84d078522366469380ab024a10dc06e4cf385460af4185829101063e9c3ed87f3212e0ae41688cf31afa0b646748d9c99e70a4405682d904fe181c3058dcc99d301449a642bd81060c2c15e8cf3054633a41088d5099e70a447d387db0fe633763039336857b0ae46798d63042315542ad813f03e5020e1858083057a341c15b8cdd0522155c2ad82a304220ae468187db1a321fcc3038d1b19ea015409a827f0152048268dc0b104fd341e15e808305220c2c26984d509ae1314017820f0fb61fcc69782a31a06341c6878d1b0ada0b5467a4d079a5e0af415c8d190546340c0418291061600bc10787db0fe6019c2aa84d70ab6131413e8d070642066c0f88cfa9a5f0adc15e4d2d80a208d2691c3f90bbd33fe305827e81d7048c0754cf999f20b541678d2299f334b41688d828c63014c9a642bd81060c2c15e82a504221f6c84b82c7059633fc67a8053045d0af6041830b0c620af2108c291041e084401c859d1a8a0aec67c4631852218c469787db042216749ab4d2f8c16425c3f9856d04fe34ac00282d1269a3602318c2e50522340c15d8d990b3a180c10887e50f1634bc34186309a5f15642aa87270eed0af6041829106164d3c6df8d2f1b2a165c10887db212e0b6469382d3057a35f26c2c053046934be1488d2f01ea08cc1698d85057633fa6c2d3510c0e3612697d35526b20b64697535985760b6467a53579b7a0aec68653558522188430382d305b24d429a7c0831b7e0a4418585570ab2171c9a786910cfa0b4c16c860126a236646be8d270b3a014c10887db26a7))) (q (q (ReplayFast.packedGroup 6 0x31a94fc499253d4db69b68862a8232784a07c47718f1502ea0589e1091a31faa06c48908de2792a05c489090e27a2a04c52f21c9501e2d98452a623081c988540581124152a01c1112803107c23053ff8c921d22823d0470e5d4ff63db8832a7f7127424d8308a727107c9c98464a7f31c3c9fbc6290e5d4fd6246847718894fce033819aa65719a41db920e8cd3125c2ab841f0cd24caa8cdc55723354fc61e984aca69f045c9a753ef89b201929f6c82f10fd4dee20f9272a6574cac9bd51838b1a41748c14c91890e32429f5c47518f145fe268817122fd4fa61f584dea67b120499e523da16648f401353e78cbe2b6a9f2c15509494f8e70180f0a7c3453c25984ef210931de243848118ed32462378c90a13f16bc84f53df852a3cda9eec02f0b3a08529e5d3cb074d4f6e84b8234a7b3152493053d790e61fc2909c4ad2426453a9ead27b104d4f4e1c7839315a94f463228748a79f20841d653cd87262b3a9e5c82121da46ea9e4ce61158d2e361c98b8ca78f228c1d353c5834643aa9e1c6af21a13e9e1f28fa6a783081c102836ea3ef151c8fb53bf821642ca9dec28b05bd4eee2d785ad22914ee62d7864ca76f14f431693a523321cba9dad2ab25994ece2be864c8b0b16143264d678a6a359a9d8c3c708994ebe34c8650a75b015401353ab85aa05028d8c3a92362070a9d4c169147d4a8e017821496172c2c57783bd15f506de0db92a2a4d349a422653a7a3620ea244bd1b12749217e42f8896a74b14ec06c81c2a7470bcc1ac47b9828a1ee29d0d15118714e7e06c8a24a7030dec9c043d187a212ca9cec2f3066d4e6e8c883a8a73318b43138bba8f731ee4405539781a6070a977c37b25dd44e689c81cca72b1f144045393899a14a29c8c70f260a1cb29c7c0f71b314e3627c85648c6b163431a938b88420a3430f53898a5e157a9c3c38f18254e1684984dea70705545135381850a4c4a9bfc38f17a9187630e8528a4770a4491d537d8a724b7a833c4bf03a1187638f906706ea10ae30e842aa6f7417429452e3871e4b8a8f4d1e908754dd69ba843aa1a313b4868537989ea0f9420650bd876e42f29bbc79b0f2141161f29044a6eb0eec3578d649acf055c6b353738e161c3c6354533883214ca9b8c39318ad4dbe20a80510ba5458e1d390eb19432084284916298e73284632839318e532861c7839519413f8e02293508e4b3e4c7f183131de917462e8823c8b07161c2c183b90e492636134935e80e7288c039898ca6db446c3a952578092495a1afc1fd03fe0d7a9b5c57b0b0a193a970c57725c14da68378528a6cf18541475365847616329b1c5af0c26192a9b0c055013d4d769ae8f5ca6bf16d41598b28a6bb3b540bd8df8a6b70acc19d44c5898a14a29acc5770b02192a9abc3e908254d562d8822aa6a316d411443ed87da1192822d04508c64d3e08e8026a69730c403889d8a693411c895533d88d23242998c94b129e009a98dc1cb01ea119230cc5290c324c6a833c5590e3e419c1ba531b8cf610aa988c201066527d623d89f49de743340cb4b8d871e30525a4cb8d1de62d22971c53925c64c168d183a8a5ff13d488852b58bda13d41f2840b0826010c95a52d38c4e1caa961c28f0aea08aa95ec3b70932137a953c2d3059e1d82951c2fb029705b40a552a1898613440cc526d899249b292dc17100c908e61f48238a37b131c8de4ef3871e3bca8d4c5a9213d240601f80a28a671254299883a91ff23fc48080268ae323cc477802681031e0c2b8407f80fe000404051078cde49ca87ec33b06661a9c1845045822e411286cc90b121e009a82bc38f1391414e1cc93009f93044491a4b258c4e18b45924fab87222b3a7d3c1110cf6118a7c1c565098e132c22f852503b93bee29992d29de70e445a04ee58a724b8a427c4e5109d38be35c90569a33185468c4cb5995232d2715c4752661381e18e8e2a907f0ecc41f441d876610723c4c3b30f1137460d190fc9aef15646bb4cf984ba33e26e5c0411de5220e01b888299f713b467d4dc385fa1b9a6dfc15b254d36b63858393224d354e1ac881510261f5c45c8d529b3344e40e74d8f88c611841f693109b0343e4284910a9afb06d42ad87190a9214a26bbc499076e13fc37184de9ad713743834d678d72441a6b2c4ed0a7e45226adcd5b1c0e092c1288f828e4b1c942944d5f9dba3bec1868ee49abb09a41134d5b9c5e3f241218faa9aab4bfc8294d53835e35361ca8d338e9e25de25f81cc92e308248ce496f9a4e34bc4b7846908f625c24b7c97708de25ba697c3b507724b0a695c3b5076e026427e840c9a4f0ed41db92bc9a4309ac5e04d1f89e212b268cc2a70c9d340e76483151d85221e05c88868e5314d439484a499f714fc25648a58bd6496a398c4e511491cae39585010e6119ae3ec88bd0ea10f8602385af07c1199e33586670b1933d66ac8dbf1b8533be135822699c70b1c2ea4083810633d46ac4913840e08141bb42dd8c3e1632041c91306fa15542ac87770cfe020c16e830b0d321a4c34d8fa706622c846978d551a96358c6af8d331aca167412780390b7a4a82041c34d0105337601e8214882b07ec20a450d99de35cc1218d8081070b742aa855b19be33ec48982dd0106143409d803f05e2338c8308d4b1a9a354434c869b1ac6357c14a824516dd) (ReplayFast.packedGroup 6 0x437461d539ba73654063b18c58a73730843718acb167a068c4a5894f2a02138487c8be327360e34a6c92750cee19c433d84ff069e44bc622870724de17c42378c2ea73730849cd8e60aa0330843718b3d189a13cc4a5894f2a020e34a6c92750cf644cc622915108d230eaa80cacb29ff14c40d189b0a9fb03d409654fb82fe129403886af219e30baa7cd401188953de0869052a9eb48645c354f38f62209a25bc4b7271153c627d91f8a9df149428a83cb29dd53ae565853129d6157aa77c0e3089953b61e5808f081953ae0da8c11116a2b2a925c5490c92492aa74c4fb082548fe0b7923ea8a31654a2854e7836a1c7c1ce8374a90317143059480a9cb09cc2ff5091a12208d26edc0311bb5538e2a283c7089553861cf811f0ec2148c293846509b60792844c31121114d1e9a38706a9bf05b445b51d9a3b2157a079d06f0c2a03cc1475121a242445aa6ec207040a0de2a6dc49b060d53661c78c10a9af20dc3cb8078a9ab0fdc83b54d382e2430a9d9c57327654a8e2d092a2a2ff05b48bf46198ab21d5c30c54d18726068c3859115299f12fc87554cd89e20f7a80cd02520321a1c80e54cb83660772a64c00f0611531e79382471be5531612682471efd47d677a91f52001530e1358828a39314dc8e4518983ce4622a60c5490c9249828a9d1530a3a47e2937c58d20ba1b1c17e926ea1130d24844948ca97f00b42c983f709420f0ca5ed3ed0bc106460c8818909bd529613394a4a9770ac46e54bcf8c5a189c5e7423982e208e29fbc53d27ed354e38881af072a354a956c153255945ae29e916aa1df054c877419f8e1e067a81cc1b520714f569ea83a8a4f712d493d485f8682217c35e54b9a39a0bcc3578336a96f48bc2c65039873240e2a5ac11f280148fe0f484f9033122de1a791289147207c45b88a3223612d491f5299a5321d82a59c39312ee44da811c4d10986408a909d0cd242552c607080e7004d45ce0ef917303c94a561d8929485bb126424d851d0a3e0b724f8cecd1ed60c747aa46c18b3e1b024dad2b10ec101ce03989b500ea01bc4f8407380e62962a57c5a907bd52b621983f507814266148864e8d83128485d90990d8152ae25090bb21321af2753c6831d4d09f6189827c9d4f115c249486d8996527a13ec86d0c0e0a543ed87f304fa09fc0588ea6a9530c4c18b8f1ea94f3d841ab8f368afb15f42ff54a585620cac11242818c0e0a02a51c5cd293d5286320844ea93f018c11e806109bd341e683821490db0a54436549d9c721afc7264dc585723712a4dc0e9293302dc0ee549798fa11cc6475495802a00340514ff19fe23b847d283171f1d3fc67f88eef062a3c127f8c31f06263fc2a49c015001a027aa48c03b27f91a8e35186a9067110260c984090149523e0a2815ea91b1a7c17b548b8b420c7c01c8214a91302c42b6948781fa1ea43fd54858b2e0852a41c2410429520611a800504fd51fe08f930ea8fb0e4c455518f89d6463aa3dc4fd217a009c044840ca4f306c40ee50a7833249e40ca46bf828a128434f815f214e1afa9fec15f27fa0f12a3cc5b32499330e29d853d198551de0f59064a8eb425c3e28d2d28e715bc17b5339a6720f02a38d04923d53d5e7ab8f3506ae3d12a37c0410b5608a2779c4f31de51a9e3538302a8db013c015812500f551ae2c885c307f21a1c2ef54698b2a1054a33c3c1105e1fa2a32c271031a027a30ec39d036a1c7c2ac861ca1f713cc8a7461b8c360a3a3c0c70b0726068c89c83a9097e1e02423c3930e161d4442390faa8c714d498d54618a7a443c9e1912aa8bf229c9e191cca5870c94154836528aa0c1c00e92c2a8bb0cbc9a84edf9dbe0c5c7cc516b82a622aa0aed16b02b9516e24b849b0db14bfe2fe809d25fd516688b945790de46441c883a89f07043c7c181eb0a22145422f84db03b903361d887e90fde20bc3be87950782033403d5455801e00341b282a9051e160418354538056164421c945187ee0f02a27c123281631f42458c9ca89b0d3c8d7544b896a43faa24c39306820e9a98dc155115507461c981d087db059426d931a823b04741f652b18be217a48ac47898f124ac20e8d11b20d20742638cc71072a0e3c6494c7198c20e4c638544790ca443ca22c52f27f10f4636883d08473022c11c5443868243a25a4cb8d16913e0e0f58f82a5b3138496c5363887a4d8a77dc4e31df536b62978daca0e341c425553b9a7721132a20c679241d50fe210861ea69314bc9a493889a9b06bc88d90690e2235329e8c3930cbe25da339c6790ce643c49e8543d87263142a1dc67b285d4e6e9cd886ea8734ca402183df0b661c1a0e8c1cf03a2142425e5437867e0eb2a1ac5e928670f9c20554318682308aa17c39b24e950b619e9214915322a441047818f02207a4bbd06922361d443a9850912ed4b6e32b9402916f0e4c40f8827116e446c8a392db097950ae19e8706936b26d40388b9ca85316b436c5427a5ba0f4411554258e421c8c452905d0dca1c1aa11c3b9076a114a8c3c70b0e5d060e8c38182a843127424d8304a83f19eca01541d90be1aeaa0dc475146d4fae32f866112924822145c28b018d324681e82d926f50fb620f83ec98ff4fac6488c7ea7d7121c9f5509b89f6426aa0cc4f122a1217635886b510b9505e0b481d0a82b19ec60554138846)) (q (ReplayFast.packedGroup 6 0xa266e18288a7d74e94284937c85130dec98982890b1a16a425853e5822a28f456584e92712219487681a322de4e941c693e529b14ab608a8a3d09d24e24432910f255a30829f2d38117754ab608a8a3d159614f48c394591b5a4e646088b3d07324e02435c115147a2b2c274938910ca43b40368be302a64ab48f28c11167a0e6408681e502ca21ac965539b98a6316427881cb022a28f456584e92712219488790ed0a7a2f8c0a991bb252348dc39651d98e3e1dda0e8c53727c901b60368acb022a28f48ec8be303a2314c9488c4d0a6e13949f2873110a21424456872d27354a468ec8be303a2314c4ebc53f09da072a0e8c06d1596045451e89d70a6213a488b88650bca4f9462686d503a1485e4288509242d47665658115147a275c610910182a60d0488091b3837a46be87693cea20304ac0bec3ad236605f25c3c34107591ef627b8115147a2b2c0aa8c4d0a7e072e36a914e837f1b54a0c406d959601b459e81a3022a28f40b486af13ae06fc5c38c4d02aa13940bf87bd0f7e41a487681cb024e046a5c3c9d70d5e01b408a81d118a613b429f81ef0ac906fe56581a3022a28f40b4812b0252072c3ea90ed023631340e890d118a5046e29b8155037d01b635789d7022a28f48808c4d0236019c036807100de01a40958c2f170e46bc62c86b917c60d3427d9160a35f542c08a8a3d09ca2b2c0aa894d1292120c00492f29a6317f4a7440098a6e43b42f281bf094606940d3859f0011046e6108115147a440462684e51596055429b811b0d5e275c6988c590d6a1ac48d78c5309124e2461791d910ca0cf41a29291170e316c9e1c6e3219d4ae63b58c5aa35f045451e84e5159605543b58c5b25221efc8d7817ea5232b2c08a8a3d09ca055429b90ed0bca443c0de84a3230e032406a83bb0c4247b62278c3aa35f045451e816b02ce12fc38580f5159625343d688b90e9a04b406880cb023e311433193ea9a63045451e9101189a2b2c0aa85371a6230448a090ed10ca1dc488b8c529a632b2c08a8a3d220231340aa89d70ee2314c0fb848327ea30ec20f8d311af9440608d93c3023e44020e8c48909060742880cc5327ea275a435c3411841046e357811b21a2046c5658115147a275c626815510d614442a08c3b01aa06f43e588511df630bc819846d188921ae08d8c4d1842045451e84e51596055429b86af13ae1dac3b88c5b18b24404608882b07221f1c3e590ed22361f044288821243e0e9c36d84bf10d544064eb876b18b61dc462c870b1596045451e84e502aa14dc8808c3b01aa06f43e587d110a222cc25184330e5d44068808c452076136c8d751018ed6316c3b88c590e162b2c27b8115147a13940aa853722020e6491c8165231a1efc87685e5221e06f425191ed0e5d44060da855b022a28f44a5894f067a0d145c38473185e433c26784d90dca1b84948858d284a48ba86fc5510a6e12540d4882b0e224ae2435c33d068a53ec5c341d1987612ac617411b98a621ac4eb4115822a046c0e887769b5b068c6d641d183a2046c62c8c21022a316c56581e929f107460e891011899074608a8c5b023631643858c21159614f40e88be322161ae425a8dd121fe2cf41c6839121be3042880c11b18b2308408a8c5b159653e4565811518b630840e88be302363164880839128be51844088821033e0e9c187831123d6545e8cc91e28237046ca855101a2ba304208dd513159614c408d89d703a22f8c2708e6102b6440443286af21da17948a081bd0946304406480d301aa0eec5dd8c3b06fe492aa8ac77103e5046e565877118a607445f1811b167a36fca89cba91899046e61087710236314aa88c7c721da446c432874f096a157aa87c16f116d543641083a8aa171dc462955098d9e5302a83c4ff069e066aa82c55d0eed54060b791af873248e20e8cc21022a316c56591af18a654044eb9505167a068c6d68c59238e3134730886303a203d44355505aa02275c8d78c532a0a047c435c86b091230baa82d50113ae46bc9fa8c52aa035404a268b3caa0753dc608544d89fe5132a80cacb184246bc629811518b614c41c991f991460ea28d7cc21022a316c56584f923f2275c0f685650a8631641a791af29f31e0459e51f99842045462d8acb23f207a459e83930346540461d950320d225dc0e7865701ea03dca7c55039842045462d8393226d54068fc8acb03d22cf4610811518b614ec06a928327371dc462c528383460e4c0e187c720d2446c94184bf243d47e627c85650a22150461d847f185e11b4622903305b249ca8e7c0910335460e36a90fa90d7120c9fa903d187519d62e485fe823705bc0f391251296253c08d9193036204d40ee411b90d630bc27381e702de2b2c0ca833d239e3eda08ac76b18a65404608939b2312275c0b7839d247206d44a5894f09124fd46178115023619d42418c3a8ceb0f9427e8559083e4dec338875b0cea47e4287849d2306009c1e4809308195406a808acb03521dac62985310a9a4e6c0b7870f0dc613fca83950310c62194876910f259a1cbc8e680c90c421abc8a78c4d092a207420b84312a09540e9c48e6109ce3134617849723f231142349502aa0f1dac629939b02de1564287851509be541c4eb81e723a5541e28a8513073e1d840f2845b27e94e6e9cd876b18a554162288c3aaa07) (q (ReplayFast.packedGroup 6 0x144516848900ed12a6854817b063209340338195143a4f743f18795106a00e414a82991c96167431092d91e7a169c12f8f2100a201f403b84a9295a484a254c3f128f2011c1ef8445095215942448a2ca5b3019c0ca8a1d0072175c13c83f900fa013c1688e9ea427435c78b50a99e220a5479a489d85224c642da92dd0bea08fc01480490082484c44e94c304aa099c96c8f3f1daa3dc4854935d1e5a07f405683b100a201f43c78779028a42347a752d9852e3b1c79d8f3d1e6a3c841fb945302f6014495cc8370f2e01f2909c23f052238e472b8e531ba6530c12a82670b3639547248e4f07ee170c028817b00fa1e443cb9153905e21841e0862b0bbd1b6636c8e50a26f3d0c14a8f7aa1c3353c14a8d60a1af3dc414a8f3a9f233e447634d2d9e7a0a547ba4af5a7be3d9a3c3c69721ad1af632982910d7a0a54148878701de39424fcc5c321211e1e0778af51cad1af60778e4a8ca70a4432988791a5a0a4c4fc46538ca60a443c386d9113a01041348dcb1aba316c839830b064a0cac2c786bd052e3d0c79d88839d8e3ccc79a84a10ef6220a35ecf711ef63b547a78f5d006e1af244ecdf9052e37ba3c3c653052216c46ae8af51be51af6250869f028a1dec35e83c5113a03643c381609abb01046ae4d2d90f23c34148829721c1194e148865310f234b414b829321c32bd478d4d2d8ca621e41488f0d13f30a6457a8f3e930b170c69648799e6e0a4c789465393f2495c3298f630db2019c1488ecd22a647b47aa81951309194e32989f9052221e457ac743275d21e614b92570056019c1488f7110f216d419894a529864c649ae8f75215208fc12a85951e5a170c0288a5f8bc24bd403e4879852e3b5492b8f7115ea3dea329c8791e6a3cdc4fc92571e7600ac03382911d8e06540bd90e10ca6297c7a150e1a4ae3cec79f91370b360cc4a619319047e095487048799e6e27e492b8f3b00560a4413394a50656088c2b985ab0b62002c79e8f3f07ee10e4a3488791e4147b61978267038d45e64db85e0a2a716c40338af51ed652940ca8f5f130b05ec4c2498ba12e10524c2c98b01ae03644c2498b9316034c5034a5f8942274c06b8a5ea26f019c0ca8f3f1d8e3d0c79a8f3b02f610e42508a5ea1c33cfc79e8f3b1e42514c1fb85c3297927e614889f918a61b6419890d298a71cf414893ae93f30a444fc86d917524eba4fcc0670256314c4fc50a99eea0fdc7b84c5381b20a449f08547133e18b41c5832b032a314c9d7935c93f34f8428985150a8e14fc4fc89990522278c1c58389064a0cac1bc8195071a262c1d4911f222d1b667b382971e6d194e2d883310e8e4c643288653047e19fc2c086d90bf2127c79e859507ee0f0c816d3ed0bc52bd625089d301a6035c57a4fb7852203ba050c3f10141316e19892dc98b3128401d81450d3e0c5c8544c53930a035c5034c4d812e2522622d265113130ee1a092ca8f3f1e7c06e4c2fa0e612c2610d213033525de1c98976897712ec25c902c8ea7500432b8752897b22e43ea8711097a44325ddc3911f6d2cf602484b2959707dc0f9816f247122ae29b8155071e22aa51ed22109bd253e1c9894d9a9a44da4a5c1af2271252627f835103391ef60d19139075212fc40f8821223643b48dd874e8ebf14f496f428982aa128a004c00905122b2c08a8a3d02aa544a0b3c7710511002614480092a15033e1c9916e80130a24004951280db4aac8a04009822a28f456590e1022a28f4565800910ce445a004c115147a13a4565853110a2128c1dd8009188a01b40bf8067019e30bc1f280e389f61032067cacb0a62045451e84e907ea128a036c557159614c408a8a3d09d2128c1dd828900da252c4a78169167a043c0678c2f1df630ec2a4841f08c2117c085844d0896173c26680e301be190c8ed91790a51033e0368115147a05a459e810f097e05942748acb20c653ac32b81e5071a033c62d875f09f6454a067d36d222d0026610846f185e2b2c2988115147a13a442884a307764b643578009231a05fc19e834500ce53d2004c115147a2b2c88b886521da14c427488510946002401b81bc8013045451e816b02ce219442892d9159614c427484a30776167c144894d129211a461d800907820324416844f0ef219240678bba8513045451e8acb18b214f41448c4d02aa13943de8c532712219487685e5221e46ec0de84a30e5e03241dd8621087247b2956c04f02d605fa3decc2118b20a2462687bd0a8230ec956876b18b6045451e8acb02aa14f4036947d167a3e0c622841921be540a956c5610f7b31640368c21108207ac3de484189ee1592144c28918b201b442081eb18421ef659e87bd25712f8e1a091a08f7b2b2c29e8115147a5344a3e83410f7a2f8a420c28909da45b461d884105c601b2435c16903460e4c816484198b22b2c5dd82890a7a10b49cc80d90ca221ac282c7cd0fa22104459872f0e5614149ba486b95960364216853f00da4e940d18b3d19f643440f5947728f2395a144cc5918a64e6c08a8a3d159613a49c48865221e43b42a28c3b0a2a144c43592ad18b61b8c61093e5167a0a2419e9121071a1d8433d846918890a265658545187613c436a93eb17761b8c383839f051130461798219066d0a262a28c3b0a262b2c29e894b129e1d842e3828918221c3c96684370e5d) (ReplayFast.packedGroup 6 0x2dd47238deb027649dc5e08e9a96eb2fcc2e1823f0b360a5c1348b75178345e483540ed81da170c2b7873b0f6a0a5c03f829117e62f0413382551e4a39240228c5b1e6220cc18e8ec4978301fc07685c30b7a377a076cded178208fc2cd87b5052e0a4472582551c923a742f08045016a04c443f80ed105e40b2725c07f1bda2f0474d8def85a23c2a6f6c23f17e2166c3da829700fe0a448358ded10fe22044178795078210b45f9804f00f6048c6f7825501de391a6f7c0ef1c9137b611f859b0bc1377e7858d5585a63c725f9cbf31bda09546f54bf384ba09a47854bf18b361fa48a987f0978308fc51487b5052e01fc1488b7504d2391c74d8b77807e04ec93b4b75852237ac6e98ddf008a12a239dc07f1e261cec11f826904d609546f98f651e4e28a62e183f70062166ca3484150c564d0239dc62100fe3c4c36c80450522088c5e0935f1eca3b347b5830b05221cec44dc03b0b3634b436094ab106a18a42b785db9102176a39dc3f107ee1cec6f948338b3600c41298833078218b431586bb215e178a419c833106a226c44086bb0c52178a3dacf3717e23cd45148f3b0f6a01fc786862105220cac44e82671e860cac111906d044a002c00780411c9615cc2bb85ab1d8e37bc21c8f3d09422fcc5ba824b047a3c825bacb7509562dda5f8ca291e76166c3da83f100fe3c343108291067a3a7c7998f431e6e2fc41118225008216ac7638def1aaa3cf418e825302f62872799c291113a16d45f88227008a1b6274fcf37047e28a479d859b0f6a0fc403f8f0d0c420a445f8889d298652ec12a8f431e7a37bc79085c3297e3b1a696c03b21752fc6696803b1d8d28a603f8f0d052216dc5148d5d1bdd28a65f88a291e692fc603f8f0d00920a442db822b06563cda514c07f1e1a0a448398a2904aa3c82514c07f1e1a012414885b704560c2c839823f0f6a0fc40288ec7005a05ec03e878f11063ccc1928f3691070514a3a47b580fe3c344418def17e208fc12a82671e423cd45148f3b00920a442db822b0f6a0f7ca0c90849aa3051484447b5861601242db83df093e0ca47638f33005a05ec0a2948f28ea1ed2514c07f1e1a2fc41358f3d1106164413386211e6e37bc1fb80311a5a22745148f429a5b0cc47638f431a5a42ea5f8c07f1e1a188414890731e762fc479e94c317821b64725833108723b1c7a18d2d21592fc64418def00fe3c3414890731e760fdc01886211d8e354436c8e4b0872514c74f800f1a5a4c641128f430aee12845f88bf3862e0c147994bf197e62fc42a28b3c94533b1c6f78f35032a05ec18e8a289a5b0cc46964e9f8446316c696cd2d1e8535468398f3b0b3601149af82231e8642ec79b8d2d864a0cac799877b1e69220e03f8f0d052201043108dcb1aba09a42da85b71e863cec39d86d91c960c9419588828e7704eca4a80e880ff188414890e10b3a0a5414c8d511c9601fc6f7803f02761cec13882f10cfe062c74f80a3014a013402d80590326137c79086f31a5a09144fc4e9f807e04ec1488e9f01d1062e02b818b013d3a7e1f8827102760a44178867f1aa2438400a80b529263a7c0c581930e0234b47a08f91848a170c02993428e770a5439d80391d8d3d062e88f208e773d04185820921520a5403f8def0532392c2ce862105223e443ed87e5212e21848488d2d049e434c1f886870e75434e869825d1e42170c09d803f01d202d46c28e9ea1a704ec01f80a3009a01649038f20a123167414a82991c9601fc6f7820921523d041858f910fc620d409d803f0c4209d484890d309fe429a869c29500fe37bc2ce82090c420fc4203921308660f02848c03f05220294a4983f1080e03b4909902d885a0f027c8c2152906093c79082651e793d0631082950532392c03f8def027600fc6a890e115ea0a4407780e91e821114701873707153d0614a82991c960a4403f8def027603bc01f80e90846188457a844b0a920e2a35ec5c3070b014c848407f852a1af41c2807f1d8d0e1610486bd215209343108385242600bc2ce830b27ba1f8c41a94ac9737097c8c04a2d885a03ba35ec2950c4208241c292130532392c14886bd04e61a6c1fa802f0b3a0bc40918131145a3a7c12194ad08663c8441882d310923a9c7a046bd8c4208241c29213005e0a5414c8e4b0b3a34b412883f70d0e28b45cd842d0d792e6e1fb8251005e167481683c0945b048c0988e9f009e4ceca56473b8bbe170c2de8f2105a63d021c2c2910c422bd414a90d5070a3e440bd8f35065a44dc18f948b0fb61f843e2889b0e760c8479982f906aa2e6c1c4473ba9161f6c3e2831f052a0a6472580471aa218848708af505220e2c1c183550e320be479983670e8a432a17cc14505f10cb619690d2870b0a5476382950532392c6a8859d0c42438457a8291145a0c2c189831f1e663d0c2d98385008e0e2c1c1932506ce432a1c2c73b06d20e12516c047005e0a445168214a1ab09441268f3d0e023cd2516c7e30f2a28b403b8123008e49dc0948e9e945b013c74f84a9816a435203fc2092152093418c93dd0fc61e5441a8067032a05ec01c82950532392c2ce8621052212a4a5690d7008e28b403e807f009e048c93b8e9e945b0a5414c8e4b0c42167401c831902f609349ee87e3106a52b486b8047143a1e541f883f91e7a097ca578f2121a2))))) (q (q (q (ReplayFast.packedGroup 6 0x193a03fc0a900fe1ed414b84091c8e03b478b819321523c4c14880471a96352430384a9045a0e0c74d812302760d546f5804f0d763c7440480fa86d3011c86540fb9d360d5402786bb1e3a02c414187f70fd61e4c1178f0b06d21dec03d40a980fe1ed414b84091c8e03b478b819321523c4c14880a9027604c46f58e9b01f63c642c883f90d0e26dc78585e310fa21c46a28d5481f7181c091813b1bd604c474d80b1008e20141aa83890c5e352c6a485a9264a03ec07887371c0503ee02385a9264a04ec6f581311d36048c21f80df06aa02c46a58d490e6e1cfc294877b1d86013c0bd833700ee05243c781bb0f46072407d462f8e4e013c02383b51a963524129824710123c647858f1d0b521734101868308ae4c948ed80fd1c061e943d580f1108621cc21686650ace18ba402c0b1009e181c35d8f1d101220143c787f3050520261238bc0900b1dec03b817b1d851dee0168ec28bc71a1c1fc82530bc51aee0588457290e0a0a1b4c3f107f23c642d48691173502a603f87b5052e102472380ed1e2e011c7898d4b1a92181c14880ef01d211140548e0314560c2c1aa83691e1e0a0c3fb880710123b0a1c2c5c304920e12204c19301da1ed4516877b05220a5c7298d211ede1a1c0228c5b1ee63d642cc8ed1063a10248368227064a15cc7a5869f028a1aec6fa8d0f1e52170c12488048d77094c35d440985220a5c7298d211ede08fc13482551bea1024794477b945a064c03f877a900b177417b880510fd1aee34f83f90bc621f443f87c510ee0be435d83550e4e0e223bdc29120e609ac2db8d5d009208ac192823f18b61dec7698f771e9a37dc5f88f5a8ef70a4483982550b6e01241158325047e316c3bd8bf31d8a3cc47918f2517e305ec6a8477b8d0e164411f85c308121dec8474a2d81da0a447b185b720e6357411f826b04aa37cc7b28f270813170c028946b27b621f20c9c0ed0f6a0a5c03f829103263c4c7b1826720e5064e0c984091ca641048394409865617d483685b72085064e5168e471e2e2fc40238d4b1a9210246f582710316374c785805919f2064c2e84dd384e22ddc74d82f10d0e014c2e182370fe221cc6a286931e391026343859107f2102474d8dd305a23c2c4c582d91e39262e2de85df131621f26e9c24b1bdd102603380f50162013c094840897e31644091813b026237ac74d80b1009e1a1c204cbf11e3a115c815840901f92fc66f58e9b07f226dc5e0c2d31e1526de2e1824b0bbe26dc8354a2d97821c0478c473b8d06171422b80fd0cca102643987aa845b011c0778383071603a422287191c0503b63da829700fe0a4439d80ed045a10245168bc18656099ca61906d1ca928b6018859b0c0e391c78c827308660fd4a56882d10621fcc424869b05e2048c0988e9b01623a9c1418f1d06aa0b5c78a83571e1e0c841c14409845a01fc20490a91d8605ec5168f0b05a23a6c02780310b360fd4a56812929ad28b6761817b0062166c028824707ea4ae4a564a2b8e6e0e2244ec0311137166ca56485b83fa02c40278778881308b4076873b0f6a0a5c2048e550522011462d8f771eb600c403383bb1da606540bd831d09421afc7a68325145641ec25946bf8942166c35f4409845a00c439d859b0f6a0a5c148885b1c9e38e4a61817b06160cc41928e5b1c9a1284a4e81450811216e1488d208d7f051435f84098c5a4ff2116c0ed0e761ed414b807f0522102442d822d1ba634846fb422d85224cdc0208e551eb6316ca5d813b1eee0c94769822d1e99216e03f8deb00fe03b478c82910f6a0a5c723827502760bc4076807f0d363c62204c85b1a92352c7238deb1e3209c401f813b08120bc42fb80a501461bcca6940ed87e603b242dc32b04ce41b411180411ba520ce27991488ef7425c11f907f17e508b6250803b0b360a443bd8a2d078903b6076873b0f6a181c0fe8291045a2274022906d26be089c1858325065615cc4198b771782343c6ef85c300a6216c76c8f5f007609245f8823690b7166c1d8889b1d923b2c34f85c30492216a419c22d0e7603b444e906d06560c94185935f1bca37c44198dfc9bcb08b439d80ed113a41b4185935f1bca28a46ef4de581da08b444e935f0e7641b418583250656379476c88331d953796076822d113a4d7c39d906d06160cac1688bc1009e1ed405882d3059e00c4192859b076207f46f28f531ebe3df40a282530d0216f494e4de5845a1cec076889d20da0cac192830b0b3620cc6968f571e8a4e54416489d8f6a1cec076822d0b360a5c31082911bca227411194bb044a396c0058dd30ae638e4696882d212e105411e8e489bcb0c2c1988e391136396a419c89b1bca3b2434f88329bbf3b1444d8f3097833aac44d8e9696eb092c792422d8f6a0a5c03f82911c8e08b47858b751bbe0b4c78e84330b362f041e04ddf806237ac09d80ee96eb01fc1168f0b0b3610b41698f1d17822dd41e04bc18b7a1a042edc8350bb508b603f822d1bd628a61258a28845b2f042e1807f0f6a0a5c72385d70e76166c30382910276377c7888b771d3603bc2168ec300a602c411683b103fa4a541e0869d105a425c3bc906b0286051499183210609377e14b8e47007e170c148824917e241ac93b8e9a978301fc5bac03b1d8503b62cd87b5052e01fc148823f01da00a40188bf30b86) (ReplayFast.packedGroup 6 0x24ec3b488cc883753dc49d841b119b11d4004441b8ed20ed40f3855d08360ee424c8d7d127623542278621119a237c43290ed221e254c8c3872f11d623848dd48dfa22e237a490c70b208d23560f38013004a008400d80c911aa15c488b886521da06f40aa8153124206fc49f48e182a6238449449738db61d32483c531234924163e791ea91cf079c0b788e692074aac41548ff8a7a47ac3e888b3225523de38888e98722197c51648e7873e4ba242cc1e725d11066387854f08322162472c0e52941238e0f5865491c30ed40aa8e5312f92336237847511ee349c48248cb9abe3b7418883151dbd22fe051819c8b070c647a2441b8b06240c29e85370835160e29788fe80db01b449a44bba2da24da256c1eb22d901b603684ad0ee2254a036c4ad00da260449d835500260094010801b037615c429e876b0e1e1c9c2aa81af06aa153c24c858312b6150425d8419126d1816387853d259a47ac3978033015a03748438cf0895b12b44a3406d895a01b445f86051196251c3ba8114919723943ba88e6917f0e444ba895a8c0b12b4036893b0a9e181447284f719f6233447181a9092a14dc23c88bf03d645b43b888e111d2106438788588c0b12b449d8605128d1d960f38c4c8c0b25bc3b884ff0ab605bc95e86db076a004c01280210036256c4a98571243e14f423590ff126e1abc99a8d65118e181449f44ad9196004c0128021003612b486c44bd87220eba256c93b119625e44bd83b5095a256c6bb8165221a41a44318e6112e64cbc3b28906895b24ec465897912f64a5c23a84bd0a5a12b24bdc70f0a5e25ec4c0838f035e449c4ad498180260094010801b21b125ee6bb816500260094010801b21b2252e1c7894a91bf11bc46f497980da2352465c06d119625d64b788d491bf237c23a8d2711cd232e036893b12f62354387855b09fe05bc95e88cb12ea218a465ce61119525d688d8978919713fc297846f0ab605bc95e86db076a11dc465839121fe1abc258893e9197232c695897492f725ec4a948ff8a6214b447f4973927611bc4b9847708ea12f46958a0092f701b446a84ff0ab605bc95e86db076a4cbc4ad893f0e220e449628e6092df05bc6bb44bd927611bc4b78d2712e512b61da897b265e2602036c4ad00da24ea25dc391097a12ec41d490788ea25ea1d7c7110cbe1d42036ce5d00da0ebc4838e9d28b2106a483c3b512fa4cbc4c1441b876a241a1d7c3af12b61c442a7882b0f8e14dc24a81a9103a106c87688210f96214488d881109ca0e443a8835f0e9e0e9c33186dd124f0d045e0406d80da3a741da893f128e256c1c8892722253a7667d893e80db004c0128021003615c43878535092a153c0d4882b02aa1f1c3e8881d11661064397862100da25fe1da83b923ba24da4bcc6db12b60e443a7490792fe4cbc4bc48ff876a004c0128021003623fc9978906924f1abc84044ad895a1dac72e81550a6e01b2256c4ad127d24961a283ac895b1b8c2ac83b5265e13c495e81650ed612b42588e5d0a561abc36a892722563a744588153228e445c4924927924e50c4965897e80db004c01280210036251c03685709d3b251c49084e9068245a49c44e5d80260094010801b0ae133ee1da8cfa9acf13946b34e5389e21b542584e498daa3922725c55b036a4a7a724c4f30961357e76e8d5f061e0c4c7cc426f84de51ba57acaf51e2538e627190f89c1b147c28c84de9bfb397473582951d0131d61c78c749bef0ac44024df590e61ff239dc6030e7537be308914a9bdb164c1fb8d2c9bcb445c0a992709bbf0a846ae4dd384da5172302c8b9221e14d49fc88130e22154424a81a910763b94397835b0c0a02cc13f87fb08f220fa6aad389096a487a43dc1fb0b8a21ea6a8c5c90e0d31360b78c4c9a1f15248cd4cef83d653da5f9c16524712f4e3b88bbc979b054c0be4bc9823e498a5e0c1d10512167ca0e4b2386824f12515c71114592706292844a931f25dc88c494982de079c8af48ad976222b427c8baf164e25244c78a2b1382150c2b249c1a2ae13e44e0853d237e4a0a4e0c5651382455c5e4851117a611b48838bcc9457263c4a48baf1c1a150c3c08bbc931f455c55287751552263c70685111455263e4c79157154a121455449498eea2c8c5e0894905e12fc60b781dd05aa077a4a4c09d12912f4e5e989c1090a2f225e0c16f163d2c8e3ba91571c1a150c28a8b1f22ba0e245e08b22964f1dac5df485990b23b92591cb23164b05bc08681dc964719445d78b2716462c945a483a120152f060b791d2967b0eb419e923e915b22b45d84aa7823e414a456c8ad144928b68ca8750915b22b483249c3a18e1052456c1670a862ef4516867f22ae150c328853f0a562a9c0778bb30c4e462c72b89d3086a139414488510ed622b48c389c2954f455c5d9851108d646ac5da4a2da2ae14445528485131e28ae23591ab154d059e3ba8166936f13ac8bd4877a62a4b72421c1a30e612026795824f1e15201619893188f6b44fc0bf477b86823b2a35dc3090676003c677468da27e4632345c03128a119a600d802502ee4af2327d4c51c1118be87692e48c0f151433445e3a6322cf411145db8a6e4c6a21fc1a302d24682204c5a50d161932116c3112919064e3d487ee81f716541f986850bb60f02076c60f0d1a48c2054c60f0d1a)) (q (ReplayFast.packedGroup 6 0x37168568d369aeb1a643c88ba1065a16842d7864d0c1e366c3428d1b8bba21fc3ee8a1c9743170c2de8d7b05a6366a50ed48b1a6d1e4628f84cf048a4a9c6bd477986aa0be23a3c3f71e550cb66cf80011b120cb46c5456f827a07da2b5c18d1a9d123e3808d9288130c2c18a8408800300046c54035969235d2000cd4f1a6e00e401a82b70ade00046bd833d0a421344261813d01de10b41688d2505a60b3c6cd81e503de07cc0cd855d00b200fc12e80a305e20fc433f869b08ae364c247824f290a1f7c4244035943a339c1268d01006a1d1c2b780011af60b44692804f015615ac68d817b1a6d15ae0fc878f0f221f7410a92a30ad6367c3bc83271b0e051469b4a1d800235ec50e824f04ca364a50ec0011af609741698d010406147424b850f1a9e04fc69b8a1d1b2617349948dc505ba36442298d970b4e10e47be8ba0943b00046bd82d31b36097450e8d9705721a641784a1d806a15bca4287e510c216f42cb8a1c9efb12846cf47478e8e339c69b80390ade00046bd82d31b3609946c98597049e52142de87e510c23df42d68d97143b1a042ee47479a6e15bc0008d7b067a13442618067049a05ec0cd8a1d0e8e097c7bec33d099e130c38347478ade34dc0bd824d007200046bd85ad1b2e4f743f1879505a23494027812900ed16b63a385ac8acf147424b850f24d20f6a000c0010b42165c6cf86f51b25000600087e90fba15bca41822f807234da000c56f0482125c11787c50fb6000490382351b26159ca41803d005e36449948ce68003090424b800100a2520ca428ce70b46364c9948d908adf0c2c1868409a842361a117c24120fa362c120856f0812361c17b8007045d10262e18d930462366c120849b093a081c1848305064e0df41bd8d371b3e1024a458d970fc620d4117849700a601446928ce726523dcc6c88d01087242b27b9c03f0932127405a93ac9a6b34ec0bd8cec99cb33940bd8d34898b130c2624493848600bc18c817b23aa520a1b8c3c106e2124a44dc12911351cee093873a9edf1fac11b489b8866226a7acc5c50c623d5e9eb86649107220c3c74f4b80a6115c7a1c6310fde1ea407e4f418b7a00bc12883f9260e084a2d6c5ad28b53cf621b8dc6995f12242468cae995b381c1b088ca93e732b4242848113e532b64f7848d19593cee0d18d989e6b0eac87387509c0f47d47038ee106363c12799c02b025601ea39dc0530e75226e44d83f510622124753473b81561cea798c7770dea1d221e1c3f70785228e1c988a28d8300ec360486d89ba21b2795c03128d1346e0158d1a97770aa45dd44bb89c212ea794c53d230d31662cf8c58851313941444f21827e5192786c2ad21610be618b82f88813183c2044ddb80ce376a0e8c4e503a134b62cf8d2c9ba70c94a2a4cc38a62330a690c0411ba533ce1598d2088570b0467940c5818a10aa1e8c54507a119ce2a486729dbf15149954edd8a8a509a768c55727253b1e29a929a9d5713a48e145fb813617ea74fc545276134f61c98d3c9d3b068c9cb49b1835e14bc4d84e5d807e49da729c17b00f9391602383e1088e4c349424e3d8a8a4fc25ddc32b1775357e2cf94aa9a5f156c29484d103bd2eee11282230aea00341474bb79c7e39141888e3c8b070c4c2c1497d871a1dac6258c1d0ed20024371897d181a25ec93a497d958e045629881a9022a2ce44bac38f136104565db897d13a625d4298811518a21c441c89511023e2edc4be89d303524b9461b903d091230aa5dbd11710c641a489e8b3928ae314408ac6e30ec6313c08a84771882260633d94e092fb28e44be898118a1280604b9258930328044c0497d8e220e448eb8b39289a1d945ef8b83067e40d45dd411593a6043449e893f12fa2edc51c816f0836079c0ee9125073e2b1c0d88c51232604525dbcbb709d24e24432910f288a23aa695cee50c091d561cf867b023e53843aa92989a4f1c9c626c2e307112f063b48c509403123423a848113a63104a0f8c36931f19ec0b7839f023e53840f284d92439260e1718bb693031da4004497f8ec631424bec2e313a503e605580f921e525ee33d896188ea310208acc1d12f6258408a497b9b5a2ce4385852f12f6207c41088272236443c8a3872f271212d4341874c92f705bc27f913b0335258660e8dad1672258489d881f104e446c8a38d5527120e342738c2b08361f244bcc9d312eb11dc6204961983a36b459c816f09fe066a4afc4d929d124ee270910a92531c2c9db48f38a62379242cc329096512ee0aa9222883705bc42c406d80da260449a84bb1276004c012802100361dd4998892912b61dc44a988f30a7a0e4c32f870b0ea222e4887918708d618844bf41cf8346073a036c41b00da251a49bc937075901b603688c7127611e40b344bb8836251a036c41b00da24ec25d897512be1dd4a7b846b12c1257e4ba806d0836257a4bac41b12e912ee25d897583d6251a25dc4bb12bf53dc4af44bb89ee12ea256c4f7095924de96388229253106c3b5894691d70bac004441b883624dc234893a91c3026482a48df9596414a466c4fb0821106e466841b118d233623b893a883701b44988013004a008400d85710836233449d88df12b6254c69783b50012254c32f932f126a263c49f48df883623344ad8dad1269106e20d898091ab0ed42a28d1e919b) (q (ReplayFast.packedGroup 6 0x301a403c32b0e361c7438f8709071e24c455e892d100e0cf419f8341173228bc45286e309fe1dac3838c0f1c5e303450e86d1180e163404e83e729d1201e38f838f157a068c1958835145e22b46038e39181a13cc50e8806938714f438485131385287629e87090a26139c9c488651387443c94848ad89fa068c29e838f0e3e1c2428983ad104243b488791c90e5a48dc60648358e3e0e3c55e843f09d2201e3b58c0e865720d419588070ed607c2403c71f0e260e1c3ac88ad270e3d82195c7130e3e201c19593871159201e38d871f06050cae38f8713070e2874389883506561dac0f982e717110cae38f8713070e0cfc4e1823f09fe1b8c38f8713070e1c6c38e851f0ab228740c4818d03224af4031832b100e1d647dd4807847e201c38f8713070e144c52f824b048a379c6ff815b212a347c6274a5f8eb24022195c6fb0b923fc4100832a943b1d647b049c38eb23fda456c713106a2cfa441d3b90ca120d61cf8835100e1c4c29388ad13861dac62a855d110645ca4e1c71303d2079c62a89d9131e26e623b8c46915b1c7c3898c12906b1c7c3898c130a4e201c389883511061d640ef488382ca05bc51f83411dd920d6389876b18a9201e3898acc8fc7204440f479184a23dfa3c7c49d29b518965e9862515461e0459346258c4a2c7c0f48167091622b23b9c1a9083118964dd81ed266a1dd44568bb308fa00222cec39924cd15ae388839109330e9c88a927b104d123e1a68f9488cb10e46db44099a86373c2508dc6842f4c7410b432d8a3a125c287845124ad0cae2d5858c85f310d479e426195261fda117c7f7100e0be210bcceb065633b20fcc82d0fe633c2039c13326c1016626884c3033500060008d6900b200046b4807303f220146c541f983f2339c0008d6900e634dc016823f04aa099c1358d7b1b12364c02885c3042e36441fb8e5327b61e3a10bc051000235a469b802d092e420c8b383f106160ca472988831b0d01ce6cf80011ad2085c6c480731b2616aca528d8a80e734dc0008d69042e362413390731b2212840fc8ce7005a125c26684c30bae0fdc2088bc500e605e41178d01008a10ac1118d9706160c8c35f8d86845f125c5e2851d0a1e0324117844d195508be06c8aea80e7133426181f90bae10446738d9107ee147424b850f00e6353c09e8d01089a10d4655421783f2339c69b802d000235a424b84d109860cf40bd819b042e08fc12a826b1af6364c02885c30b2652fc6c8908307e2297a10bc1f919ce05ec0008d690402147c28e8497099a133c8398d910942288c12382531af6364c2d582d10b9a0b4c953822f1b3611945378a6d0cbe299a0fcc0011ad201640fc80011ad2133c2618d5d266e084e2da870683f300046b481f91b960cac6c541f9800235a402cc2b11b15000669b80591b3e000437b8d8882c7010c84f4059865a07e414880391962364c2cb831f042e1f6c84b8213000236240b18d9100b235ec1388cb11b26170c12282611b0a3492130c213008600042048d8880b3084c02180011b12098402c856b013d058e0fc8291007232c46c98597063e085c3f188350fc21edc10980011b1212848568d2d07e209c4216849713a60294a4a817902c603549788d00881315ac9b042dd87e20292117c6970d220b72109cce7005e07e40008d89081208bc11f827304b6084c6c98d7b0fc61f94028879510c20fe4a358f331b2e0aec6804409805e19fc34c8d970b3a1a6c6c9825104261f9443086931b3616f4691422f865a08ba109c1f9052200041098d88845f339c01781f9052200046c4822f0812084e10985a10b2e367c37d8d928813147426687db0fc6425c3ca84091a4a117c0278129136626e4238807a88130b641688d9b19d235ea196c2e303f108be6738001045e36220fcc0011b1210240fc8ce7045f094424741f9845e102411f8791065a16840008d8903f2143c26189c305e21a6434d87731b2615945d08245031a18946bd80430931270e28784c3027e1592204c22f08120cb40008d891b1628741c583890fb60c841aa87c51a6e0be46c344098f2200046c487270ee62f4c68d8d0113860bc41388ce704e610246c949c38a1e130c09e856488131e443b9832d0b4200046c482f104b610244e18d7a8f2300046c48bc304b635ec1398d930f22339c19685a1005e2f1c20489c3938608525e1cbc70f22339c017832d0b4200046c48409042a1f6c3f187e5212e1e544308bc31af61c046c982d1174234940278d7505e219fc6914d7582460fe403d4bc3882a123a3c8cbc70f220cb42d080011b1209c45b78d1b1a0204ec01f82f116ee1a4c6928d9b178610241178d071af5346e14c8d970e86362a5e3ccb1178e362a658c0010e0236225e3c7910e86365c196851d092e143c6c9824504a235ec6738d37178600fc0218d011b22114c14c84a108722f1a5e1c0011b12016468d4499893212741018059004e148428e8cf9013e04d40634791865a00046c487011b262e843c88d9717861a1c658824504a235ec67380590086346e7908d4e9963168468d4bc38f2200046c487011b262e8419685a103f2364401e86259b220ec46cb8d930a3a125c266850f0986102c22583f3086632c45e183c11956189441a885c8f2300046c487011b261a643bb86510f2210b46ba8d91065a371441a87e31439) (ReplayFast.packedGroup 6 0x1b8c3b0466d8aba2b1c88b886510de443c8c886b3036a0e648b9866d00121ddc3aa89608cdb137460e8925170619b46278c5123c61abc2fc46b3958e307459c80cf18a21acc38f86e30ed21d844bd800890bf037c8e845f989ba132c1a685f90e0d1ace1c6839b0d651ade26d92388a134e5c28493f68d6745bc5b4445586f60a14a7341ad986e06ac5638a39181a25fc60e911710de46442ae80cf167206d438c893d183a24fc2a486cf24c2190c31b9165075a0ea4692833d068a0e343228b830bd611548b941ab958e28e488b88670f82219487685310aba30745ef834102a64b2c8908eab038205941c68b39034245ca0c1c0d3037900ce0d4819f0a7a47348f592cd237200ca016c16907261c2ca2486b30d6e0d0440f882110464454875906912ee443c3e084b50dbe06ac0d69417230e060c8e18603009e00b490445998e1614bc274911327124474431886510de1b7436f911b221e46443a89187074e1664301885e8fa70ea488a8823097e12d43e94f47a02e3e7c14c8e8a875f0e541d74f3f89f207a40b781969e7b15048cd4f33860a3fc2795d1f31bfd3c961a087248f2309147da47598f221d645024f059c823c0c14b8eea9c3b0a5c70e4dfd873237f2533ca6716f903c6085841f01e137f6337930e995732ac7e88dfd05263e5a77ec49726164f8a73bce95062e39da078c00b002a03c277ac0510b864bda264c4c7099217521bbc71906ed3bb61fb8a1c9da70edc1dc845d00d93a7e9cf8a348d9302e414746a38e320bf436486a30d593976337806d0ccd1a360d181690d1a046a299c54f0a65395618e8f1e9ca701fc7ae4e2fa4ca4162706c07f1e7d374e01f8e5d2935367e6cf8dd30455372e1ca85da837705240dd4449801e05242244dc7803a003c0744dc59a9a1f1a6b6c3111ad9367e2ba8577240a0a3a6cdc5b50be9365e02082229b273dd41f98f709b230cbc98c46e98cee1ba4a1748099b2220247924d919b223d6c1208f189b2309141248f109b171a0472a4d899daa3b5c3408ed29b0f15049c64b999b0a2e647aa8f47061e3b326c2cf551e260c647664d7b8e3235d62a493fe9ad322c43e781bc973327c483a800f1731353e4d88b889a6f05c4a024d2d8e320df491e4d2585fa1ab2259c5450965348e324844e910b166444249b193622c6268fc4310c0926c65c28b7b16fa0e3c4d84d1b869a026c90c470d8e1a497c3974d01832a339e0b781f299630ea440f88272236451c6aa48b58a6222d4730436b86d64da2655cdfd052e0a647c24bfb8696473a5e3c1af071e4f1a5e2c53d24352f0e0f4950e9743420c19d4b9986524d422cdc59b006e0f022b3c0430acd2cb62d882b51aba0ad4841907304d6104a507ca0d0902283a593c2931ae12a4e2b990a4943b092c50e4a6f99720ef46684a6d8d861ab252fc54908a12876015936e927716a468894cd09bd241617f86ac915b01fc72b8f3f05263c6a43ac4f109bd1e2e2d5826b0bfd1db62a4844c86af387c70883571c2512de25b81cc8e2713b48a7465da94e3d1a319c0e508a107fe3b4876b0f161c4c3b6865d03fe1c743848c1f127630740048523090e12342408c17139618cc60c4807a88a34aa37ec6fd1c111ee64e192f28f23056c0a98a4e8f1707fc5eb476d83fe2afa3acc15715b919760ff8713184518ce74f94e30956039491846098a623e3211dc00f014507fe389823b17ca1db43dc85270eb2480c0f481e704761d543b489c517c211dc2468bfa816707fc0d4852f0a9a43b4409910f10764e5c972835b0e5a1cbc1d98609016609fc34f85990fee1fec3fe8875107e1e2c32e86328edb1c7c11d87910eb208ec3b68b2b0e3e2f544d88be08edb1c7c11d8713070e1d5c80687090eda2ab429e80090d064c1439747b98ed61c7c11d852717aa2f845568a27222e06a4431886520d243b489e890716562f7c1cf91730996270a3c8d0b926fe2cb2019c14500661ee4a46423b8e261c7c1c3823b0eb21c6c38f8efd100e403c18b8790900f1c6c38f86f71fee0c3c3c8c3031fd11bf63c88fbe8c97464c0cb432b82ae283211dc23b06561bf4384876b115a201c37e8709065608ec3b588ad02b6192a456cac91c5e2b1a403c1151895192e4be8ec725f222c44828ac88477144c278914f0e261c7c1c3871b06061bf4403864b0476081446888ef02a63bbc1ab8eea84771dac36885130e261c7c1c3871b0606201c1c6864b14be2874368851314be456427886e30e3e1c6c1818713070e1c74293913122e6136c37b86f50baa08ec456833f14cf0d0450f4a5f876a347a325c38d0ed6297c325896f121d297e293890b12861d5420d893908ee230a325c6d10ed613c4371838d0e3a1c4c293851f0ab2456450e816f1c1a17240f285cf0ed2002480c864b029638f49324a1d8e36148c59d91310ed200242438475166649cc59b41df82de07a40ef48ad9a3e453c39285b326ca4252454c8a9075920d60b292ca8dfb201c1c6832b0e261c7c1c38b2f106a28bc1a088ad09e22af45178153181a3bd435c86fd1e0922b638f832b071a201c5978835145e1c244568d67181922b638f832b157a20d4517853d115a1abc3b58de5181d22b6289914e906b1c7c38d871d0a4e1c24289816f03be07a40f38c0f139238bc60684f30dc638348a7892d12621b442c683e70912)))) (q (q (ReplayFast.packedGroup 6 0x21a68aa839d09ba48e23cec39d036a0de220ec33f163103ee2de80fa81bb1da43b580dc850319ec036913081bb002420e80dd05021e7241cc9a51b7e27123cec79d09c214dc2af886f232212341d4905713491e7624686e3285e19ec38e4799938a13044ec472d835247244e242818502107406e848d131e1c7623a89d0883b107400446e9a21e40b220ec0dd083a1c743b186e88e3b2754371942f0cf60fea374cc55181e2f840ad86b911fd129e16c88de883b0374140841d03e61ba459d8c0f03460e3c89c8165116d10764c789de87f711e462140dd81ba00221f1c46b18710bde8e48be081bb0a0429b84a709c2157c432886f21da46441d482f7034647941c784e10a6e157c43290ed038621bc8c883ad067a0ea41c688691126219c41c910f10c6048c27f8fbb02b2053c270854d0ec61b8c29b8495125a24c4497892b18261c3482187610e121c7438d881d0e5a1cbc05786af0942189c38390350bae22946038b7b07c64fdc06e43e38f3a1e643bf841d07c601ac1fd50438cf611d46054fbb875a0cf43b184ff0dc650bc32b867b2086205c3148fbaa0871b8ca17867b05c611d45da4fbb8e563eec34442f785ee1d8c4738bfc900f06a4403870f06b90bde3b188e7167e125427085370abe410c1858865221e43b443188110a9a239c0918b2f03521204403870f259245049fc912b103a0d74057814f02b21ac417b504391ce1b8ca17867b208311d459b44a7850241043b181230a6e31542538e39981e29be1c78d2a894f068c29b86e917c2056c35c91c91c722f143e58c2d1042214404c9437094e2e141dd91048dd313fc1a786e3285e19ec03686710dd2250c621912f1b861c1c89885f114dd34ae38781a90752207c410881121da443c1ad93f91a5541064738b3a9d6b31546df8be497fb2cec5958b3f0983056c97c42818ed60a042608bfd1d6940d637184fb136a1c1a75aceb51476403650a8975145d3ad6371942f0cf632ee51d898718db11dc51b4bfd898200245fe8a3a89830a0426048aba8c63152260c4c1001231b445591172552219487690349157303c4558b3a98db1b8ca17867b0ec6277c88b92a910ca21bc876910f23222cfc4d28509075a2c7c1a28b8f85c22c624efcc4308f22752260c4c1105643b443291170fa222cc41087630a6e002462a93f9075a2ee41a282e117091306371898109821c7c4ef44c183ee1b8c4c084c113bf0024607848d08ea277a260c6e3073e1d8416c930085031dac2608281171e00245fec6e31302506a5c7c4c114760a061408b8f222e2194876882b00122e943b18c12974b14dc88b88650bca0a241dd815521da20ac88791bb037a1cbc06486210c4e2e8e2278c08971f00245c7876318a92e3e29b8c0f10561f4445993f90c330b8c5dc42818c3200243b186e30502260440bc475188d0a0625d8537222e21942f282890b3e055488790ed06aa048c8dd8907037a4fdc39781a7006e189c06e879d0f3220c43f987a3102e0f04140846f073a0d540e481230e9604344c0839701fe2ed41428eb48c33002430c8b8e821f043c896472989ca1cbc39488b1115e1abc3e18893030250b43444b8f8dc61c7c1ce81b529ba26040368c39201a310c537c47118591e7e1dd82888c3300243b18c550dc61d8c1ce815509ca127c3138d8117c246dc268842d0a96455438f81b50ab2260430c861d1c060dec3288bb901b2390a17bc79f05ed13063b184c08b83056c51344c18ed613042e08009147628d4a0f941a8b831dac2e0800902aa2cec88b886521da443c59f91bb27ee28661718b1e8b834aa43b581690346055429b81c10f961f048c6834505ce2e122dfc2e3071513063b18f8509821dac59d44c194323e1463681a30a6e055426081c102aa13943e587c110a2470c0e88efb067a0d14357876b174a4f0c65d44c182d2055427281a30aa6048c3718537093e1254a318d81108607041c686af0d6a1f1c3e587cd0ed649d483487c110a2224c32b922b238605fc1448efb255a0d1401883bb00f61e5c43084c10b7e29bc5fe8d1b174516fe3138688898317842df85c1098128667c28b8f20821dac50c5041a06a1f444598b3f165e3b94004503590562cba5c7cb8f18db1dac51d4b8f834614dc27281551156070439887cb0d5e1f0442891c31df60cf41a2876b171e4f0c636502da972067a815c34500de0eb4a79812ca01f0e7446f4897912e0eb2806c1b522e6041c26584db29da4882317c62f1171142629e8508a013303408a8c4a8067204c0194ff7a9de42ca7f4d1a307593eee35792149b8b37149664929834624a266acbcf0c5633527ccc48500113e56291852506e5331e88790ed27d532de23e846b196e3e9c6634f8d83524e927c2c48100113df629e93f723324e5a755c3910b311f8e3f183589af70e448d84b6981a646c20d5c11503552b2e2898523089925d60d4853112e91e7e3cf880a92f306a49cb466da7460cd2145c86310ca20448768033a21e00ca08ac115183906ae56381ab181906e69c5858c820f037c21181b9020e0a2a0d5c1ab0cda25e24bfc2cb06e925e62ae8b3922ba25241cc8acb023e25244bc497d86fe35ea4bdc5f124dd2586a268b38842716ac109466d983a19b449e897d29fd24f66288dad189d19b63b181ada87a53fa0d5c1ad035628e43368c0c8d67) (ReplayFast.packedGroup 6 0x22a425a84e311720cfc3a68b331632197c3cf429fa2b606dc3c0870b090a2cd43d78b19053e18941bd87cd10420ea41c692ef05fa1eb42a0890f1216107c93e87df23fa345433c932c8fbf039c07090d88f9b1e042428b35069e127c88791e31e521abc31087ad0a82107c8fe844b01ce038486c8d3717411eb623c8b36853f18a4069903527ee423c3d688af091611e44008b33166e0a7c81e824d29f91ebe245847916661e7e97f8b36834f456c3c089a4834b12f406e89db034a11e462441a5891612146198c91187d05ae29b81a480d301a451f84bd00d203748438c5d13b2055429b947d167e0e640b580d105c22e220b5c4e502aa14dc5e9816b01a61f2c3e690ed0f8221443d78821051207441d683bb0d5e0cf41a28b89034e04b40bf80f517e5069e0339219269505ae0c18bd280d3002484384bd02d6069c3c0848500d22854252c4a514691e3607080e72442499a252c48b08f228cc95f8a3680d31e040aa80d100d22e3c034815501a2121425282e116fd01a63858155072e1e040348b1e894b1c2c6b384a50a13122c23c8bd9257e2f72252c15506f6299429184a5067a142438086851e01129629b815509ca1294357935b0a8214dc3118621230e22c4429828907761132311c54108a101a63858155072e359c2428ba700d22eca1cbc0d31ad24fda034c39700d20d145b74069903214dc0aa84e5094a1abc385834d103601a48c388a71162446c3e187de80d3245c48c81550a6e1884311878d00d21e7a40dc7c70f96446c3e087df8fbe1d3240cc6570cbe52d45da47df8db612fc86789b717611e360de87298192113a034c4e502aa14dc4268855223601a442e86df0cb649121cbc399126e14240b2865f2472047c5da41a7930e14dc0aa947d134a0e641cb89bb034e14241a282e1135914261d68937103e12fc88d9244872f055429b947d134a1c2c27b862927ee229c88d81a70e9a1b6c39441a78cae197ca3f89d082d7421c25e80dd0a6e276c844816b0752208487685e5221e40d42428ba517ce29045df8c3f06f605541448541237606f41dd872f01921884229852314c90696398921703a105ae84481c906aa037429b8a4112b225541cb815509ca206440d87df00d21424068c34500de05f2034c78d0fa207040de81a7034a03443c2816b00d205fa284c4e51b0214dc42a88b3051207442cf8ccf0c52034c28487cd1002337414f4ccf971633161708bbe974b056c8234a7787222f52532c1b507324b42523c11f2a01225e32f8c4290871e644ea4533a0ea2d0225ec0dd112e210c8438a4703da12f41d08b4918ba3d841c3834f214a2cfa25ed3351f0629940048c1303521c446238c3d0a6612f2534c16f225129967c19335198a333c2358cda948f299406e88971086421c8658a470f022cba532c0dd112e210c8438a47182a002499a80dd16824b8c61f4a47948e002429b8a650722048c6954a658012072427f90ae948f07b47c193350a6e125452381a9001230fc20c8c48948f1d94a26838717d62e6435c86f71ed5286e6098927967e475c62a484390862e9427b88972176249c53b8a4703520e44532894d143529963888f8303d629a48b684bd0a662992493c897174a210c85d90d3035220ac1c8871121be1cc43e387cb21da0ecc408911b10a220841ad835906be1836306869f09ca14dc3a783a70dbe249a869c897174a210c60990bba17628bc865d0cb001114ce29988b8a1970e4409185371a5542ee85d90c790560e449d350bb801214dc0aa947d09ee42ba394c1550e1614dc92284bf0e5142be5978f8303d6302c8b6846b1811210e06e8c5d112e2e9400480dd148213dc06e8537092a210c5a08f8303d645b461f8c150ee71dcc6244ba5912e42bc5d290b998aa398443290ed147e20ac6094ba5974a0022858c53721612e963858123174a28ec730886310ca2044876910f1e524fdc51786270c0a06a48b84ba5824614dc5d28c0f21630e4469550af81ba225c0048c5d14822e9462b50a98a6e1ae4a2592ae9df743dc77d44a5a3ce129284fc5a51735225e44b80dd210e317484f8cef167e0e4c8548be50f7b056c3de50a999de2cfc0f6834f214b0e4c0d1913902ca44a284fc0dd210e225c62e8a3f02aa14dc677947d167d225e84380dd19de225c0ad86b91b022f1425a84e3104222e484f870b1ba21d340048b330cbe50dc59b92251631427e35c8d8109ca290499a8b41034647240048c3f21231f4445992d2912f421c44b8781001242440f6933519de2cd42358b37108214448d5847d166542463c080090e1633bc50a82e716320d1450cca19211f3fa49fb4897a10e0374847800921222f9c0d181ed266a30fc313909f06f6189432880d9274a225c72b87cd05ce04ec4008b8b1bf2093414f509f83da4cd47b382e30ca142466778b40a11f33bc844c0dd1682037452088438346037429b815509ca210c0b481c10d5e1f2c3e08851238605fc144833d068a019c1dd8b8b24320fd4619508781ba1dda83fc165187541ee5f38be11d6b36b475a5075a0ea4aa45205075a6e2176c53a5059836a0e648b95055a83628ea823c6b917891f8e3f183a88dd3204c3744d158c8e345281ad0ed221e14227ddd0290609277e09b81f6925f0e7c49792fb00da38ba497c39f1302047c26e81e292573b347b184a11ed5)) (q (ReplayFast.packedGroup 6 0x40b410c838882d701a482c839905d6237c08f869b197613740b284cb02d6315425d828d258105ae26e8165099605ac3578707067a24da146c6af2855020e0d48711072219b2034c00900d21dc414680dd01060d7c24682f70755128e0d4871107221f8a17bcc0f03520e4417b83a88757315c730886521da20621afc08306be0a3406e84a30b8212341d545c1aa02047c1fdc48d07f5128e3509501023e123423c8ccc81070d7c14680dd0106170438e408389460d7c1a7806909fe0a3406e853702de1c743c4848d07021b3c0418c0f1286251c0d483910e5a46c46ba80d518711e2606e828d09461c7429b848d1772303c06981a91af51cb61c086cf0a3e1c5c19d821f23b645946a8471d891a315a251c35f00d20a3406e871d0946170609181f3069e12348528b3a89471c7436785371682315c0d18e610906219461f90ed29824e5c5df435f80d21dc41af441b82b64e0a1afc41b06be0a3406e848d0a660eae1d58b3a88370a342468069051a0d7c20d812303ee457c0b2848d1476139482d8be086bf0374146835f091a14cc51d853702aa51f459d435f80d20a3409181f706be123420dc72701ba17043c4435f8e320df482981b5073225fa146c0690ee20a3403480dd06be1f3441c8e6110ca43b420d872d1391106e06e88390836398443290ed0946206660a81a923922f9a251c8190945106e20d838d10360cf4891483993aa20e429b8c0f18ae128c6a68be10f8e056c8a0483982de106c0f3810d071a07740d0881b067a0e9c17bc82121da0bda40dc1e714d11f36146835f01ba14dc3e684e1103620e49ea883d8722272240cc4e10a6e206241cd44d09c214dc5a493d490371f34270853710362e349ea481b93b651345a047cd8f9a31cc62b894d181d1f3659d8673a89a27521afc069051a0d7c33987cd107227523e6c0dd0a6e1a84251839307561e7e27093d487570eac5f044a38a6e2cec2708e6110ca21bc87685e523222cac0ad9437111e06f42518b190d5e03241dd8475012e0d4490c8b371666183423d8b348d432d045f38dbf18ad19ce06e828d06be0d3c33981f313b642944d2467380d20a341af82e301ba1a843cf85370f9a1384339881987264f52339c7df06fa1c64487890b103219cc4004819a80620062408b348fbf1c6437082fd14d91f3659d81a326e22ee4a5991b10cae0364a018c388f3f1e7c730886f232241043dec39307511e7e59d889729651a8662b879f1cc22194876853705c61b3c1a7837d05ce1a845a081a303864e940648c3f067641cc306479f88ea31221afc94906be540238ed501023e01b408c8719073206d4a6e816f06fa0d3c0db86cf1a5a0cec0209506851b01a43b8828d00d2037438e87898a6e28ec2708a2f14821cc61c893d48e3b055439385370b82398443290ed0bca20ac0de828901920eec23a8c0b0c1a19662408c088c1b15248a645c181ba12f46078945128206a441590df07221c4439887c70f9643b4408911b10a220841ad860d06b112f662b890318290a3603480dd05190a7e4c389a52552275214dd2a5163d0a363b8828d05360a7c0fb839926020d7e08f871d13a90a6e14d835f0a6e28541c991f914750d7e29b815528fa2cec730886f23220eb41a282e716310a6e0da90390732416426d835f144a28ec730886510de43b43ff9191075a0cf425e85c10e320df4367837504f60cec104829b053a3a7c31093d8897b06f482a810f1d3d0d7e82c84dd02ca132c0868399207206d40aa84e520b60d7c8e58345097a0b9c5b844bd8e3253741be86cf1a4a0b9c5c289111cc2219487681bd01b211d45bf8b810a9219cc768435f8d42246c1308ba6853f261c29b815528fa2692130c71929ba0df43678d25069a0982146c533036a0e6482c84cb02ca13741468a4084c30dd41308706851b1c64a6e84e520b6315c4ad8be725820df43678d25067a0d141ba87071716098614688a481971b7c4424069801212f4034826101ba14dc24a89d9182606a462e855107221c4451591b107522da432c865f01aa032c40f8811103a1e241ad426180d2421c130829f06be1e04242879f0f5b2cbc60481e907671504420435f890a1c2c2a88537092a06a41c88a2b272246c41d486590cb6197c35886b50196207c408881d06be0ecc41e479f8e1628bc0aa842981a20e5c5bd82e117590a7e1308069097a42c44e44261853e01a484380dd085214dc5a483a9103e208440890ed221e40d45d28c1503521c3c9c8819f06b64504964872f029e032c1308cf0885310a40b781e90f3e2f0c1c38c15090a1eb40ad912916f22fe438091571eca17645fa47ad91fe1ae45f3479f82de0d44894461f889e11441e49240885310a45c58a4102aa0342214cc1503521c3c7be8cc4853f12f406e89da80d301a400441a58852187a034c1a500d2421c06e8c5d053e456c59f8be507570e4c3de429f81ba12f48438069034a31744ec915b036e14dc24f879f167e2e240d18393053e0dec1d5848518790eae23c8c470726254c4a8834f09ee150493e841f0f5a03d408b81cf004e41a410e80e7103e0cec64882d5089a0eac37586f5287238023d6c479188e40f42458c308f3f14dc59f81a307260b8414fcb6917a5069e5d2833f279d06960048069210e12f40d281a7053e456c3c0870b0a6e2cac35c92af174a) (q (ReplayFast.packedGroup 6 0x2488b886f2322219488790ed10c6204436a8123124a30245bf9445100e0d346088bb28c3b30e42e0c0090b7f11ac6214321818a041c2df85c123121b8c4c082e70c3a069c5398a7114c20b8c19045c18b821b8c8c49059130205947c2800909d2416c23a8bf68b8330e4371898105ce14ce17185328b7f16fc36a8dc30dc6455438f81b5073a53748c489810502170430ecf8514ba11d453145c189e2445c4379191075a12c419e85a90e0d16fe8c486d51b861b8c8aa871f036a0e74a6e84f108aa26041408c39091e28ec299c54b0a66335c2358cca8a970d145c2453386422f4466393ce86430eb44108cc708d62f2a062c10700d21304062854b231206d43aa905909a216fc30e40c5986e14cc3719155073a06d438f94dd0a96392c8c4855b0eaa19dc82c86710996134489785290c3a370c06282810f3a0c8438385f1196914ce65b8cd0820f12b41758069020e1704473842d0a6517064738776820f01a4083842d0ec614ce5d4810e82eb14c488b855f09ce296a083c10702ea2904083817500d210b40878c570a62445c43290ed0a66054c0df8be68a67450460a44bd86822f9a0bac42d00d212f40ba854509e20e7ca0f806d0dc6170429387610a66453a2e0c4f1021a15141cf941f00da06fc0ff914f253214ce4689132897b01a417184bc898301a480444bda0120f442788389283e01b41cf86e3097a14c488b886521da13040d08527036607040e1876102a6032433881bf1c7a506476e864d051e44cc8ce89148983043425e84e90a8a0f4424b839f0dc6156c8b981e1096605942998545092e0f4425984f107121d5c294906f037e453c43b813d20b646745d344bd898215142788389021a0e7c814941f00da1b8c29384bd0ec113062a283d1092e0e24086839f2052507c03686e30ab6078425984c10a671d84291813d08a113062a284f1097b06fc180914f0dee21dc8998f251245041e0348106896718443264175835629aa083c1070eed043e0d58cd2820f416426d810f00da05cc0ba8399020e04340da842d0e3e21a4a6e8027053e0ee60d58c4a853f0f4c89984b2853714dc77d40dd87760372096d3f3025906e688d921e81bb105c2254081906a4162034c0690eea0a7c06e8069010206e43b7829b1d6a0e4c83d90a918a90a6e14d876f167d0a6e3938bfc837301a43ba81b9053e0204034829b07721dbc50d43b98f020a7a14dc08103720a7c034829b0ede249c5a3429b853e020406e81b9169232c459d41b980d21dd414f806901020a6c0dc83930a6e1e043cf876f18a906e60dc8b3b1cc2219488790ed0ede2cfc59a93eb077106e629b8b3b1cc2219488782eb03e61dbc1a784ff121e242c59f91e3230e1abc31081b924da1c1a1dcc2e5163d06e62f785e70d1e1bbc82e8d2503710a7e06e806901021dbc3ba8c5d168214dc62b84e1053e0b945df429fa71221948768e9d05d6276a14dc0690ede01a404080dd05360a7c2608e6110de46441778a15124a2c6214fc53316821dd425e429b81ba01a4040829f077213042ae8e6110ca43b41778a1502aa06f417080d305350bbe6d680cf147d0a7e260806901021574177829e8a67157429944c181ba01a404083b900d202043ba84c1167622ac51d44c187262cea25ed37116d63364a318a7487731dd4299408180d21dbc04041a7970a0cfc5f0416b8722303a065ce5d07724acc03640b385323942040c0690eea01a406e816b0102032c0d384bd09c24e2443288632236204426084950b8202cc5ea45c189c24e2443290ed098214dc5f5897905ca2eaa0d3c0cb034e12f6730886521da304c0d491c917c9069e270938910ca443c8768863102213042a68537092a2f9c3858f2917aa06a41c892c9103a0d6c14b8d1e8197315462b8c0f072242a45f040b38e1602ca040c1a702d6032c03485370102138425e8731182512f625e80811cc22194431911b1022125438585c1016706a41c8835901661d422e0c48318122f2423b8c0a897b020425e944d13b112f633f944d1cc2219488791e30d623ca4431911b0e1643b440884e10aa214dc24a88c1107a2724462911d0ea206a496486df0c0620ec1ad829708622212040cc55061619cc6078391274e14dc1c881a90e164504972814f128a250461c8bc9145a128c9c88c430cc2523435886b50cc60202041c813221e020a17bc52103c9069e0d380cb00d20374a2689db090630fc5e4828c834f037462b416b82d6032c03482f7034e12f43cc80cb148e26e225ec8430982291c1afc47717b9069e62a82e917c2069c5c242f782d6032c06e82f7148e06dca80835f0cda170425e86a1890611dc61a466d937227622e0ce6110ca443ca80806d036e3ca431084bd0b8211dc49c45c1aa0206dc0b792652486541a25ec06d02de274446192652a0e024c1d5c46f13990d7ea80806d036e05bc4ea894318864994a83809308e630b217bca4718ae276c146c477189105ae4a480cb80d21dd4034876f01ba01a40b5828d0cfe0bdc1af90b91cc22194887853721ca1ac4794870b21da218c40884e10aa2125451788d3119e06a41c8835b259a20ec386911d052e10c4065435f81ba05ac14682f7217214dc73088650bca0a241dd90ed105605548878f29037a10e4064862117450bde06e816b051a28ec8638c0e851b12f452040838106) (ReplayFast.packedGroup 6 0x272401989d8810740241d58083090606fc61e40838a62120c21d83910ad600cc0418345037e2dfa21dc1bf18110eae4ec8987107a2304462859886bf0d040a9867082d7069c0348081020a40241af816f075605ac6078c5517c214f40d484a327224e9c8dc43ab837e13040b589d5181e315461c86db035218bc90f41cb89e2072a1afca3b0972187451d41a7810201a40d38ba9053d069e0408069020a0a7c1af81a7075610ec52386a08877291c86e848908ee30a21d5ca470756274423489ce8757291c4e890dd07550d7e08280690102069c14f835f03ee28fc4ec905902ca11b461d8be486bf02040348105053e069c0fb905902ca10ec829811f08da0d7c61d8c6c88db414c08f81bf0d4110ee2788987222e30ec43289c50daa139c4dd81bf198e273a0d3c29f0876315452389d50c32310c36682e9034e0eb4410910f23c611b4357871c8d9b310c23c80088c3305bc0da8e49036e251c4a195070bf7010c2ce4499836a0e6424c443b853e275451d843b22022f8221dc1f70e96275436a8a3b09e2416482984e70c3203d45dc843b1709139e1cc9381229d10ee069902a853f274c625810f890606aa082c08100d204140878763053e1b3427889db0906454461f429f8ec6315a087c9d30ec6043c2418cd2820b0414040843b053e17ec27889db0e9e120c62e8c3f22a21abc9a484e721ba30ca3a7c10508760a7c60a45fb820a10ec62b829f810217ec14f86e302de13040ff8769131e4fd4371839f0ec21da44b784f10012230c240913322a2273a14fc1f70dc61da44c093f50dc62604036876900120e7c27889d91186261c240892f0f72273c14f87608bf702042fd86e302de13040ff896f0ed20e7c3b089430e5a44cc38ed419187117ee3b481f7181e17ec1c386e3073e07fc3b092fb06020b3432e45fb89e21b5439693a0898313c436a8e49069e13022afce1b0e0d13060df8f8088771304082c08100d204145d4843a89335374933443b80d2020408284990abe120c21d89da8abf10ec0da895b13b6255c61f87770c0e0a3224cc1050876315a22dc49707a2151482e94b688771da438e8f850e3a1b8c8aa871f036a0e74a6e900f0ed213c424b855b087605bc4b784df08b6424c2e784990abe12342fd455f8abe27ea21dc76903ee10ec4e78731891a002238ec7690e3a1cb6004848513a91c7637191550e3e06d41ce94dd201e13c424b855b0e3a05bc4b784df2126173c24c8c388e3b07dc21d8c388d6b1b948b2905d245d1a3e8cd872320ba45949f445fb88ee32fa1e6c3cd096110ee1ce9027036a1c7ca6e86e322aa235421d455f88ea27da24cc54520e110ee2a28d2f08460a7c9104105978203164e98009189612140d540818102238c0348081095a3e0c3ba8c37001211ac6204081818a01a4040843b175202042af868f0d6a05bc0f3871d0a62041460985fb0ad50416298816f03ce4c9c3858033126224b408285fb071a126238ec38703ce1d942788be117321bdc3588b248d6b28fc0408a3b0abe00cc517468f8102157ca268a3b051728bc51f80338e1614c41c8828b2a22355401988b88abf2ea42af45fb867a465a2afc6b50d1e13c43a5894920b2289c51f855f06a6287c19f85fb0d5e3fa48f145fb89ba37322afca3f09b614c43a5855f10ca443c8f186af0bf5157e2af84e71466026c69845fb89b613c48a78545146a1ddc2fd847b14651ad6a26905909ba1b5434784f1147e45441718a35144a331c41083ad08f6120419e8a3324020022347c949147510ee03480c5087602045d4868f0d6a1b7e88b886521da14c438e8153068207048a181a10dbd1c765ea891f123a3aac5f246df82f20e3453b907f22e51ad604084f10d1e445c36a86b110de4644431911b09d205e435a9459124a2dea35ac74b0c3219dc8b986db071a1d3c88e871118251ac628a914e8d1f02045d4868f0c3b05ac6078be10e221872347c081097331540b585510a7a1c2c60781a90106152c1d39115103e208425c881d21da443c0df92c91e5210c461c40838daa1d2c1a686770db6487c04188b88cef0d3436a84f1268d10ee03480c5087602045d486770102445c432910f02f213c482c816518762f94a0486af229e15145ed8cc705c62e9a33bc0811752445c437919101021d2c36a817909e2416426e83ad067a373230cc6d50bf21dda21dc069018a10ec0408be106821862338d3cb04c11866278917718aa1c2c33886188ce71d2c3bb4671a11e23aa21dc069018a020436a84f105c62ee48a88c391752036462a870b276e4df43168507116221142588cc3077610ea040c081201118760a9834104c344541d384bf096a46d2040c67101021874625944d1472445c4379191147224fc0da839920b2132c26e8261124a2e0a30ec61d010219c60da8107147102060bc8c4b01022f7a30ec61d186e07244b08c4f189628e488b8865198e260a30ec42d0771041e0f38b24818b041c06287750ee23e0c0f5876b187e33bc30e83871aae317429d8c150ee6002230ec0c513ae1872331cd2b0011187606285c180d20c863b58c50818b0bac08380c518ae3e1461f408186820202062c7630ed20c8408380c50c3a1b8c47389810cc619c47c285c08ce330e45ed860918111876473861d0cc728ec0048661890228d230ec6e3130218740048481187a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c0ba8769019d05d614f8b3b0a621da450a8b2b167e2d046f286af02e90a7e0688103053e1d2c067429f82060a7c004848d0346261c4ec89c502d213a45f1429f8206315425e846d18ad040e59d873113490316019808103e601a4062810306be0a7a081c10308520a7c177874b064110a60818b390daa2cfc0bacb3909e21d2c59d8a15121e2434484890b134a16642418b49166a1ac42558607166611bc59b410382060a7c283876918ba1b540ba84ab13b6120c61f41038ed22d02062c673006602040f98069020603141afc34f09fe1b540df8e49032a49b42af4103806602040348103018a0d7c21484a3087612e453c44a3a752068c9c3913888771b8ca17867b0cd910a6062835f094a10ec251833d0851128e062835f0daa13c4371843b0e0e10a425185fd13620d1480644a38dc613c4251854b22dd128e25189751489152e1c6838f20ae28bc3dc8477282a1d82214c531178e002424689c886bf315436a894306420d7c371819307a21cb461c410380660204034854b0852040a2a5c9d3077212145b345078ed2315a273c169068243aa067c0cf09cd0f8e31680d9276e1d7c28391e881030bac04041758daa13c46d6817510ca29048b781bf229e0e345c68c3f2702331c5df432187c6152c9b881a3299e0c822a5c54b14750f8e33b86db0643315462b8a3b0e1621aa040c777001200cc040832107c61704173861c8c5f50bc33d88168c3b120430e8fa708ea437461a461d8a6218bc6a7861d067e2f1c2438c068c5f1b8ca17867b090e11d4614461d890e2f622e0c7770b82002230cc36f25d60dd22e0c487090211d42e0941f1f4e2d6a2e0cb5d21ba2d821f1c03307c62cec2b5cc550a671e0462b43e3801200cc0408b3b07c6315429e81231c710f8e371942f0cf601b44a18c43226650641f140cf8a66033c1778a78819f033c0b48c3b180514ce6d68a411b5a05a461d8be689cf28ec0b484e719b22ffc284c3931645139e5f0937122d512f651d8be12886303a21fc34109d610fa236c1a30dc615642788a3b0cd2250c0048169285e44cc33d8be118860d048d084eb185a12ac1f143ab8d8a1b440be4321810200cc190846d0eee06fc1d58009090230f21d5c4291c9213c41a786d50dc61c1c2d490fb037e14c409183ab001229bc32c446d86420204019846d0852129451f84b9819e3172252cdad1f0a06fc61f446d80660c84040842908761b8c36a84f108da4e1c8b78a3e88db11b400484a309561982251c487146511b68b787b9071a0e3c00490430ec110ee004843b0dc650bc33d941a88771b8c36a84f1222e00244379191090224948a8914f16fe123c1d544299f0a06fc59a43218102040c19087770daa43ec0df8cc31c920d3c27881230dc61c1c2d483ab18aa38e400443ab8a2a144c1cd94dd03250c863bb832118aa0d7e36a84f11476303c1c7913d21d21f542a5915109620cf437493c321090c8637186d509e2250ca1781930cf60f442478a3b0a6630e20c9cdc302fb0a04a17410380662cea040c03300d2020403480d198963e140d5408399aa2f3c5de40818ed2312c49e8b38806700cc3b88033010201a406881e901062f0c1c3876b0eea07240be8c5d182600241c88f611456197c32d82d5059e0b247528f271e6e02c402981030303064c11b417d82fa020c3b587750392060419083ab001212143d64321864251844108b3c86431dac60a418193b620f419089c882fb274c3ba81e909ee3e648b68c3681a301a40408033010603440be876b18ba304c51f839113ae0d7c5f2417d806603440348081010605f43ba876b0106060452083ab145d06063b5808303021c2c0048485075610ec5ea815308510eae1c88321a8c254320c0c9d7182a51844108b8717cd05f6019877500661dac040853d13b6272441e866281a301a462780330eea034206ac6e31301034606a811f00d202044e98033010603443858f99181a30dc1c894010cae28b206ac069010200cc04180d10e16303400488e9188103462e080328107456c0be808313ae33ec4ec8a3f01a230f45f280d502a60d048d940d1836a156c4a88be502d60d049a58bcc81071dd4041817d01a20604004848509490346041817d0302002424289d701a2054c2848bda81a3020c0be81810012275c385839701a214f486886af11520d045b882e1174d06064eb853d19f614fc24b81b5130e271400488c302a60d04338838d0642273c235862713a2461c08f88b3247240a40c0919109b61c4c275892511161b144e689ad0fce4ad2190c987138a054c4618cfb036a156c0b589cd09d6060408f847113a1060629f923902ca1c4c0c086af178a1efa0bec77513a605f47cc8c3682fb274c0be8009257e11e4620428b883e069e1cc811f0d6e117a0bec00913a6122c6154083a2b6020c3b58a4081070c844eb80830eea1dac0be8009090a30fa0bec76b21ba069c25e817d00e230ca0d3c1531802122c5fa416b89ee0f1c25586c50dea50cc22d40838ed6276a019c069034e020c01941058ede0022041cba9201100ce0d38105010201a40b59009051600cc241848d187a002486e8bc9186211bc62340338516020c0bc80330912123423b8c0700121f24605428b810605e41d5408381061b7c1454083a012020c0bc81bf075611b42418c3c88db120c0198c088757) (ReplayFast.packedGroup 6 0x176090805d214120e6015807a906b3f147de84a11dcd20ae05180a509fe534a40dc603019d017602e8120903337046db84a11a751e763f994808b9b1734382879c902f06347b343dd87e20f72409c5c51eae33a2403c03f0276062a3f3c5a3007a090c02883f528ce4d323f1c04f025203f2190c3f906411f5601580ab28da4ddc06d47ad8f5a1f362418cae8f7f16c415a8d5c8f7302ac09387b88f5b1eb424089f48f730fcc21a859520ed1ebe2c8843929a91eb64fd848713dd1e7e2d7924c8f3b1bcca4f402d805a43948d194488f3300fc9b04789a7ce2b923c0cabf1f562af23b9c29105e11d7e7158cb308fa32f23abd0db0a511d569e98ad1072a2b923a9cee5257644f23a7c539230d01c603889888e5b1d4c3a78c7519490e3e3968c8b071e31ba3a9cb5516da0e445a2474f87260e54633472d87260e5462f471d8e3a2aa457c862d16291c7638e8bd30c562bea38ec62925151c4e06980d913f91ba62bb85810c9914ee019853b0a7a322236fc033193230dc4948b508da336545a646cd80fe3b5235fc46b18c11aee0198c1916620024285cee51a9a229a06ec4950512037428541c582aa12540d4853d1dca229c458881d0f9e214c0e2842f05111ade24a853d0f8e1f2c3e8881d10a222cc20b828924fe1cba358c07f1ecd1a8e73d8f9305263f2a059cf6701663c4a350ce7b1f260a647fe468fa77612ca33cc03316f919de1058b7c8ce7107c9df919a8ce3391c72d88ad062a0d94726466f9a9a27721e8c3d10c5218ac64443d1994618b464341df9f463a3c1498fda823b077c08e80330b36307c1e8866d8066196e3b88c2287a3068c0198bd70c6a223460e87d10a7e22cc8f186af0e2504762e0877103be047433441b99a9a318a08ec0331846166c3ba859d07a200cc08e8d3d180a06e430ecd4d28bd0f460d180330a7a1c2c4e58009266a3064313872f11621f3c0f680332392195460e411d834600cc4998935184600242428c1908f2306c08e8c1d0d72545c8e4411da4fa150427b8555092e10741e8811d21661a3c82e84db288114ce2a082b9056e47f20efc61d03bd01c603889af00ea2782038c07100de2e4225ad05d0a65077e0ef85c1096a196c334c03317ad196e32d80331846166c3858d670ccf00cc60e465b8cb600cc47189ca8cb700cc3ba865b0cc70024330c4851831196e0b390dd006619662458c168c9700cc60c463589ca36020efc1df0c3b1dc42e0445988b2137a2fbc0331809077e0ef85c18066307a0efc5c10b3a13e425a81e90b36181c2fb861d071a077c28a85648c3b00cc5eb81b9806630140dc8c1c8c0f00cc61145f783d219522e0c59d22b612d60198b3083734abc76384b50372229a2cec0331461166e0198c248b330b9c0f94587836a1672096c0d3025915e601d86be8a6f003429b456ba2a242122afc70b27ed0ef651983bd1469152e43d87f08a6f108c9344533a59e0dd2284c03b1abd141e7698d8e891f1b4c24745058e464e2a25ec37d0d4512e608f8dfc894b039469144a38062226a1e1c595078511be3428d44876f13444364069876e01a2236c71f0f39116e21c859a887f1c84692443b8dc229b2214c2b523d90a2629b8288883b13cc71e43ed8d760c0a066c02b01990c86125898a85df135c8bf429f8dc626d2146ced3208907fe2cb8f9082eb14f474e4103a0ba199c31a40cb8c5a032a067c4571eb1032e29e80d90a0a4e92040c16f03ce449432540698af2161c065403381021dd404080690066033c081800902ea1dac0d1853f09ee1dc462e8393296644e41d48d990cae197c0b284bf103e03d462390d1223640dc3a986f7184105d63b5853d034614fc24b84f701a205d4242878112b6255c61f81ff271e0ea48d88c491042032420f94611386113460a83d3023907fe242876b0f0230fc1e8895712b6068c29f849709ee15545c684791892107c93e8e3d023a42cc82e89c30d1e19e43ea83ec835b42cc22d41758f02276a08ed27d21663cf2081c00902061dc459f41038a7e460c595876b168214f438580d1134a434435788a90f5e1072068c1ed0ca9033e040806901a2040c3b880090ed6033c9d48c5d17ca142451f40cf8346033c86886af1ba22f9c5208c3f21222232067c1a3023a1abc6e88be7019e290208ec4ab0f022f9c520843f186503460408771001200cc0818069010219540f780d1167e2854595870b06822862087c09b2209040e04089d700d103463b58b4080d302043b8808100d203443b58c4f0f023142068c03300d22ce2040c033010201a45d480d10ec606b459c40d19752312a067c341235e2232062c10f13a50206040803300d2031406881750206033c0f987690a6213fc0ff810f12ea120c08e8c5d187a0e4c4518477074e311c19e866f241e136c0cc411d9b5a255c4ad8c15187e1514146847718923b7c08e920f2166136c779428d8cde0a320bac10318aa1da42994103819e2cec59c84ff134a120c59a848908ee2ccc59b85f7078e438a068c0690066020406280cf01a2040c14f81750eed07fe4ed8dad13b105d639881ff0dc613fc00488c3118e12044e781750ec20e34a7f429f80660204081856b018a07fc3718033010201a406780d10206068c27f8c550a7a27544a1872d18720a7c3b0838d1e76049c8d8429f928e05d68999150819f)) (q (ReplayFast.packedGroup 6 0x2ebc612870b1efa068c598468d874230945988c051a7a37140958e188cdf3cfc51842c3833e05e4161865983de0eca161c76b03a6059c0cf872702d60b0c1c489cb175e12fe612835b8e160e5c0aa89d708f20a2c64642c383a6059c0cf816b13961dac0b58c2502d61dac1bd93730cb20dec2a090dd183a154460281b9835214f40aa91eb03720b0c35b421195ca1c2c5688755249e1f6445e83af0ea24b6c56d41d382d62afa0dcc98f2349067e35f816702d61dd43b58c1903722afc0cf8a55069e12144f681ed0329067e0d1870b0e9e229c8348811223619bc0cf93b7175d067e091830b05220dec60280078e16068c1ca83af033e487c3a8835b097e1b740e994890ada001c108466f8e9e229c4ed837b090a19ba0dcc1b91831176e645838f18be176c30e8c36837314e43138abf034606e41bd8baf01b24edc065868d0e16326a0dcc16926e61cbc45388b10f8646344eb81b9193527ce30e85db192d1afe0b386bf02d627cc50a8a1703da0d3c0ca4a159e7e3e0c525846b149927ce0b589f313fb2d3424289a693e73cfc525848513111afe0b3816b0ed627cc4fe86bf166107165a6870b0aa20714504c9d716a11afe6778c1913ae10669b98f830d7e3e0c29e81a91412324c64d8495083128262a881c50ccd27f65408ad91f0627de2358ada93e705ac4e849db8e4e2ebc32880ef0c52467c740834d05e1274633089ca939300cc56049c380662ab24a9cac121ba2b1a478ca851dca29fa0b5c9c100661dd43b589d102d6254c56748ed8c520ea44fb9138805b00cc5568a7d11e223b401649558cbe28224a9c4ad0e9a0022411c03314fa2af44e18ac482d705ac019876b159d05ae4e089d102ce05ac3a6c74d0e1600cc4f98a2d075229f432b881f280241a488d80f520ce487a3a6c03312a505ae0b389c10e4e276c1c389d1036a00cc145895500da1c2c01985551392264455688ef158a207c41183411ace197c88d87c1158e1d340b584bf231e2b024edc76b13b625d24fbc5031941276e3ba89c10ed6274400489db13ee0dec4fdc03314fa2a8c4f787bd072652cc314841f230e195c230850301ea36624fbc77513821dac4e889db13eb00cc53e894f157927ce3858033145a197c56249db8012276c14589ef8066264423c8ac493b71c2c004803313b31e040198a2d0cae197ca5a8ac493a31dac4e0877513a200244ec897500662b0c3de874e93b333bc69349b7936e3e0c019846b15891ef601988b323221ef453e49d182ce00cc4c889cf8066121456149cd80661e0401984e7875220842738ac2939300cc5c38aac938b00cc9e648fb8066284c3a78393260923e60198afd11f623e4542802d156526e62aa841f23fa220c30789b90c21270e0d7865f108d00b61c9802c8e9f189c3a744e78c4e443c3a7402d805a140c27349c18ee225624bbc39300660e9c40f906927a225dca0b8b030cae03d481b940113772bbc23e8afa9373133490749b780662b0a4dac07f0596414a086c10d0281252e0b4894a81bb055429e81a303821f2c3e88851116642fc06e498f8f961f4442880dc9317068c38593b71831261e08e8abe930700cc5634981806629f24bfc033132125d60198ace92c300cc501495192a237524adcdf116ea3d6a4acc0331599255e0198955a2b6280a4a9c39314f9254670e8e0e929b331c60c494780662a424a1c943052a0a4c74949459fbe39bc14c8f8892873eb414b8e6292831644190491f8902278a31cc639123d11a62348c8492633acc1498eac924b24c46eb4469924a11ec2348c78927f07640f843c380620f0a49ec5cf0825119e65a8cb91982119c66449399faa3bac2508fdc926f051c180475f99521d7a498ce11052637fa497cfd705263e7a02dc0a523f613ec02d840a925b05cc93c49298066323a42bc0b910ad07360d791f10399249e7208e8909423a42492cc7d08ce323a491c001164e342a48fc01f0c8a03ba48ecf9f1d160a4c7eb491b9f363f4c1498e8690f321e472846f98df237ca48cc00b002a03a248bc4dd27dd245609c92f0855702e415592b692230acc95b482b826e3d9a382c13d1ecd1be672881251d491bce1e093531059015e02b90c28ddb1bb437c882a83171bcc382818b105747bc415490f852203a2486c515138120e60288838921739a473d82471bad24266f9812b1ca1240e27884fb210523ae28990aa91d3145493548d583e6234e0b781e491a332740198b0e919f07cc35848c783e62bd2461c5ab213923067088e25052e375a45ccd351b5522be7e58ffd052a3e4a455c48b13e522a619d83028c9f22a43278fb4915322a412194c51f2522a66ff82411c2d21a609e8af490ab21544348ffb04823e7a44dcfa3052a3f6a44bc89720220fe4710489787e60fd4711486d90da405a447c13b014922366ff8e25052a3842445c88b1f1e0c3c770488b861a0c64777486990d22152442c8851f3e37fc1298f92910b2214126824f1c4522167fd82511c2d21a612482451f251bf643486fc90ef3af471a82991d5921d67cd900b05323a1a426c84d1f8121b67cf82951fad21a64348245049637fa435cead052a3aca434cf9f1c46090c7df485d892e21d242acfbf1efe093c7da484d9efe211614a8fb28107020c61b47af815604943d74843831e061c26f483d8ab628f241dd22103c9) (ReplayFast.packedGroup 6 0xcc50888fb22da281a003c7710cc22afc003876b06f62ebc068815900ce037461181a3034229546458169019603e464d41a18cfe0f440d181c90e1607049db8a4a81bb037433640f989ca46b40aa87b481bb30942a085530e16275c51880dd1839001e06881a1000e28143128ad1132a1dac57282110a15001e06881a10ed60e1c068815900ce001c6538a5518d605a411689d71935001e06881d307120a441c3830b01f2073c5298a4b14861d3c45390691022446c00341cf8a76073c0e485db0cde1d3a07cc38701a203e40e78a5281f315042a980d101f24dcc06e8c1d0c3a30120e9c7d913d627b435b89888343072409181ef034218943b584f70e5906860e4812303de1dac0d08ca7068e29520d0c1c90e9613dc346834722da0682068c77103a60e1c331815909ce025c04c876b266a00cc4dd9335006633bc14d80d1150611f4542429b80662bf423e8af081a307b499a870b072611ac06888410a2214ac1d2874f114e446c14d8750874b00cc5598a97186e0cfc35c83a523464392235c70b006614cc235874f156a2a64459833f234d14ce0198ab315e62a5c32f833f1e69139e0e983870cc614cc3b584e702f2255c4c044e7806626440198acd0066121457e80330726139a299c76b0cc600cc6c381e90a661ef454645338cc600cc299899f162e11e4a598b030cae4dec2458aee8a67361c0f48663006614cc3a689a08a67361c0f481d30716198c299847900661ec23dec0330e9a2a3a3d8c74d1609198e0e986618f862afa0e9c1d31382074c32d46258ee22b8a29fc0331545074e0e9876b07c725d461241d387c6074c693837b289a4cd40ac80990a7e2b0423e8ac28a7f1d2c3938033175e262c33143e38a7e460a0e9c34f07c60dec3308159030e07a4393867f0f621f3c38e88b10f7a074c31248b195b212144ca47cf80662ebc4c589fc8f6327ec5d789cb08f22afc38584f90abe3df445881a30f622d3c096841f091603d48198b4a8cc30dec8ad87270cfe0ecc07786610e3a2afc3de874f154a074e385937d03a5198633f87270ca200cc5d783d1233e395a1f1c3e30cc11aee4a783a9234623c2285c50b15b10f8e0f4867f0f9e27d455f86bb03d227d43938389139614cc1f146619786198244ac0331579198627c866090a72d440198a888cc345b432989f50cc11f664ee803313251f3e4fa8c048dbf260459846d1969600cc5414653932214d601989ca897f2784019899687c711e44fa8c1a8537195c91641a1948629540d08a5283a7461c29a8c3683431b4450b416b8ca6395a0acc16b157e1dc40ac419f90be113a0acc76b033e12fc0f585610ac6074c0ac816b0eea157408e87d906f62ebc0d08c2302d61dd429d829b16aa2d645a6870b07c60eec23e846b16964de45a7429b82d61dd41e8855d023a068c0b381c1191603640658c9b09ca055414d889508d632041dd93791925070629d918711621f3c0e0815513ae1b7a0d0c66d0aba04741bd8baf067a14f44c78b5516b2157c38588a71162446c3e7885314122d542aa8155051207040de83bb034203244dc844d089e2d3c28e88bb0cbe25ca4c7c55d023a30942a9870b01ba20364eb8c1c8fb331340cf466f8346229c45890690f9e4b9c0e0815513ae1f6464d44bf833e05ac2ae876b0ee2047425f837b19de13dc8b68baf18462cc44c58c248833106460c41cf98d2372c0e741c58aba04745aa8b5916ae07145a141d3833e05ac0e9866e81f3290c07c86d19a9a292c453874e8cdf05ac5188159067a0652331c53b16b22d34368870b07c512fe0cf87711899074e0f68a30833f074c0b589cb0aba1dac08e877102b205ac3ba866306f62ebc069866f033e03bc32883d11bba05ec721419f8eea00240b58771184605ac2ae876b023a198c1bd8baf0cde12fc0cf466f82d619bc0cf46638ee2067c1c4816b0cde15743b5811d13ae198a3e2c4851915198e3b5877102d61dd43e28561180a198c6128c1d0e2215440dc8c228f8b13dc2b285410cc5067e0b58abf033e1f0a396cae515a23534453874f22da2b620cfc1d3033e19b2346c1a3194e31a46a687c722da1a320cfc16b033e272a35bc61d1b96274a0cfc16b1662067c0bc81ef02d61adc1bd8baf0ed613dc0b381750fa222cc242855f22da322a35bc19f02f207bc0b587750ed60d1c633872d13e632921a3c4f7090a45b42ed422d89ca05543da91ea833f067c0b589cb131e07bc2b0815902d61dd43b580090d6e30941bd918306162cc41a38c05183a20348288d531a9a1f140a788a7045a478a4c7c159067a05ac3ba800909ee06544c4848522da292a4a2d16d1699250e4a1894491b752a47a9831f1e1d235e6f88e4f024a3a8a45ec2d104f122ee6f7923309651a3e24b868e8fb32d441ca8c6282b3074c0ac87c38aba1b763b5811c8d1b4b9464443af9c7a0b0e97d8e2e82b305640cf41cf93ae32620cfc77102d6308a0acc1d3033e05ac16193350d1a28c207cd335024614f42a0842d0e4e0e2452180e51a9a18744538a4f230e03e431091fd149903e646d88d70e4e0e24521829120a20e546a683af02b2053c3e388bb259a1f5c07c81ce8d1b150435f868d037e307235fc4ad16611a360b4855301ba05548c6913f23750b0e0e98167033e150416188410ed605ac33781ef069e272c346837b0d6f))) (q (q (ReplayFast.packedGroup 6 0xb2c46f412d9312236446e8483149640bc1d7407185d602ba016c1c500e205fc01680c515b900b655f89cb1cc221bc3d9870b09c21064357837b09fe0d3c0b79507025a0e341b0911d066e1b6c016412d82de0dec5d784ff069e001c46f80f5025905fe1928c0480e3071419280af000e07dc1988abf018a0dec5d7870b0a5e001c2708e610832219443386af21da443c3e0918700fe0d8c813816509ba17e45188155258206f40bf833d01a6426c03843319486318c568838913ba055488b848310ca317c87685e50c820e420e2d44d157e02bc192833106f62ebc24c8a4f0356071488b449986f62ebc7308865198e30642978e6110ca443c8c386210bca43b451883a782aa0e4614481bd07761ca2198c52f1486318c1c48155222e219487685e5221e06f4144918708720eec4728c5e864b0c9404b8975012e3094192c331064a2ebc17280ae86bb272c1a5c489182d0d1e04b8c2486630e44658432785220e22192c29122f90bc6297911700fe2482101c4e104050afe5a9803315150ae61d4881f114641a488d85030a0234ca146c6071599080e0aa820284fb0dec635427983464c2443290ed235a0872116c37b15a108760df81aa840751c49c441c99662475c55f40af800e1ddc04bc0af0392025a0e9c033159102be3b48097015e0e2400486e3285e19ec01981cd88ea2b120d2ca0f140d064e1d68345152102be04b82e30ed200cc3988990812f1da40e980af012e328c371862e815f025c1bd8baf068e0d3c057896d11ea12044b281bf03261abc1d240af815e025a0c9c62909021cac88181aa815f1b8c1a3834f09fe50bc0be867b0da61c1c2f88c7e812f24cc6118347015e24d46268389012e001c0f989b106be1b8c1a784ff03261c1c35786c70da60c9c1988281101208b415182b9059e0b447678f151e723db413e8f4883271bd40c9867b183611dc4e54193800e07cca6f86e3069e13fc2ac82790326087415482bf032a4a8485394d30bd24ac401381a50405064e1a78193180a537c1a78337032a44a4179809302ca0a340e64279800e07cca6f86e3069e13fc1c6829f0ec21c6c1848279043a429a13cc34f066d08b61c687610e1210642708c1c8407087c19286e70b19064e9ce8192839b1c3c0e681af96aa11d45a74193980a1c3c0c981af06b220548a387d7096d064e5aa84871695025e0e983470696064c101820112da1234464809704f217f42438962832708b4371834709fe123c1c4817d8dc605f43638192845b08b41d340af868e02bca26835d180a0dec178435d815e0d1c4b784ff02de001c5fd835d18ca06dc38f849886bb0d1c27f816f17f602bc4b786e3069e0e7c2738707064e021c905835d188a11b44ae44e78eca17f4a05443189fe1c1c357934886bb081405f8898815f001c60f834711ce05bc37184c109ce0d541c480af0387328c24689ea815f239c0578ae1091a2652057c1a90e1e14b4270854d092a0a441a78e612692218c43286af10222074876910f03861cbc38680af08620ac419b82f306ba33c430287fb08ee20fa273c007192a2b74a2680c4883314bc87a4347800e0d1c60f43cd94a212042468475090e292c1e68988868f0d1c51843cd883229221a3c76918460d1c6028abf06f62ebc88b83cd10ca331c235c1bf18310d1e1a38a308833461452643478ed20d1c0df8f8518310f3688b886521da443c602837b175e331c0d5815523764fdc00443a786f630121a3cabf222e21948768261068d0e961038201066d0d6e0fb82c2868f0a2c2408c968537445c25d88651932331c0d5428b835609860d48906845b0b848be41c980660722108c1751395074e0038c1e839f13bc1e641c9800e2b220e2ccc710c90706a23911683731c3c0d4881c81f303e450141a197521d620acc3910e220d040ab826081f30d0455640ef834605a407c40dd8f122b82068c5030e5d00b619893370e0d001e0b380d1005a001c25689b6800f00b4019800714f903463b8876b005a001c0688981006626444f7828b139d0346016895901a2001c01684f701ba25d4385803313b2273206ec033151a2a3c0f78a7f072245b435d402d805a196a065d287042900b655f855d0dba001c065802d19de2cc2016c0cb005a1dac1bd8baf01ba467c07781bd0fa222cc2af87c513d903be0aa89d7186e12144e940dd81a2001c27b80dd184a0dec5d7835b139503764d381ef090a2512065c0cb005a001c3b587270cfe1afc0e288e30831032e016876b13a23094393838926e630142a8854103722032016c0d11461001e3b580070196037407780dd02d2001c065803303920564033802d15760d044278b0d038223e43138539034107060198abb068205a486e93cd15e20e9c27591c483434f348b140ef8ee200cc55c8b17068225da016c1c90059032e0038033019603740b481c101de06840198abd0ea62b0a0e0c9c1000d03be0b48007006603bc0d0c37b03422aac9e688ec834305a4019839311da2a8a077c00700662b3c00381590a82210409980330392208c55e9401035e195c42340dd81a2258400340cb800e00cc0e480d103de1dc427b80cb01ba03bc4cf848515f503be0b480d1000e00cc0e481ef0cfe06841bd86510e3a03bc72b93cd11da46fa0d0c0330eaa0ea4410894b221e2b543a78ad281bb03440e486588197) (ReplayFast.packedGroup 6 0x3ebc14b8e648803482c03643cd8026025c87843b7876e24ca170c2e102d10ede01988ee876b25f40b442e38a264c0a05fc013040a02fa012c33503a65324113402185c605a200dc70b0cd5004e00980250042006c49a80330ae10b16162919d02d10ebe1ff840509bd0e9e468862b07210e962df8390872724a45804391990a00cc57b438f80662bca1c5c6850d063ea47e382431c590e2606f842314bd0e1e171833086bf2c6c0198a7a81ef03dc234435d937a268a053c0a71d950d6e18a8f10853701fc6c941138652044a101c29b04050d2e28f85190b92476a14dc7cd06be32e423f8cc084f3022c9ab409789f6025a08ac1150ce908ee034811c84071eb44ea41c38aee0c12096c475091a266a08dcc2f0669044e2b584b0820f3c3c1878f108193183c33e4017802e08ea062c19500820cd2057c13b0329029e18d8ec28103029c6434069810201a452380c5006602ba062c08100d200cc4a489ca810300cc60280810226041c2418033023502060898081019214c401980c51cc22194876897905ca2eba089c0c90a69041e01980c906b903dea06941081930bac04040a7891a247a040c08101ee041c05380330226120c06480c50237437460c40c9814e041c0898033019212345f741138066271c4f480c9018a437448f40a7820e01a40b7950701260d3c69b82791aee1d8c37184c109fe00cc06284e1073e22640538113093a20f42008431038503de04080f72a0a2ea40198bd70192031207bc08101ee5412053c55b257a01b462281e50a42029a07bc069069e1b3c8e3810709fe0d540b7855b2a0e0cd40e993fb012e045436783a506aa1c1c3708309004a00b42988033018a398443290ed139625e42418baf1832087c07b41158dde47ba083c03328150206019893300d2045427f8069020e06c40404115806624d204bc6e523fd01a62ce811500d2025c01987690ec6272c0048c230c6a04b460e4115822a01a404b80330b3a272c101876f184623cc35784830235080e0198c1d0c6a1dbc611412d806623cc24286af02373064255834a822b00cc034859d222e2194876855d012e054c4e58183175e182460290390eed03de8ed8d748193056c45a40978b3a157401980690c12301482c8165259641341738a6680d319a40348097207201a404b845500d20b94a82409780d200cc04b859d180a00b43678763175206a488b88650bca43b443185310a9a00cc08a859b092a046c1448711103a03241dd842f2496306204bc0330b3a301488b8865221e14c401986070e1e4ed4101872f022a06fc21b8c1880d303dc04b8033175e157482c84cb02ca13743b7859d222e219414d835b20b2132c0168399278201a4096429ba22e219414d835b80662534611429b80660a6c357911710ca1794876842d03564b0419e87070d2a0e9a096ce3d05d60d6a07bc59d00662ebc2fb911710ca43b40198f8d08d603da04bc387025a1c640da802d0aba416426e81650996244c5d486cf0b3a002401681b5073205fc0198935183a4b04243833d182e025c383412d870e16740198baf006604b460243878066308c0198baf005a15741c5838707110e2e82c84dd0eee50bc16694e6871300cc1e64387806600240e08c04837314f40dc43218d0a0c821c1c1250fa9098e13185cc87030c5c2bc437d805a43f207cc03301f10dee3af846686bf048c455434789f650d2078c0f1123104be0978798867709c4403433989ae0eda19bc02d06710cd6016833a866700b41c54331805a0e0a193c02d070d0c96223879e80d3162c03442f18e2a10ea145c02d0b5909f601694ba84f300b49884261805a41b2116c02d19e9087626786b4842f508c30f4211803a11220e9c02d066907260168332838b092c77a41bd842e071a0c9c051092501b608f806d24c905fe391928e812f17a44bd402d800e01c4016876f02fe025c019802d06fa1e041d48193093e025c0198009090e12044a98ac28327209c8a393c882ff1d8c0164097812e2afa0bac07f1ed902be23b8c1a812f02bc0168763184a025c0e4412da22e41240964097815e05d404b802d238e14c41c08baf018a398443290ed12f2272a0bad44d012d04b67c68ba9051503de7c6828a812f025c057c02d06fa301204bc02d1462445c43290ed04c22ea460e402d812e00cc0168acc812f00b4611407183a6307a016c007005a2b240038033183e00b604b802d01ee25d2016c097064a00b407b812d04fa2b945d78071015e001c17589ed03e605d41af90ed2212326a038c0f7012e25d4038412d951e00cc5ac40f7825a0dec07b81698a7e2eba07bc16901ee02bc0b48abf131606fc60e8e6110ca43b4175821082d300b44c0802d166104b6192889502fd03de1c98cb080e32afc07b837b175e01c4016852f1462445c43290ed198e04b413c817513c504b64d38b4d01a606f40aa821c81ef01c40168325015e025c1938b4314862ebc4ee816909d208b4913916f01ea03dc241838f24c63182016c02d012e25d41a3802d805a04b40e28193148e00cc4c88477158907160968949032704b401680330e1602bc003905912c213a49c4841910de1abc8c885f9032504b61928895005b00b427886d502fe06d4096816f069e06dc724819b074a0ed42fd412d82fe00b41928071157e001c0fb837b175e13c409682f106c6)) (q (ReplayFast.packedGroup 6 0x197e1398cf3020f0adc224807f020e0d9419842b99f9e401414b8e7e839b0ae40e68355064d138634a84e08427084c11241cd80660ae4566865f0ed2225401982b9159a197c371800700e20734004465f800e01c40198acf138a32c215cc00700e200cc3b18acf138a0ae2319ce61223e18ca0e6d43b039918cea1b8448895b00cc50941d18dc649d20c1c15503a2412c0c14449889212b2143c2872825112601984488ab301a455644ad805a2f5a1e6caaf00662fa2114c5b10c1d03e607c8abe821b1504086410f8b621d62086c44f089a16c4210860e8137026c0228041021e07ac086410f81360bac08782290092011430683cd006611a21e6c2eb0452026c02480450c1a043c00481dd83ba2c042388aec83bb121c23a8ae8821f0bac114809b00924cbc022860d0082003c0058549040251dc252819f081e18842d885d70bd217f428582250fbe1ec43c0800903ba0ea441288271126451c34481091cc211d457f41099626197c580409b85d608a408484fb079a043c36784ad0c82026c1a69160895b043c36787b51a3616c4113410f8cc6043c11143cd8a9208042ad860701ca18cc1c488eb0a3a10842ac83cd05621822114c4ad0eed04261148109094907760048adf08ea2b6a084c2290212152410081dd0f6a088c32c870d0846037c229470d8e1a1d942ac87b28e1b152438647b58a9200b4367870d85c61d222edcadd00d23252084c4a5021207762d882e7044d042625281eb0a92159426580070402113c22582e30bb61494386832903ba482c08485708453420c2a285b70396198c17682288f67416419847b180d201c23d6c5d50a051e7e0198069193d1e76331844a8f3308040138571009211323c8c32324151e362ca83f703891e2614380c6854f494c233411b89fe029c0ca926d04de1c1a089c4f10daa046c0e983350bfa044a148c2df01e60a9a074c29101d1179614885e48f0f0a446c846c985221b2221bc291086d0096148802481070a440414759852242d2275c29109d51d5e1488fe682d354240b445e38522178a319c63302d116b62d6816882370a4408d475385224eca0c2c29103091a3e148868e803f0a4400f4751852224623a7c29110ad1d361488d828e970a44594472d85224512374c2910dd11c76148871c8e570a4477e44b5896a05a22c2c58502d1160e2c1816889670a44259472994ca05a2391c29127c51c6e1488d9681e30a44078471185222a4a386c2911b351b9e14892b6894b12940b446dd9a4605a236dc2911b8d0846148821086d70a441b540f3852203ca35fc29122951aee1488dd2837b0a440de46b78522220a35ac29126cd1a3614888288ceb0a4462d467385222012337c2910f0d19b6148925089530a4425440a9852202a2335c2911ab919a61488b7681db0a44076436985220da2331c29122cd0fb614883ec8cc30a44a61465b85224c622fac2910be9186e148861a8cb30a4496e465185224d52326c29125c11926148936a8c8f0a4499b4645852249da0e3c291038d190614890728c770a4483746398522222231ac291211918be31d816885830b040b442b5856a05a2115c29104550ac6158816886ff0dfc0b442b3856605a215bc2b702d10aee15d816881cf039c0b442ad855a05a2154c2a902d10a861508168854f0a9c0b442a5854a05a2151c2a302d10a1e143816881c303840b44219843205a2112c2910449089e148822684470a4411142e585ca05a2312c64102d1187e1488650851f0a44147461d8c8e05a210dc21b02d1087e10f81688c1f0a44326433385220cca198c29106610bb617681688c1335d40b446078c9205a2302cb090066325a072c0e502d117ee81c816881d32464074853f01720dd22fcd4cb004d17b62b587068bcb04ec0c245db8a861d22195c32b156d173684b879c869705241b6837d0601004e009834a8b7f004c9a745ad802652c2161c0130585166e00986388b1b004c339458b802620f22c3c013107512d600984b4835b004c0d641038026040a2c2c0131a29160e009878c843b004c10e457980263fda2b8c01310bd15ae00991648abf004c2c3455980264882177c01305dd0a7e009829e8aa7004c9374551802651ea2a6c013114914fe00990b28a77004c2f645398026476a29ac013225d14ce00990f08a5f004c8ac452d80264172295c0131131142e00986448a07004c2c640278026009a280c6851c4513ae2bd8584833b130c268819c89d313a4127879089d33dfc1248f9289cf04ec227419f8026067a270c0070e861dda260c4db09961032142c28502d112de185811c89630b34162434394ce0cfc1a18a3089332d340198a8488d331fc63e8c8f08e232720edc01309be20f40ed904e814f029c23483191ca911a67af831f1e210c362348a90820f0c342c18106861b3b24765830d1d85029e0538ed888d3001c0198469172e11ec5c844938cf22a42234c007006611a45cb446d957e0cfc548446ba816513c4f34469806606ac6df8b1a862b11a46b78db5062a3682234c4691ada35e2234c30d063636a2233c4ff0e0d115697d830508d911260168aac88771e3c3ab4431856609545944311862210c47f28317200d10de0168d9e88630c4418e830f1fe90c467848ef106223bda217c31b063e3bda20cc4191db510162028f8a88333b8c14b8e3a880b) (q (ReplayFast.packedGroup 6 0x1d40aec02d056a133c26180010cc20a2c383406b80d601d415a849703f2420c28e850f089a314c40c407580ea125c0fc908302ba0cb41948818865b127424d830500e9057603a849b093a00b41824075800201d46d9815d0fbe11220aecdbb00eb1474287849703f2420c03a845302ba09f46db8d0b087209863258ac282bb1474287849703f2420c03a845302ba0ac468580750a3a143c24b81f92106114c0ae82b1000222e428780590a3a125c0fc908308a636dc21c81bd940e00cc525415d8002016424b81f92106057401684490cc206f46d78d0919d634e46d8843907ee055c52b41bd892e07e484181bd04c2055c18783bd1b49098624b81f9210634fc6a08ce108720fdc61341bd892e07e48418d1319ee055c1de415d80b222e424b81f92106280c51a83bd01b2344a03ac2b3008a125c0fc908300ea102433a806a80eb01ac000800704c209f408380590add01ae1598cf3008a000424b81f9210620646db8db926be263432c902319da22e41fb8a32800301ac13382610566011421584a91b7601ac1598267008a089c2ba82610eae0c8c03a86c900024d7c679849703f2420c40c8dc11b4634ec6dc8d29028a36dc1c0803b02f2223c676403b876200ec1e1885b105901d6290851f19f901ae133849703f2420c290851d09361344287806b00ea114c0ae8449056237dc0de832d06e60a5c00092c306c60b2c45d81e5087230dc24c865f039a36fc56c43738892126c24e830511a10cb624d849d060a23220dec449093612741838bbb1192234414b800082bb1bdc133806b065a01d60e382b480d7099c19e849703f2420c185802d06460cbc19682b502ba000403580331b8236dc40c8d0b1b4634ec0de859f172a03640a28c7b00ea52420aec5b1056a089c00685210a3e1ad4164837280d716c41138029092e07e484181fd1b6e20646858da31a7606f41d88aeb153602b40a2806b00ea0572196c50f092e07e4841851d08a61192137c02d065907e6137802d03f20cb633182b084df09bc37a84cd0986104c0fc85b70cd60cb2137c26f0e0207e413784cd09860cb4320826d08250cb60fc849724ae1474266850f09862cb4159845084df07e41378497099a130c5968dba84df07e4267826f219e1902137c62104dd0b06170909484df07e4159832c83f307e426184cd081907e63df82c10b6a19ac13782c10b6a00b41f88db71b760acc6ef8d0b0002116c05681f88583236416084cd098633cc159841102763eda46cc4c3099a10343df88d888cb36ec24b8465103230da46cc26f058200b424b88d9186e36ec232c4651a152366137802d1031234667b8d1d062e3412464cd431b9e0c5c6d348bb9b9234fc18b8da484df1334261840d099a130c137840a85831474266850f0986112c226840d0816191c16048b5949e00cc505485f9dd60a4c7704713890212344cc448390be1c4c57d447b88f62b9c244899888f7120c23d89969163255450948ab9e6620723cec3371fe22072328c6510f39229e19a88a59c0e2072451c6870d0a407244acffd052e39ea096c895025a11e4580489980fe4d7244ac12d133909267fe82491f81224e14785750b020092444cd8b1cb1196ea638f54898f0c2c32d89f083ff3d947938f691d4a1a040ff4065898e132c0324883a2ae3eda435c86b1d7921be80b8e2504a63ff2433c9311c69218e39a84b290bf1c4c06b899e90af249c14b8938909f270c55841c38446089400781c2908f00fc0ca45598ab22f8240ec9c317ad1e365768b0723ee2c422a5c54b046d19c65838ba9162116262c4881c8bdb0edc2f64455873a115226ac0310f1910de0168352855310dc15442778ce211220c5c277031512d69e084b4843b135410e4211893a0842420d24300e520fe34c82c4907b380c37344e99f261a6c34c88851ff63ff4274829919f239ea41dd0950eae071c2274829800236ec14a8d70904b34a46bf81ff1b71141e83180170a0d208e56c8ad708fe265240ec535087d20562748e04901b05240e9480780d22a52402c60b01620a0a3efcda7061e350a3ecc1b506611f5e60f8069157d1f564f3806913291f3e07c876304751f3619e88ca8f8b014c7a141a3834614c4877844887571b8c1d547c1940207ca153c351054d1ef61a8846686e30fcc01b859506e103ee21a80fa86e310d41b8430d861a11223dac8db1a063b623d9ca7b039a2a5218ac78f06290d6e7af835b1e8906ae0d58c94860300b41b3814906010de628f942106f11b163628f9913cd1b16241848113d111d60198ac4871f19fc2408475071e1eca155c0070d2a0734155848d08ea26a234ac695191e11e44f34695891a11d44f242ab8d2a11e41554469889236fc0d541dd88d200cc0ee44ab8d8a12aa3d9d33d08ea320a0d7c1af16a51c360038469039a0024003870d0d2a11c45af470d890e11d45ae4695800e2d940e68c8e8cbf001c5b181cd19090c4e03f80b9059a041c13084490ee619fc16582c70662243c2f28365008e1a54105865f06263b1476b881b1d2d1a5678e8f171d36128c6f5465f841601fc16382cb0ee619fc7508f5110363c8a155c007135607344f341a183a21dda083c2e70d2a197c15b862100fe0aac0838351067a0adc16683330ede2ea42248007001236240d08033039a2a2c54f8a888d2b0adc19889b5056d) (ReplayFast.packedGroup 6 0x3aa479683851ee905763ba801f05d205741a986d307420d5416b82d5059209bc17582e503ea01fc34c8af51c1a3de47548f7b0646201476a822f1e9d057600f815d0392089617282eb0c7a3eda0aec1c905ca0ba40ae834f0ead057616a82cf05920e3400f858f04de0b9433f886b0d3621b41a7881d0696082c35e815c83930b2413782eb05ca0ba41a7883f038e1dd4467416b865a1f5207dd2ed05920dda02dc8951f95007e00f8373003e016a052c3ad104e451c5c28e611705016e01982e91521007e07d82e5041205ac00f826f05d60ba402d834f0d321a6c35088af082a0b1c232874f1029016e07d8209003e09bc17284e90d321a6c0e486f10d361a6407d816b045a09bc17582e505d219fc052822505720fc402d8669067620941d742b985d61a643ba80fb041209bc22d4225858e33e44b841c98dfa0b1c446825110d903ee3ba869b02d6072400f826f05d60b9417480fb04de19fc7c98f9f0dee1a4c34c8fa51f463e842c985bd0c06177443e909710e2199422b8ead05a241f47bf41c982d6007c13782eb05ca0ba407d8f93069e1a4c34c81f703920ae207dc6410e961d34113802903fe07dc7b18e510d261a6c7b480fb1ec907fe1a78d012a0d072617282eb0ea209bc17481f723f637ac34c869b15ea3c64163824b1e1505ae17482e5044a05ac3b481c90eea0bac3ea823b15be11dc1be8ada83930ba440e826f05d60b940e48769130d07262ae81f30cee3c4a0b5c2e505d2089413782eb006605ac0e4855d091211dc34986990d3611d41be81f3118e3d9c78982cb058e07fa1becbc90f9211ea1a5c26f05ca3e6c34986990d360b2416a83a11f463e7c7c3886b06aa08362378df5100907263ba807082d70bac4bf410384de0b947c9820b041a040c34c88ae820709bc33f82cd05960b1c7ff8eb91f6a014c06789f90c063fec34b8ffc812f226c80e401f85d20b9419e801f103a1da4112869904de0bac3ba8103059a0b2c163816b012e21da0b5c343067a41842368847047607ca081c2e905ca007c40e826f0eea1da4112869905d611b411d88c6812f19fc34d8855012e049c4bf89ae812f39a4747881b1d19007e3ba833d003e0bac0fb833d0d3209bc04b82c902d6040c1624097867a1a6413782e506fa19ac08181c9058a21d43b4834b0596234c04b803486fb0cf400f82eb19ce541a081c33d0205025e19e83b709fe007c116869904de0bac17282e902fe15ac349869b0e0e14d41be866b030e025c16385d507d621542044097905220fc02b809712010df619e826f05d60ba492e85d505a205ac2318885081105ae17282e90e9a007c175816b09fe066c0b7877503e505ae00f82eb0eea07da00fc01f0d320bac17282e906fa1d2c0b582e905ca1d34137874b05920b2c16387691ec209bc17483c30cb60d7c4e28b7c878709bc17590530f021be401980690eea279a1bec69904de0b9405981038786007e34c826f05d60b94174877508721b1c229874b08ca007c36d81f71cba2bd41be82cb058e141408192630ad6179c2ea83e710122a44019832d135d1196229877505ca0ba43a586c704de0bac00f8e5d08ca231c13782e505d6119441487510db613fc11682e902de174437584df09860e641be44c385be19a492e446585920b2c830884703920d2c46a44538eea09bc17582e508a60b1416482cb08ca126447488d2893307cc059446584de1dd4175845b85ca07dc059445385ca0ba41de443988721a6413782e505d2113c32088a688730ba4172826f082b1d2c4534411806a3d82204cb81135a11dc5c243c385d63edc17243bd8c82113a1c0c39926250dce1748b7c86d7201c5cb432da92e1224a07431188760daa0b5c07f02d50c1e73b8e42857322b47238f1b1e3a0b2c1638e9b0e763c2a137c2e50ede0cca0c7cf2b04a209147044153831e061c2e840cd99560ae4066815312a209f473d82971f95054e066826f195600c41fb8311060e0a5c22d8fb1106e3f2c3cb84491dd20b447588125009e1ebc0a98078860f399c73582551cf600b42248673044a088c7428e3f0aee003c18b8ded05a239cc41682d31c660c1c3f98e8306aa2012188c0cd145209be6558311052e3f341378fca862332ac73e8e6b04de2252066ccab1fa23a040fe8ffd089209f4137895120060fdc2ca8311200e37dc11f82551dee3ee402884150fd20334417815107850c467fe826f20061654224802d0d5e0cb40e18310865b0fdc11f82551f720be62e185e107ee21fc440882f0f2a1a2c06b8838833b16542c98591204105764228fc080eb222c392406b80aa009a02cc9a5039a272a000c1f902ba0004134813b292a2442000c15d000201d409e806b000e01640fb406b800201640ae8cf300d6000424b81f9210636dc67688b91b720fdc52c407580ea0bac0ce407582ba01d424b81f921061474266850f0986112c2b2819d26420dea0cec00102ba0acc022807500d6067424b88b520c222620aec07500d6125c0fc90830a3a143c2298c3705f2344c2198d1680eb1a6403a815c84a70b9c0fb415d800205746d540758f7e01ac24b81f9210601d4196825306e605ec69f83f707862e744168255212e2614672437380021efc02c806b092e22d2196c15d0f7e33b203ac15d1b720ad424b81f9210614742878cf30f161134388406b80d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d941f7809102ae05240d9802682af001c687820282730bb4053c449000e07dc053412d800e0cc41b08115204e48e413a819b13bd045600382a30f8244a2084c7010dea0bac1744103889200b418a40af845e0bac37a86ff0dde1c0405783270e8a1cdc3b1822500120cc4224802d000e2ea4465878f05f204e42ad823b022a17240cd85ff29e2344409684a5071e0694583810902ae3be41a0810282730bac37a8701015e0be4016844911961e3c1938ba900120cc437f822f000e0a8c894819b03e64ca409c811511c21b742ab875e85f3112446582ab805a24da112c449005a171c465878f044a0aac49b82f885571124465802d0b020c0a112c4490602232a057c7010dea0bac0168007055613843bb87450e6e0dfc11285c705d20d9c1b080af04760c142ad836706ca1124003905909a2417c2368aa70ade32aa182c2d911a502be174836506fe02bc1ae8b21054502be174836106ce0d94016837905d20d9c1b285c706fe0024003905f1a1e0a8c057832d195607341828b7c844b001c155877706fe138438086ef0dfe1bd4175802d089208942ad823b08da232c016836506c2508465594a3154205aa112c00705561ddc27087010dea0bac224833b0f9a00241bf8365044a0cf415180af82d604f4057433d8d06250a112c449044a3ebc18e8ee2844b112418d8fe102d60a4c0f1813d04490cee17586f50e020aac27080070eee0dfc1748365195605ac09e8e5285571bbca1787630eba0aac19980070673008425342ab8ec60ccc377802128760aac004432d90020afa182c449000e0cfc038848118310bae17582b085f319f42ab84590a5108f6019823c85d700b4330420d841a2eda15bc7cd06b50a8e224800703e2029a11ec1cd14f908be34d85a90be208bc1938331056e001c1c386dd040508be2f885f30e021bfc11e822f0d3615dc01682a302d60bac182814705290bae2d585a70e020ba646584488573073455f42a3800e0dfc3bb81d100420b6433d88df0e190a560cd813f225108f62d385ab0aee1c0411e428b8ec60e82117c5a70b5615dc380822f047b11240168cad051508be224822f0e0208f42d385a50b5615dc224829511960cc401683651f7632ac09886db06090a560168701047a1a6c2d385ab0aee112400382a311960a547dd837f0eee277c22a42958b4e16ac2bb8449005a0a2e18188ca847b169c2d58449000e07c438080a6845f17cc1a142259ef60c6c78d4223859a1aca110c12d00661a52106c20d1cf20c3c742420d863a0c5c739420784ae070a0ffc3f705f1078e73882951d29072618f8ed483630b9c48782e083231474a2d828b280d063e5cb8033153905ce2248f970e7e10bc803416b802e1dca0aec207066d040e57089f715b103de1e880330e3903a60ee8008814b3af42198eba80db128449c82972025007e38c861a802f1da43ba815d01d2007c2ba826f05d60b9434c801703ee05aa00bc01f0aee03a400b81030da609bc0b9806d06121e72036c01f0ae60ba42bd80e9002e040c34d86d30d3216e419a833902e60cf4349826f05d612e403683d500860f3c1eb80f70dfa0292036c1b5073201b49de858682eb132c6b5410382ba005c174881d06a60d0c081415d802e03a42ad801f0aee15cc13782eb05ca0ba40b7815d02ea207411d846d041635c47c986990d361bc437b87031f3e527c2dc818f075e08920bac2e905d603a40ae826f05ca05bc00b801f0ae605d43a8823d0d361d4437e88550d7600fc7904175803e005c074826f0d320ba40ae82c5058e17bc1a7885482bb251c1b5401785d20b9400f85b50b560bac074817502de13fc320857b0aee0574110834f03fe074c23384d90816005c2af830882bb0ba4172826f003e16c42da85ab05d603a40ba816f09fe057400086410ab615d42b9881d0eae070c38d8223107608ec0cd840f0016003441186f1032208f44a383ef039212e408f828f1e0a0c5c7f58e751fda1ee475b4175a3c2057617482e504de007c07485ab0b6a16c42bd857502ba05ac26584dd0e0e0d4c11082c305921ac20b5d15f25020a3c358415d85d20b94175826f003e1dbc07485ab0b6a16c4320858f0af615d433f84ff02de45740ae9281051e113c5f885150a4a06c4419817503c648a4167820d24aa016c020822f0aa20ae4019816a85732b0c316848316163a22106c4ff069e1c6c0cb4175a2ba05bc27f82d503324c7c1a7823b0f01057602286e709525262074c20d05d20b943ba826f05d60cb40fa80e9103a0d4c26340e985d20b94175826f003e15d40ae820d0b621dd419681f50c8215ec11082b902ea3edc17180e882eb00d43648174865b007c10685ab0b6a0ba417286410eea0bac27f82b90eae01141a7846709ba136420581f30ea222fa15cc01f041a16ac2d882e905ca19043ba826f05d60ef40f986d905963d947288ea51ec6467c3dc420d841a1dd413782eb05ca1a6424c4225802e22aa106c20d044a007a106c2b90dee083215cc77504de0bac17288c7003e0bac17280b9121e011c34d85b8841b09bc453801f04de0bac17286d30db6207499980748393406c714824b1f8905763ba82c902ba0e841aa82d705aa09bc34d81c91ff63ffc7e5820d1d71072617282eb003e0b2416a86990d360b3c2c7867f039108be7e08ebd070a405a0e4c1f300fe) (ReplayFast.packedGroup 6 0x7ec12385c507623c0c7fe87870646407c7f7859f028a1a7c90487850c02202c3bc828e8017001c01d901704f6067c01086f5001500ee0038067047e067475e85d7049621bc7e082c71fb2008400386410f0e404c80f8f03094200ec0a28fef0646081a0cfc0070e0900b6003802d1e050676003882a832300cc573418f8e023ff20c4c0071ecd061609f8f6682ef001c100820510f105d626985571a620dea0b9c007112d017e267805e82b704c409d806482af09540b54149800e3d92089c0070d6103fe0b88057033503e61a78466818b0fe425f40b3800e02ca036c35102d500961a6816a8017005c00382c504d605ac3238661001601b43b1870101f20092036c00700160b142d5866100da1c04012406d800e0b14100817d0eed002e00382c504d605ac320844f09ee42042d582270016198411686470e021dc4012805b19de367407b80ff018a07b400382c50c823c144608e8d203e3f040bd806d048e288a062c00f00160004062906502ee17243c540ff800e15849d5931281f3001c3bb903107021b640f880ff2a0d009600b80248107001c36c4025800e09ac34681d30b56009407c83ec804b09ac34681130b56089c32086470402020c1f8830b001a224c012869d000e215c0ab4083801e002c0b5819f186e020c3b886050c56056c071925d0291056e062935d1169020e1f8830b0106009434e8157800e3c0c80f8509202505260f889830bb504e6210844a825b524c0c2406b807e02d4035411b827605aa04dc1f1013607da082c57f0aee14e430441039afa07ba080c6150c1d03fe00b800701fe061c0c484dd09b6135c26884cb00420b9ca518101081a1904081410181fe134426b84dd09960b9ca51818703120404081ce07066a270c3278b72820303fc0f684db026e0b9c461846301d103fe0c4817481f315dc2bf85fe806b00d4069c7b10f01001607f8005020103367ca863a815f495c8ab90828123001c495407f8a8a2162038c5270a36148428a836d01e5016638f861a805b0c7c7d04007800e00b421b80af05c1001e05782e1015e0ac403f802d00e20244003801700421ddc0fa86e300b250bc169880906be063c3d981cd03462882057c0710665017e266849b0f5901660388326805b01c401683b70122112400380af00660c9c02c855b02de1e7c11d806923120e744f3900f04de13fc00481d10dc612141c8805f192a056c6c086b909c631f434a94f12222143c7b981911a8d017e371849710ba107406683e700be12ac0d640cd8eb64e1202cc071000e01643bb833305c9016605780070066307c3b48009019a123402c40cd80e20ccc01040af957e08f403fc071064e0e641998007002e0ce40d0407180e201fc0104071800e194c038848d020901fe069807f0e861cdc3a2873f012200b407c81030236033405781e70f9d02be048873f0e8601fc06980f902061d1439b811b015e09f400381f702d605bc92c40af815e033208dc55b06621124003813d02d6041c65688df0cd222f2083c0011079040e07c87d90662034c39f802d000e0d8c08182cb11be079417384cb09ba084a081c36505d103e603f800703e607c4069873f012213fc23384dd052902be22480af06360c7420c40d381a60d44069807f000e094a069c07f02d604f406981e7086d034e3b7873f00fe001c0f884af0e861d1422487630012034c01984b7090211a45a691fd035d034e3d982b9000e0afc4298633150101fe19880d329ee1dbc004814906ca01fc0698123020e1d0c39f8091089200b43da8ba90cc609f416382e7059a22246c480f9086e46f4466830d02061a042ec8dfb143a3cba081cf77062e3d3207cc449005a046c89a830d0686256a03fc7450e6e041c09680f90e7e11243da810700fe02e40168757008a06c2069c1070e7e1124069810300fe02e437387b48207034c09681070e6e1d1407cc02d00fe04e41b282af1a9618ec21d40d3820e1cfc081816b04ce09f4224807f027208340ca802d000e0b2c198836311be016446b80d301f1040e0b5812d020e1cdc3a2873f0122112403f8f191a92352c78f8e470b22040c15b8f0f04b609c434f8f0b1bd6170c02882cb059a3a6c78e81250c0623142a54103805a040a0a4c07f020d04e61b282a8825b1cfc3a18107053204b4189820904ee0cc2096c3310892082ca7b82e70cf21eca08ac27102d5041e08387430e7e11247bd81c91e35041e3a187370e8a1cfc048802d0cc6041c11f8f751ac635847b8819d025a3d7413682571bf23cb409c8045022a048c91d842d0e8d04e66fc81ff1cad04b67bd8449063a3b5208ac03107ee4dba083c743012204240838f748213048c0b54107805a070c01687570e36198c3a1873f08920c1c08381091dda1d0c79682c70e86112439f802d0cc604243ab83070e8a178c3938007025a045401980d902b606aa096c7430d9904567bd8c591e9d04268108f07062e3fca083ce311bd20c5c70a410386ca18ec18840af880a078c14982991fc1029e34d82730ee5024634d87010dea0bac01680af0212024408187430ec60aac1bf8365022a05bc11d80f9014e05cc655813d020d045600382a304ea16640ca4103820602ba048c0af0122040e19982e08123042405787010dde1bfc37a82eb0e6e04b408a837f0206156c26f85fd0bd60edc09c80870336)) (q (ReplayFast.packedGroup 6 0x1340a182c501ca54543b880070c121c5430388a101ca07dc1db8583241622a41a7830282d31b3c0038607058a039402681430ee21bdc3538075079a15640f9865c82bf005c004404d800e05a40af81430c0e0b140728771000e1b3c19a83370c120d3c38a81f7009a0c220b4c1430515057e00380170286181c162815f01ca1dc40f9800902d2270c4e3848d17d9057e00381430ee215640af80750d4e381a0afc007076e1bdc0af8ff082d3001c1db8d8525fa1bdc0afc1050605055e1c58d5a828705a40a14153800e3d520a1c007076a054c37b814282a7001c30382c50bf61dc466f41439b0a2072067c687000501ae00383a10821013649682d525f501162cb82452181010699481bf1c3500b6003884c8017001c73482971f65000e001800b0ca5000e0038003203a0104003802d024e3a32020c2d91d7900b6003802d1c4a000c80e82d902523af201cc267028500b60038003203a1a4c00380391f82010400382b31f4200fc001901d059a3f640058dbb1b7a0b6475e80450dee407c0168233048a062c80b4045800e3e847fe8241033a08ca020c0070006407401c8fc1001605ac16c823f04d209d475e8fa1202e014c2cb85c3046a1fc443080090916178201cc00700060b4c80e40038006010401c800b02ad000e0038fc10082002c0b58007008a01ac712804d007209ac80b902507f2054c75e80cf1e9615a400181c482a7001c0358e25007209ac80b83f9008a054c50e8e8c82a7001c0208039008a01ac712826b204a405c26a9013009212a2022c00700d638940208039025604a47468ebd008a12a203ec17b00ed01ae0208039001601f2020c007009a00e40a98e8d00820a840358fd90c1602b413f82d10fee0af47e04041800e054c746804d0072195c0058ebd0156115c09387c51f820104712804f291206aa020c201008209640d04153856600e203ec26902d50136003807d1d7a00e411f815f017e3a340938007047e002c0b5807d1d7a00e41508fd9033e001c03e8ebd007208fc005815f031201046dd8dbd009a014c04f81531f81057e0038039031e057c0d5c2a11fb1057e0038039047e01f475e815f031e38947468125009e067e22b9488831f08fc005816a830b4a24113407d807201f40c2823f000e002c0b58e2505a23f04028806b1d1a0b2c7ec860b015a09fc7b787f6830b08fc0afc00b028705ac159407d847e00e403e80bf82360aca03ec2d1000e3a3401c823f001605ac1508fd9015a01049b0805501460fc46dd8dbd19fe1fdc418818f0492405c2039013006e10d41e0859f1ece407c0c386ec80d7001c2e280be8073001c0c28fa10cae002c03e8e2500aa01ac0af8271028604547819017203200e42cb85bd241a1f9443085df07e20fcc05180432025063e003881682bf001c7d08143202e091405f4143800e002c6dd8dbd05960b1401f818a80d7001c0c28fa11ffa01ac12080bf85a23f02035c007030a01f47128ffd033e01547d0800b1e0600e403580bf028608542d19013080e010c13a80a28287001c0c282db03563f0205fc00700d63e847818039030a01f47128ffd033e015432b800b202e40642cb85bd290a20743f087e5066a1edc43085df07e20fcc80980430b660f7c92480bf093e05e40a1815e80d7001c7d08f0300720edc0c2807d1c4a3ff40cf865700160b1401f806b0286063c80b90190b2e16f4a42881d0fc21f9419a87b710c2177c1f883f3248e404c0bc85b307be127c0af418f801606b413a87db02d6063a0d6c0070fe6425c0c2800b1fb20b4413a8fc102d652020cfc007033a3e820c7c0071ffa06bc7d0407d800e06147d08067005e01f40cf82d1031e3f047fe864f035a06be0ce820e835b001c0d5cfa1034b1f6c84b8230833f001c32b90172032165c7a0418f800e01f40c28fa105a23f040c782cb1fb1063e00382430b9a1f6c0cf933e80fb06140d282cb000e3e840c282d11f82090c017800b1fb201dc0c780a71ff901de67487ef0f2a182c028807d00ee11cc2458812834b001c7d0802f0cae002c80b90190b2e16f412883f90bbe21fc3ee948502d60c847e0825b033a3ff20c7c00702f63c0a0c2c007034a38940c281ab054a3f6475e856d0ffa21cc23790170fee1fac7d08265000e3af47e0818f0c6106ae0038657034a38940c2803f1d7a002c08d823f04ba09d480c8fc1019e182c8308fd8834b001c0c28ebd001606947db80071d7a195c00594010252115c4f280331335069600382a51fb202c42b687fb0f52068e22b87e2833f168437d901e830b001c7d081850589067618c8f02830b001c1028ebd1d1a02ac32b800b024e115c0c28e25033a405c80c83712026010c0cf8ffd049e3d2c7e0825d0343141c4d9419f8086002c1388507002e27fa0cec0071d7a3a3409380ab058e3f047a5818f8482063a0c2c0071d7a3a3409380ab000e06741218184833b001c75e8f4b030b0b1c7e0403b87ea10d499c946c8017001c01d8007033a3af40cf800b058a0b1c7e082cd203a3e8474680ab0246090c7a5400b800e061471280070016067c746819d1d7a008417386412026113c21a83f5172600cc1c14185800e0612005c007001600ee0c28e248017001c11f819d1d7a067c74680ab009e00ac01d90170b56002c7ec82a1058e0b343208661044e3f0480e9013001a) (q (ReplayFast.packedGroup 6 0xc9600b85af0152187c84c861324e600243b8839482eb16bc223832507c20e740ba86971c8905d6277861f0e22193432487410a72166c39581530aaa05d21cec3e1092e0c9422380470b5e134c1f380170c3e19243a085390e450e561c783a485fb1cf428581d305fa06ea1c5c517045a194202cc5390715007e02c801f0eed0e2e2a4825881ef1dc407b43878e2217fa1c2c52710c50e0e2a4801f04b10a3e0918fb684771acc3bb420f8dc61dda0a9c15f027a04ec0c484930292000c3418245059a044c01041498856083c128824d02921c040a941d184760744121828e87031c04184437f925a17e21bec655015d022e045835c86f70ad4227437987ca0d721bbc4f506b90206362808119090dd65a78033150d0dce0f4938c86e3198c0fc822d10050dbe26490c486db13eca6641f9892e07e4841431f835a083c18f81fa86d702641ae43678d4a1aac0e9436582e60d8e207835c813b02741ae4361a2ae0d721afc41f24e60d764e48c168037493c1ca801a86b714540da80f2812f0adc22b809686af05b40cd419198ee1204243819086a7099403b825a869b15d42be434b8ace200a1a1c5290e7212ca066c54d0ad61ef2003c007019904160038104814b001c0524341800e230202dc00700b5077e00381de867f001c42f433d800e1a8a07dc00701f50cee00388548673001c48e4337800e20a2199c00711190cc60038876812f001c04b432d800e228a193c00712490c86003886c863b001c394431b800e242a18ac00706ad0c4e00386088623001c258430d800e1402184c0070c9d05fe003817e860f001c4974305800e2422181c0070df10c06003883485f3001c25a42eb800e3d1a174c0071e090b960038f3085b7001c1f642c5800e3fc2161c00720310afe0038e06857b001c9e042b9800e244a03ac00700e90ade003886a8563001c28642af800e4c4a155c0071cd10aa60038f7e8547001c6b94295800e3432147c0071afd0a2e0038e8a84ff001c7e2427d800e3a2213bc0071d7509be0038ff884db001c7104265800e3f5212ec0071ec5096e0038fbc84b3001c3a44257800e4052129c0071c4d093e0038e8e8497001c75f4249800e3ffa122c0071ed109060038fc2847b001c770423b800e35c2119c0071f4508c60038f86845f001c72f4225800e3e72109c0071f35084600382c4841f001c789420d800e37fa105c0071f25081e0038e408407001c77541ff800e3bfa0fdc0071d9907d60038d8c83cf001c74c41e3800e379a0eec0071c2507460038cec839b001c6ac41cb800e0dd20e4c0071c3d07160038e228387001c71441b1800e40020d7c0071f4906b60038f6a8357001c6eb41a7800e3aba0d0c0071f6906760038e088317001c7734189800e37ca0b4c0071d8105760038eac8287001c71a412d800e0dba06fc0071f65034e0038fd6819f001c73640a7800e3f72036c0071f9501360038e10807f001c6f04035800e3ae2012c0071cf5008e0038e16803b18a4001400f80961b3c05386430c6e01342a487350ee2009400e8023001e127419a80cf039615ac381834f00da241408a850307ce162a012c04b0d9e0cd4003804d007e063c00b876300121dc405387350c6e012c1168701004a247406f812d00da45d434281df05ae19f42e7891b068e53a401a8803010a15e2036c04b002e00241a7804d01be00943b8806d0c1a0772036c007002e1d8c0048771014e190c025804d07be010c0ee9403022201b416b81410a16246c0f884bd01a504b60df804a81bf1b3c0ae403f876e029c00b80090ee2012c367804d007e0cd4012857101e2077201fc6370c8615ac22386cf007e1c0419a403f89f603e4383840f08160d3401f812d01be42f208ac1f10285042e0038866819f08b41088336814f0134053804b009a1b3c0128334814f001c0b4406d883e4b5a025c0070096013403680090c7e21a441f408d800e1bf2036c771000e01b4162873d103a381c003806d0cfe0134380891d0d0a001c02681df058a1cd4053808d05ae1862046c007009a077c380891d058a1cd431b818f00961d8c1db85490afe19f417382d305b2107c91a858d034e0d4c04689250dfa0fe45cf8b1d29662df2053c007009a1d8c16b8035123501b6003881d009a01b405387331c0e000c380868710d9029e003806d009a19fc3b185491e62033c436406d8e7a110439a804b103a0edc026813b00da155c085818b0ae101b633f81dd000e111c39e840f0e02381a025c04d03421d8c40e819d0e7a0454053804b088e18fc036855d096e001c2078897158101b699780a7022a01b4003840f03ee11ac019889712562baa025c1a1009a012c03681f70311012e0d0804d014e04540ce87350e7a190c31b863f103a1d8c1db85490aba434425b804b000e2474004868503be0b5c16c891b018a49a41ef85370a4a0dd42c388970eaa1b42062cc9109ea24f433e404b800e01340ce81a1014e247408a863f00960f2c004868503be0b64492819f01890686003819d0e7a22920cfc007124a04a4433419d800e2074026819d10da029c7038007009a067437a886c833b005c0678008831f001c491418b800e08447f84189828601320b4c8690589050e0038878809b1d8c026406b8bee2af2026c007009a050c30382c501ce0edc0b482c300d505a600381690c0e) (ReplayFast.packedGroup 6 0x1c04124401f8cc208b400585b104d6089c00080150eb2230c2e387410c1a1d8ca77905e801b10b409286530156013c01586570346115ca0187a70f4a1fac418879b01b600cc4b589670efe00342e28236801b096c0c583f5029e0efa003c005009e002c2d88621006e0804104801504f618547868d19053a18343ff889105920b9c7058227001a002435a83650eda175c2a980070b7618d403f868908ae068c3d387eb188208dc180400b802a0d9434d8003002a002c22780f68017002c13582cb059216ac113800d059a005400f86b305ca14440048003089e0e9c230838e8017000c01b8005002a002c028805300620134135816b02460ba444e83f5106e1e5c03c817b0e02016a026c0150006014c01b800b000a28a4026405384fa0a5c132404d81a60a5c145403784aa00541b285ab0309001600a81ab018a0d04193804d040216c405680d7024600dc0ce8255038e078c18582d304a6182c00b82cf05a2072401f80530652070c05487a70fee20141aa83651736115c14f906318e20012054c1e3002a09b441884352159014e02681dd028a0c5414187f90f060bd201bc0d7018a01341a08327035605340ee805303c6070c34f801504da167c2d883b1006e051418b80fd094210b406c816101521eec129860b10f5014e0a681dd01ae06ac062804d015a07f41938341002a09b41d880370852078c0118145061e0544029803f026e06220a8c7850fde202ca398236829b03141938015029a0ca43308364829b0314193834103c6035c026801504da06ac21a80fd802a09b40e184a1024602b42d88037215a20b441b87a30f42036c0c4813706ca00fc34b826b00a603f4004822708e2115c1ae8253039e1d643b883b881af06ac062804d015a0c9c00a826d0ca605ac06b823f04d609540e2819d0b86053401f82d905aa094c305907d0fd2422c417828306aa054c18a414d818a0c9c0b5826b038a09540ce85c3002a09b42ca8267004608fc0d5865301ae013405681fd076200dc83580530fd21fb4417877d101e0f140f1814d02a20d220a9c63903c642b40e140c5802a09b40d58037059600fc01c82cd058e094c0ce80c502d608fc1358273041a008c2d181079a0e0c640f140c5859600fc163819d00a60b3412985c5035602ac0918457030203f201cc365002b005400180c50ca605ac01c815303560d0414c820d04aa041a0a9c039018a00540a98174832704ac3294175800605ac1088255001609ac32980cf02560b64145824f058625020a9c039018a194c00a8003058e041e16682cb020d046618c8206820f033c0d58253033a1cec01f40cf825204ac0a1403980720314023801520c2194c19981290c8a0ada01cc119088a005c02380c5002a33cc01c86630716054c4af80cf1106158c862810704021c1c29a861705860022067c153023216dc3318cf30402005c00a80cf12061b3c36390c50eee14d429782810d660b24a1f415386ba031403ec01700f904667db80c5802e0312067c01501e6033a087c00305860b343438320818b029c0624103859a02f2079c641009216dc133826b264a096438b836d0bd9033e320826704d6240c06f40c58052002400a800306221a0c05ec24f053208ca053c2e702a50056053801480530b9c3204015817a00a400a801702ea16bc30f87590c1e0f1c1e980cf05ce031206fc7f50eed033e1938253044e09ac1868008818b0d74320834d07f20ce205ec015002e029c30f865300120f1c245835c814f2ea400a4029802a005c2d78d19078e0d74014807d8ca60196245800880530b1c173864100f9005600b81750b5e00541ae908307be0f640148443087a019416380090916194c173807d892602341c0849280cb0d74007832707f21d4c35b8759067253941a681df213e0cf411f806100ee01940bd833f040d01de06f82930555019603b80cf040604ac0c985a10dea029a030c23d046201f4154405d852a07d414982a2802b005c0ba85af064a110c1c2801506e201742498061058e0ac40e8880280c30dc41d2800f137d017617384430b5e005c1c2843d098a05d4329816b060a4d141d28803040a18541ce4015864a0f2c21e8443002e05d42d7801500ba194c0b58305047e018416c82cb05a2075c0ef832703de04ac0bc80cf045e0aac017807680c3194c182816b070a0184080819e80c3146c290800f040a03cc29f82390205017600a851b0a4216bc00b832508860e140ba805d02820184007820501e60d6c2bc82c707d2496c3b881f080c305d42d78017064a110c00a805d028240f40048385079610f427581010eb2042c0ef84570d0a0ce41fe84030bfa05d4193851b0a42124c37787011276076c19e830906ea093416792a700c2084c29f8c7080bb0e141658137001e41943ac877705aa1aca00ac5af002e0c942218385079605d4113822b04d6257c00a810f02024dec03282e7017a146c29081750b5e194c18281d706da0172032c10f04d6099c12a82e70ca60c0c16f81d903de497483c401584d6257c133825504021cf440680c506de142c21f8015004e02f40d982e70a3614843298303052207cc3b383a0802b005413c82fd02320192062c637018a0eb413c40c5804e02f40d982e70ca60c0c0f9876701890eb616c8064870b147c28c8384874b0dc40c78802873b133424d853b0825)))) (q (q (ReplayFast.packedGroup 6 0x2584518404f895a2952026c969006623f2022c0070d1d00fe0af8ba9007e19fca82403f89e20e6c37182bd28760eac8a8838e807b00cc3eb86de80430084329403b807637640938de2807704a40958e3680732ea492b4037850a1a9a018c73511d500b60ea802c805f1efc000402d83ae0764295402b89a20bda014c0b90bca0002003c03706ba01f40038017006e00243b8802e800f005c003802b00720b34014802d05d60cb40044029800e0e2401c8383006e00c401485b5089e04e448685f5110e0ca407d40398056001c01b835d001e00e4134803b027a0a6c01b802901e500ee007835d006205cc475802904b100e6007864109ce0d92015c007071200ac007826b19e60ef2015c6f50705001e321801700620e1439e80068053420c36b8662800f00a40008017006e04ec003855706961832014c525002e00dc014800f059a48b40034029807214943218017006e00c4014813d00564b54218880d0f3203c40ad916d01d100a629280290ed900e6292851b0a4200c470180c30eda00a4007403780720b9c01b803d00760f9c1a385e90dca190400782cd19c500f601b803907e200c424d869d0e2a0bc43618259000204fc3df803104b2003c038831f03f607340d685091006097201dc037007200ec018850b005a085a01dc201040a003a01cc037002e32443b88221001100de3b88037007200c401d9064807300c401c803b827e000201cc01700120e5401c923520c6149416682d703c200ec09d8099022a1efc041403ba46a1494291851d07ca155c0a0836901c500e600b800902220e52018c5110a92150c018801700120e547e4802e8063151c2a4803124ae150c329803906ba05ac134826b081d00e6244847f072100c63a085430a9200c401bc653002e02047cc800900661c4c1c840318a861524288801700120e540179273246a04c4188402f86ba064423e8390805b04ec000402b84ce10aa00fc1ed0ca5005623a8c1a801b13f41ae400b890a11e461a40058b96171c2314001800a000400a8cf306c900160008005059a00e4348800b022604f400282cd0d22002c199865305b204a415b400b8b4a00da002c01506ca001400a800b02d608fc139825f001a09b410682530046067401e85a30596041c01f400d801605ac12f8005002a005c1658653003e000c30a85a5213210b4094815d001a092a00fc6210252057412580a5001b09dc3f381a6800b000400a8005001a094c12b8039003e04f4122401f8b4600bc0b58fb7047e097c216824100a20fd4379400d800a00540068365002a09b401e85a3003e05ac11f827304be008c0ce81e30632069410a401f800204f40c4400d800a000400a8365001a002c0b5823f04e6097c7db842d005e011418c817b06a600bc2d183f50195003600a8365000a00040ff800b02d6097c7db842d0fce062a005c0a7000100161198015044a0014000820d00062274251882d02ba425c09882d102d600b411f8ce8800b0054112820d00020d94018823107ea00140ae813105a205ac11f827300c2082a002c04f016204a40d186530f4e04f43c9807b047e0522000c015000a00046ed80170016007c006802b044a057401d83650b4a00dc0ef843507ea02ac027812508ae068c3d387a50f5620c43c9879b10960f041df807901b612442cf84ba8077002c30a801f000a0034000802b02ba02ac00a8225002e376c1b286bf07ea10d416682330e7a068c0d787a70b3e4a32015c02b0076124a022c26f04921f9c0d0403b85ce007c0c98004805700ac00082c706121c04046402b803e0a4c0008005031e01740158251049a090c183806d04c601da015c01f000a0034000810b0526005413285a31bb600ea006c00105960b640ef82d1003e001400a8ddb06ca04ac015822505520fd41c08051001900ae149807704ca10d43f3401f803e050c168801f0286005413e8001045e00141558243008a0a2c1fb82d9049e00ac6744045800a000411782ab0486014400f8143002a09f42d18ddb05b2093c2e282350fd21fbc3ee8795042a01140b5827302320092022c12307ea01ea01bc66d001e1d6200fc0050252007a015c7f110c2011200fc653000a0004117801506ca0b9c249824d0e020092005c005002a00046ed80030422002c1fa802b0596033c00f402b80060844015812b113a20c442483f508663a9c081402b85960cc200fc331009e08bc1088003058e0b3415580bd048600362e98ce8801709f414c82248003005400580010d2e0d92000c037002a00041b2800d0e020c6a006c26b0925000601c86f5002a002c0008039001a0fc4330830b04d605ac00f842d0c3e1c9c0158435026e097200fc00b0b62000401c826b044e00540068661039e0fc4185816b003e187c61b8727005604dc048402b84ee079c3608168803f005400580390cc216c4100801f0dd20434380877703a605f416d401f800a00dc005803904d6005400684c10cc2541c2f48493061600ac10087270e021d8c3b8850b003e026c34e825d0122227a006c26b02d616c485b834d070e08a4a0180078ee203a2000c01506ca09ac249800b0cc208b413580ab000a0494329800701ea16c401b8001002a0504006872d0cde187c1c382df0e821dc407187010c22497449f401f84fe091c0d8400d800a04943298037003e00540068241048e) (ReplayFast.packedGroup 6 0x1c6438f803e81af005c2db82010a5a033402d85270a260864116804903f2035c1b08377043a01ec02e84df00f204a206bc71923b103362db8049018b06fc05240bf856a23aa002c005116102f600280dc817700143c040b1800a2bfa054c005157d025e0028b0c810f0b2c16c82e100eb077c342833880971ddc029903e807b0ddc27680a4806f002401b801d051900de3b78036801f001c00740378ee200240038727006e00f402586f701e600144278107091a2b7c3388a0d01b61dea025c009006e00f436587710ec615240538007076e021c27f804b0a461084172853300ea122c0794075813a02a2025cba90a92029c00380c50896039c2d680a502da027492c403d800a213c3b88763014e001c39383b701ae02f4058809700d61c5c098854d00960a9c01e404b800a1234245878d15be2c4c0ac8a0c807b0d44066821b119500de002884f014e001c01e804b019e031484a8037012d012e053804b1fc6425417180b08097001c152804a807b029c003803d00ea1bdc05882c5212a0b8a03ac2b300e900f605380cf018a425404b86f700e9003600684f3014900de01b804a800b00143e1803c80fb0184080407989b6061c04c40638ba2018c0368098806710842b5400581c600f43ba8009023603bc09d803301b2495c0778379007a1dd41bb807901ee0264008804700fa02ec22f8121000a1094166850304221dc49ac40bb807a1dd416c82cb08ba024e108877126c501e692b816300f24c5c05f407986f200f41bb845f0242144421382cd0aca24541084033807a03bc1bb80790aaa00cc05d811d06f2024c04a813b037a2594030811f08be144428e938d0dde210a08fc5550b7e12740b690a2823b005c00480e3023700cc08cc4791835003e15282b3001d03be07780e2817702ec07140ef807a1dd4032407981c602ec071807902f2041401e84f722da192a071c0ef01fa038a07bc37706f20462077c0010041038e08d803d01de008203cc079004200f407180ef8eea00f407b813281c700f407a83b281b3275c01e407980f2098405dc48501c501e6071848b007a050c0a28377023a0a3407780e30aaa1dac33380bb00f20eec03f80d9036a0e6418e817f057a1c84296856b00f6050206cc03301b21f2c42882891461036603581a9006646b4518407981c603bc08e828d007a1dac0a181450cce02ec24a803300f201ac9b981a901b246b408f40d9807a150429e80330f8e1f44459872f0c42477c2258c1b082e153c0dc40bb81761c2c1f140bb80660e5c0aa80ba80f306d401e8377026a150403c862f0c3a03641cc82f880f30b8c22582b90842154c03c8124828b02446b24143828600cc36a8c1c82871abc01e8377023a0a3407785550da61b1c37586f5023e05540c188ff00d605060da8399063a0be428f813500b6017404782e10253027c04c411f81de167208ec7710079046e1d9803c820301b401340ef978600f2071c167007902fe1658210817711e42458a4d023e044a05bc56509160dda01fc0170eed00f62e0803d002e1cc401f40a1893a14742908789004d004e367800701620cd438b821f002617b204bc5110a46096201ec03d00a101a60b88128807f005c01080090002121c081403d82f2170403481f1007a445c432910f002e002401f800702120a3400081c127ee121c3bb811b00d61c240448071073605dc071853f039500fe2e08021002e1cc201ec2e10b82445c432800700020a340338cc7012e01ac01f83b901de00f204bd11710ca43b4298897901e1011637190c90e0e02840294029820200a43b5810719be0e7c00085e50cd202dc469402982020a3c0148109000e011408387770d321a4c00080bf0cd20274a00809709120e4a022c045000102a602d8098808b040414787750012158c2a085550aba00a40848007017e179413a8271017602dc0a0811d021e213c054804528520afa0a0c28f0282050c37583348287001c14680090c52123c38383430005050600484cd066e111c2458094827f16c406982ac827b132c26d80948277044c1bc929282730ecc3bb405d80ba015c04c413782da066209ac07b0245044e20f8112826702e400140a380ae137c0518084803f007c6c34131800e0394062412b8c4a0022094c05d09bd049610f807f0b71048e02d809482430de42314119813246a4049411386f2117a050c1230141028e09180a2813f048c04f411182460482086c12305b9042e09181f2820f048c0fb4105824607ba044c0890ca501c6038865282070dac32940e581ca194a080c13d0ca503f609f865281f704ec32940f583d6194a079c2ed0ca503c6173865281db04cc32940e9826a194a071c2c9044503361db80cc81b7106c1954059814e016206cc6e10b11035e003810481a7001c08040cf800e1b72065c0070eb103160538a5e8187001c07640bf84d202fa05ec007076902e6003861e8163001c18940ad800e13aa055c0070ea502a600386e8814f001c30340a387e2028a052c3f107bd026e1f883da8133104c1ae409588160d72049c40d06b902461e3835c811f0f2c1ae4089811e0d72042c3ff06b9020e1fe835c810302541ae407f87920d7203ec3cf06b901ee2f4835c80f317c41ae4077880e0d72038c08506b901b6044835c80c3024c1ae405d87d20d7202dc3e706b9014e27d835c80a3)) (q (ReplayFast.packedGroup 6 0x12014c00d05850096168801b02ce000415d82b3001a0b8416c8493025e055a00fc2d90015006e0af800907f60024245813a800300240af803d0002006c01483610cd2010200dc03d00120424000826902be00340438113007e006c045808104e2007c19c868503be030c0228032803f00f40048109000209a40af800d010e044c01f80250116020404e82c9005e16bc09e852b003e00f40048109000209a40af800d010e010608983fa807f0024084800104d2057c006810e807b057c01dc48b001100e60068053012900d608280b6801b1c0401a800c806f005404f4035801233cc13581090025003e053800f019e001c0098211059a002a019c67f019100be33f80d2805b0c7403540278cfe02e2012c67f0159006e33f80aa80330d5405d40178cfe1dda00ac01901b1004e001837a801300840128021000203c401080130c82005c0048493003603f407483b3004e01fc05980cb0029004e0788493002e002401080070036113c56580ad000203f407487bf0766009c0098071027a040c1bf8115059a0b2411d40278bb2121c19c8471059a50041c940238a1e1474226401b8042006c01780228037008400d802581f6000200dc44f002e00dc0208000802b00242d7864101a601d2009c089011e0d8a005c02500160084170801700360054165806502760d8400180090926004c10880b5004e0e040ab40138016008417080170026006c00a802500ca04ec0048479009a000c249807f06c21554317856b005a0e0417080130036005401285550042005c005806506c201fc09d800908f2013431780030ad600b4018c08d092500b603b808500e6017c421402780aa21040f4811080170094009800b07ba026c2d990d08017005c010802700160022013c025002a0b2c00980170042000c08b837908ba03ac0494025802e0024010848b090a11e4246839106be0e4a011c7010019007e24580910015006e1688015802e0024010848b024211e400a4013802e0024010801309161214246808f0721004e3b8801700120084009848b011d004e00180210026011c00b80090916002c041812108ba0b2c9b182108027005c00480210086122c242848d011e002c1bc809906ee0e42006c6f5000b0afc19a881c80070b040028039051a098400b80090c4e0ad40014005802616dc0248219007a008c03380a5015e0034002822d03f21dc43b586f10e02017400d8323040204143c8802d0802009c2d68286803701ac00f828d00361b7c4a7894b009d008e011802080371dd45188b31184a00c400d83792421008e006801300660d8402480a90432124c028806f068a008c1598073004a049c01a403380261dd4004848b004100c65188b31017a006c612401f81ea0df2009c021001a041c15082b504320034159822d060a01242db836d03f2080404f805711d61b942b586e3287e1bac02c8693027100361598201009200cc00980cd00da040c2db800d043208b40fc801f02de028c45b856b005a18bc21088eb0a51007e00980cd00ee040c00f810b00620d3c93680f88063004c10c80331a42016c21182b508a1007e2db8049018a004c01985b7000a08b40fc820106c202141b9818d10861b9400f83670b0a01a200fc22d04021bac0e986a90b0a140c210852908a203840dd40138066001400980310b6e0124006801f03f2080479f822d0ed60d3ca8380bb07420d5c0b882ef007603040134031856602fa009c03f019a16dc024800d0402004c19786a506ae06540cd81710b5a23ac03c807b0b09004e01f85270a46033400b80330402004c26e817102da16b42db820100621ddc1a7846700f614ba009c5b7009200340fc801300960d3c04180de802716dc024800d04020d3c009403f856600cc2db8049001a07e41a7803f02e2066a01fc22d04020d5c0138423007e14a2034c2b311d500ce00b85490a82111428a851300660a84a0982d505b208ea019c033069e16dc0248545014a040c2a48541001a08b40fc820106ae01a2019c219069e00ca034c027041e01a2019c5b70092151405285410a2a0034100805b021605bc0cd807d1bbe052c2a285b7009200342a0805b021605bc0cd93290012110c01982d9058500ce2a0805b0216145402482010066161a02dc5b70092003409b80da8067110c2db80490a8a0294289800d045a07e410082d7059e50fc01982ff028e0d5c28186e5014500ce02d8026800b0864002802101ae06dc15982a10066144428a8541055e0c7416a810b018e036a02dc07d122e03fa019c0d7036e08b400281f92382080402485b70066031403e40338432035c0db822d000a07e48e080db00420c7408582010092009c15a82b30b6e003402d80a50c4600cc03440db8b6e01240068201004e05c40cb807d014a019c8cb40d98ad6015a06bc0050042086406b8493063a04140c4806f00a1035e01080050432043403b82b3056a0a8447481cb002e002416b82c2812304141b04067a8ba454202dc0490b6e00340b890fb065e066a01fc2b511d1001610c822d009216dc0fc82010a261c24293871f0a5a0334048805b01ae039400b88eb027e00fc1b08377003e124c10e807b09be026402e816500ce03b4a09903b004e0bec096838d000a02a406c834500a1036679a804f012e13941d140058012001405e834507461f4c2728096807f) (q (ReplayFast.packedGroup 4 0x984000c001004a004c004801b0006361c005803d013a003427c80790aaa0094002802300c5002600d8003007a002c04e84931b0e0634006833a800b000c00d8d87001606341db8005007a01b4030809d001a13e403c8555004a0004004801f01421bac051400b807a0004006836300160b8416980308007000c017801a8007057c00780090006005c06a83fa80070004008800300160b8424982d3001a0234008815f0766000417081e90076023c2b18003004a002c16682110c5e187416c82d70056156c01b80088023003c0008025089e04ac008801701aa0fec004401180020094227812b159600342a0844d0a4a00ec01c813d002213641cf876105b20792008c001004a113c095800f05c2124c2a0844d083e0ecc2b1828d03d22b2c016862f0c3a1884011855b001a00241b180390246005426c809f002243342c2802900322074a1b8821221e3b1c05888f7012d006638785350d5a006417983a9103e2084408910f01a20d62014c1190011009600082bb0036059c01480010566006c01282d305c2124c6c3800d0066063419d4033801a0232012c0010036059c15d800d0586006c01782d7004900be0b38541006a0022012c001004a0acc006802b05c20b4c249808d0036155400082b301ce0034004809f021a0ddc02e86f10dd6) (ReplayFast.packedGroup 0 0x18021000e0a34000815f004e0072001c15f090a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33650 : (runProg 6 (evenMask 217) (s33650,get4 s33650 0) p33650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h40 h64 h74 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7739 u30 30),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4899,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨Z2681,Z6785,Z2681,Z2681⟩⟩,⟨⟨Z167,Z3799,Z167,Z167⟩,⟨Z1067,(R (R Z5063 u78 78) u96 96),Z1067,Z1067⟩,⟨(R u40 Z2063 40),(R Z5760 u96 96),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨Z2841,Z6997,Z2841,Z2841⟩⟩,⟨⟨(R Z325 u23 23),(R Z4168 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1301 u91 91),(R Z5173 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 Z2300 45),Z6050,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7260 u30 30) u74 74),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4716,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1563,(R (R Z5356 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u113 Z2515 113),(R Z6368 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3322,Z7406,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7828,(R u65 Z30 65)⟩,⟨Z929,(R Z4942 u96 96),Z929,Z929⟩,⟨(R u109 Z1924 109),(R (R (R Z5668 u27 27) u91 91) u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R Z6849 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨(R u88 Z1122 88),(R Z5087 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2175,(R Z5782 u96 96),Z2175,Z2175⟩,⟨(R u49 Z2908 49),(R Z7057 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z348,(R (R Z4424 u27 27) u91 91),Z348,Z348⟩,⟨Z1334,Z5211,Z1334,Z1334⟩,⟨(R u109 Z2324 109),Z6112,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3150 109),(R Z7307 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z618,(R Z4767 u78 78),Z618,Z618⟩,⟨(R (R Z1621 u91 91) u96 96),Z5391,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u49 Z2531 49),Z6494,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3380,(R Z7457 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,(R (R Z5001 u27 27) u91 91),Z991,Z991⟩,⟨Z1979,(R (R Z5687 u27 27) u91 91),Z1979,Z1979⟩,⟨Z2776,(R (R Z6908 u30 30) u74 74),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4001 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1140,Z1140⟩,⟨(R u43 Z2225 43),Z5828,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2972 u60 60),(R Z7143 u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4493 u27 27) u91 91),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1425,(R (R Z5257 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u109 Z2357 109),(R Z6214 u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3198 128),(R Z7329 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4811,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1754,Z5463,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R Z6594 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,(R Z7535 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5031,Z1023,Z1023⟩,⟨(R Z2046 u104 104),(R Z5710 u96 96),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2801,Z6939,Z2801,Z2801⟩⟩,⟨⟨Z283,Z4092,Z283,Z283⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5153 u78 78) u96 96),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u43 Z2243 43),(R Z5962 u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7193 u30 30) u74 74),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z484,Z4540,Z484,Z484⟩,⟨Z1493,Z5285,Z1493,Z1493⟩,⟨(R u128 Z2477 128),(R Z6278 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3263,(R (R Z7362 u16 16) u30 30),Z3263,Z3263⟩⟩,⟨⟨Z774,(R Z4859 u96 96),Z774,Z774⟩,⟨Z1782,(R (R Z5593 u27 27) u91 91),Z1782,Z1782⟩,⟨(R Z2652 u60 60),(R Z6739 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3493,Z7628,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7771 u30 30),(R u1 Z18 1)⟩,⟨Z883,(R Z4914 u78 78),Z883,Z883⟩,⟨Z1883,(R (R Z5655 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u49 Z2693 49),(R Z6797 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨Z1077,(R Z5067 u78 78),Z1077,Z1077⟩,⟨(R u40 Z2067 40),(R Z5766 u96 96),(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7002 u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z331,(R (R Z4205 u27 27) u91 91),Z331,Z331⟩,⟨(R Z1306 u91 91),(R Z5179 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2311 45),Z6062,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,(R Z7288 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z597,(R Z4741 u96 96),Z597,Z597⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5361 u27 27) u91 91),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,Z7420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z933,Z4982,Z933,Z933⟩,⟨(R u109 Z1936 109),(R (R Z5673 u27 27) u91 91),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2749,(R Z6854 u30 30),Z2749,Z2749⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1126,(R Z5098 u78 78),Z1126,Z1126⟩,⟨Z2195,Z5789,Z2195,Z2195⟩,⟨(R u113 Z2934 113),(R Z7064 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4468,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u109 Z2328 109),(R Z6134 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),(R Z7313 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4777,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5437,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),Z6526,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,Z7479,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,(R Z5012 u96 96),Z998,Z998⟩,⟨Z1989,(R (R Z5692 u27 27) u91 91),Z1989,Z1989⟩,⟨Z2780,(R Z6918 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z247,(R Z4010 u96 96),Z247,Z247⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u107 Z2229 107),Z5843,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R (R Z7177 u16 16) u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4497 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5267,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2363 109),(R Z6234 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R Z7345 u16 16),Z3209,Z3209⟩⟩,⟨⟨Z724,(R (R Z4838 u27 27) u91 91),Z724,Z724⟩,⟨Z1769,Z5486,Z1769,Z1769⟩,⟨(R u113 Z2603 113),Z6646,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,Z7558,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3761,Z146,Z146⟩,⟨(R u88 Z1027 88),Z5040,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u40 Z2051 40),(R Z5715 u96 96),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2819,(R Z6950 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R Z294 u78 78),Z4116,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z5158 u78 78),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 Z2249 43),Z5980,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),(R Z7217 u74 74),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4562 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨(R u49 Z2491 49),Z6298,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7367 u16 16) u30 30),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z810,(R Z4864 u96 96),Z810,Z810⟩,⟨(R u107 Z1819 107),(R Z5598 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2662 124),(R Z6760 u74 74),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3500,(R Z7697 u30 30),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7777 u30 30),(R u65 Z22 65)⟩,⟨Z905,(R Z4919 u78 78),Z905,Z905⟩,⟨Z1887,(R (R Z5659 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z6809 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z181,Z3827,Z181,Z181⟩,⟨Z1095,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1095,Z1095⟩,⟨(R u40 Z2071 40),(R Z5770 u96 96),(R u40 Z2071 40),(R u40 Z2071 40)⟩,⟨(R u88 Z2873 88),(R Z7007 u30 30),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4268 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1311,(R Z5185 u78 78),Z1311,Z1311⟩,⟨(R u109 Z2315 109),Z6072,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3121 45),(R Z7297 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z610,(R (R (R Z4756 u27 27) u78 78) u91 91),Z610,Z610⟩,⟨Z1576,(R Z5373 u96 96),Z1576,Z1576⟩,⟨(R u49 Z2523 49),Z6422,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,Z7442,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z4992 u27 27) u91 91) u96 96),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1953,(R (R Z5678 u27 27) u91 91),Z1953,Z1953⟩,⟨Z2756,Z6879,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1132 88),(R (R Z5117 u78 78) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2205 u74 74),Z5794,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2952,Z7097,Z2952,Z2952⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4472 u27 27) u91 91),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1351,(R (R (R Z5248 u27 27) u91 91) u96 96),Z1351,Z1351⟩,⟨(R u45 Z2333 45),(R (R Z6170 u16 16) u74 74),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7318 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4791,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5445 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z6550,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,Z7491,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z5017 u96 96),Z1005,Z1005⟩,⟨(R Z1993 u104 104),(R (R Z5697 u27 27) u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2784,(R (R Z6923 u16 16) u30 30),Z2784,Z2784⟩⟩,⟨⟨Z258,(R (R Z4074 u27 27) u91 91),Z258,Z258⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5138 u78 78) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u107 Z2234 107),Z5853,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2986 124),(R (R Z7181 u16 16) u74 74),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z469,(R (R Z4506 u27 27) u91 91),Z469,Z469⟩,⟨(R u124 Z1459 124),(R Z5271 u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7350 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4842 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,Z5499,Z1774,Z1774⟩,⟨(R u113 Z2616 113),Z6696,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3458,Z7593,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨(R u88 Z1032 88),Z5047,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u40 Z2055 40),Z5737,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u87 Z2828 87),Z6969,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u88 Z1253 88) u96 96),(R Z5164 u78 78),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6000,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7244 u74 74),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4596,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1514,(R (R Z5340 u27 27) u91 91),Z1514,Z1514⟩,⟨(R u49 Z2505 49),(R Z6314 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7379 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4870,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1837,Z5617,Z1837,Z1837⟩,⟨(R u124 Z2668 124),(R Z6769 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3506,(R Z7703 u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3609,(R Z7788 u30 30),(R u65 Z26 65)⟩,⟨Z920,Z4932,Z920,Z920⟩,⟨(R u45 Z1892 45),(R (R (R Z5664 u27 27) u91 91) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z6840,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z185,Z3843,Z185,Z185⟩,⟨Z1114,(R Z5081 u78 78),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5777 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u88 Z2881 88) 128),(R (R Z7044 u30 30) u74 74),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4323 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1321,(R (R Z5196 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3141 109),(R Z7302 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4760 u78 78),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u87 Z1612 87),(R Z5380 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2527 49),Z6436,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z968 87),(R (R Z4996 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1962,(R (R Z5682 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2769,(R (R Z6901 u16 16) u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1136 88),(R Z5125 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u43 Z2217 43),Z5807,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2965,(R Z7128 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z390,(R (R Z4486 u27 27) u91 91),Z390,Z390⟩,⟨(R Z1358 u74 74),(R (R Z5252 u27 27) u91 91),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2337 45),(R Z6194 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3189,(R Z7324 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u109 Z664 109),Z4795,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5449 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z6582 u30 30),Z2574,Z2574⟩,⟨Z3418,Z7527,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z5023,Z1018,Z1018⟩,⟨Z2034,(R (R Z5703 u27 27) u91 91),Z2034,Z2034⟩,⟨Z2789,(R Z6929 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z267,(R Z4082 u96 96),Z267,Z267⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5149 u78 78) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u107 Z2238 107),Z5868,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2997,(R (R Z7186 u16 16) u74 74),Z2997,Z2997⟩⟩,⟨⟨Z477,(R (R Z4511 u27 27) u91 91),Z477,Z477⟩,⟨(R Z1489 u30 30),(R Z5276 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6260 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 Z3241 128),(R Z7355 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z753,(R (R Z4847 u27 27) u91 91),Z753,Z753⟩,⟨Z1778,(R (R Z5589 u27 27) u91 91),Z1778,Z1778⟩,⟨Z2647,Z6723,Z2647,Z2647⟩,⟨Z3467,(R Z7601 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z163,Z3773,Z163,Z163⟩,⟨Z1039,Z5056,Z1039,Z1039⟩,⟨(R u40 Z2059 40),(R Z5754 u96 96),(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨(R u87 Z2832 87),Z6990,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z318,(R Z4157 u78 78),Z318,Z318⟩,⟨Z1279,(R Z5168 u78 78),Z1279,Z1279⟩,⟨(R u107 Z2275 107),(R Z6036 u74 74),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3092 124),(R Z7254 u74 74),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z565,Z4676,Z565,Z565⟩,⟨Z1518,Z5351,Z1518,Z1518⟩,⟨(R u113 Z2509 113),Z6342,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,(R Z7392 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4878,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1856 40),Z5631,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u124 Z2672 124),(R Z6775 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3522,(R Z7734 u30 30),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z7750,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,Z5652,Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6786,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z172,Z3800,Z172,Z172⟩,⟨(R Z1068 u23 23),(R Z5064 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 Z2064 40),(R Z5761 u96 96),(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨(R u40 Z2843 40),Z6998,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4172 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1302 u91 91),(R Z5176 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 Z2301 45),Z6052,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7261 u30 30) u74 74),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4732,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5357 u27 27) u91 91),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),Z6372,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,Z7408,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z4946,Z930,Z930⟩,⟨(R u109 Z1925 109),(R (R (R Z5670 u27 27) u91 91) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2736,(R Z6851 u30 30),Z2736,Z2736⟩⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,⟨(R u88 Z1123 88),(R (R (R Z5090 u27 27) u78 78) u91 91),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2177,(R Z5784 u96 96),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z7058 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z4450,Z353,Z353⟩,⟨Z1335,Z5214,Z1335,Z1335⟩,⟨(R u109 Z2325 109),Z6116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3151 109),(R Z7309 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4769,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5408,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u49 Z2532 49),(R Z6498 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R Z7458 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5002 u96 96),Z992,Z992⟩,⟨Z1986,(R (R Z5688 u27 27) u91 91),Z1986,Z1986⟩,⟨Z2777,(R Z6913 u74 74),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4002 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1141,Z1141⟩,⟨(R u107 Z2226 107),Z5830,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2973 124),(R (R Z7173 u16 16) u74 74),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z406,(R (R Z4494 u27 27) u91 91),Z406,Z406⟩,⟨Z1427,(R Z5258 u96 96),Z1427,Z1427⟩,⟨(R u109 Z2358 109),(R Z6218 u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3199 128),(R Z7330 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4812,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1755,Z5473,Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6616,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3437,(R Z7536 u30 30),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,Z5032,Z1024,Z1024⟩,⟨(R Z2047 u104 104),(R Z5711 u96 96),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2804,Z6943,Z2804,Z2804⟩⟩,⟨⟨Z286,Z4100,Z286,Z286⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5155 u78 78) u96 96),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u43 Z2244 43),(R Z5968 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7198 u74 74),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z485,(R Z4554 u96 96),Z485,Z485⟩,⟨Z1494,Z5287,Z1494,Z1494⟩,⟨(R u128 Z2480 128),(R Z6280 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7363 u16 16) u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z775,(R Z4860 u96 96),Z775,Z775⟩,⟨(R u43 Z1789 43),(R (R Z5594 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2653 u60 60),Z6740,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3495,(R Z7688 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7772 u30 30),(R u65 Z19 65)⟩,⟨Z894,(R Z4915 u78 78),Z894,Z894⟩,⟨(R Z1884 u104 104),(R (R Z5656 u27 27) u91 91),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2694 49),Z6801,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z177,Z3818,Z177,Z177⟩,⟨(R u87 Z1082 87),(R Z5068 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u40 Z2068 40),(R Z5767 u96 96),(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨Z2867,(R Z7004 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z333,(R (R Z4206 u27 27) u91 91),Z333,Z333⟩,⟨Z1307,(R Z5181 u78 78),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R Z6066 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),(R Z7293 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z599,Z4743,Z599,Z599⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5362 u27 27) u91 91),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2520 113),(R Z6414 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,Z7421,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z4985,Z934,Z934⟩,⟨Z1939,(R (R Z5674 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2750,Z6858,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z5101 u78 78),Z1127,Z1127⟩,⟨Z2202,Z5790,Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R Z7066 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4469 u27 27) u91 91),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1344,(R (R Z5235 u27 27) u91 91),Z1344,Z1344⟩,⟨Z2329,(R Z6136 u30 30),Z2329,Z2329⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7315 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4779,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5442,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6534 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3390,Z7480,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3696,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z999,(R Z5013 u96 96),Z999,Z999⟩,⟨(R Z1990 u104 104),(R (R Z5693 u27 27) u91 91),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2781,(R Z6919 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z249,Z4048,Z249,Z249⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u107 Z2230 107),Z5845,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2983 124),(R (R Z7178 u16 16) u74 74),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4498 u27 27) u91 91),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1453,(R Z5268 u96 96),Z1453,Z1453⟩,⟨(R Z2381 u78 78),(R Z6236 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3211,(R Z7346 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4839 u27 27) u91 91) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,Z5489,Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R Z7588 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z151,Z3762,Z151,Z151⟩,⟨(R u88 Z1028 88),Z5042,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u40 Z2052 40),(R Z5716 u96 96),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u87 Z2820 87),Z6961,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z295 u78 78),Z4120,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z5159 u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u43 Z2251 43),Z5990,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7218 u30 30) u74 74),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4563 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1500,Z5306,Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6300,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7368 u16 16) u30 30),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z812,(R Z4866 u96 96),Z812,Z812⟩,⟨(R u107 Z1827 107),Z5607,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2663 124),(R Z6764 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3501,(R Z7698 u30 30),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7778 u30 30),(R u65 Z23 65)⟩,⟨Z906,(R Z4920 u78 78),Z906,Z906⟩,⟨(R Z1888 u104 104),(R (R Z5661 u27 27) u91 91),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6830 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z182,Z3829,Z182,Z182⟩,⟨Z1101,(R Z5077 u78 78),Z1101,Z1101⟩,⟨(R u40 Z2072 40),(R Z5773 u96 96),(R u40 Z2072 40),(R u40 Z2072 40)⟩,⟨(R u128 (R u88 Z2875 88) 128),Z7031,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u87 Z340 87),Z4284,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1315,(R Z5186 u78 78),Z1315,Z1315⟩,⟨(R u109 Z2316 109),Z6074,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3134 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z611,(R Z4757 u78 78),Z611,Z611⟩,⟨Z1582,(R Z5374 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z7444 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),(R (R Z4993 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u40 Z1955 40),(R (R Z5679 u27 27) u91 91),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2757,Z6891,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1133 88),(R Z5119 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2206 u74 74),Z5797,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z2953,(R Z7098 u30 30),Z2953,Z2953⟩⟩,⟨⟨Z384,(R (R (R Z4474 u27 27) u91 91) u96 96),Z384,Z384⟩,⟨(R Z1354 u74 74),(R (R Z5249 u27 27) u91 91),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u45 Z2334 45),(R (R Z6172 u16 16) u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3185 128),(R Z7321 u16 16),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4792,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5446 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),Z6554,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R Z7492 u30 30),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,(R Z5019 u96 96),Z1009,Z1009⟩,⟨Z1994,(R (R Z5698 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2785,(R Z6925 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z261,(R (R Z4075 u27 27) u91 91),Z261,Z261⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5140 u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u107 Z2235 107),Z5856,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2987 124),(R (R Z7183 u16 16) u74 74),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z471,(R (R Z4508 u27 27) u91 91),Z471,Z471⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z5272 u96 96),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7351 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4843 u27 27) u91 91),Z750,Z750⟩,⟨Z1775,Z5504,Z1775,Z1775⟩,⟨(R u113 Z2617 113),(R Z6715 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,(R Z7597 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3767,Z160,Z160⟩,⟨(R u88 Z1033 88),Z5049,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u40 Z2056 40),Z5746,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u87 Z2829 87),Z6982,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R Z5165 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2272 107),Z6016,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3087 124),(R Z7246 u74 74),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4616,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1515,(R Z5342 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2506 113),(R Z6316 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3304 128),(R Z7381 u16 16),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4871,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u40 Z1849 40),Z5619,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u124 Z2669 124),(R (R Z6770 u16 16) u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3517,Z7714,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3611,(R Z7789 u30 30),(R u65 Z27 65)⟩,⟨Z922,Z4935,Z922,Z922⟩,⟨(R u45 Z1904 45),(R (R (R Z5665 u27 27) u91 91) u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2725 113),Z6843,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z186,Z3847,Z186,Z186⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z5082 u78 78),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5778 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u88 Z2884 88) 128),(R Z7053 u16 16),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨Z344,(R (R Z4324 u27 27) u91 91),Z344,Z344⟩,⟨Z1322,(R Z5198 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),(R Z7303 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4761 u78 78),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u87 Z1613 87),(R Z5381 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2528 49),Z6438,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R Z7453 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z969 87),(R (R Z4997 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1968,(R (R Z5683 u27 27) u91 91),Z1968,Z1968⟩,⟨Z2770,(R Z6902 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1137 88),(R Z5126 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u43 Z2218 43),Z5809,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2968 u60 60),(R Z7138 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4488 u27 27) u91 91),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1359 u74 74),(R (R Z5253 u27 27) u91 91),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u45 Z2338 45),(R (R Z6198 u30 30) u74 74),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3191,(R Z7325 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4801 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,(R (R Z5450 u27 27) u91 91),Z1731,Z1731⟩,⟨Z2575,(R Z6586 u30 30),Z2575,Z2575⟩,⟨Z3420,(R Z7531 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1020 88),Z5028,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2041,(R (R Z5704 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2792,(R Z6930 u16 16),Z2792,Z2792⟩⟩,⟨⟨Z269,(R Z4083 u96 96),Z269,Z269⟩,⟨(R u87 Z1186 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2239 107),Z5871,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R Z7189 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z478,(R (R Z4512 u27 27) u91 91),Z478,Z478⟩,⟨(R Z1490 u30 30),Z5277,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6264 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3242 128),(R Z7357 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z755,(R (R Z4848 u27 27) u91 91),Z755,Z755⟩,⟨Z1779,(R (R Z5590 u27 27) u91 91),Z1779,Z1779⟩,⟨(R Z2649 u60 60),Z6724,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3488,(R Z7602 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z164,Z164⟩,⟨Z1042,(R Z5057 u78 78),Z1042,Z1042⟩,⟨(R u40 Z2060 40),(R Z5755 u96 96),(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u87 Z2833 87),(R Z6992 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4159 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1286,(R Z5170 u78 78),Z1286,Z1286⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6040 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3093 124),(R Z7255 u74 74),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z579,Z4680,Z579,Z579⟩,⟨Z1550,(R (R Z5352 u27 27) u91 91),Z1550,Z1550⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,(R Z7393 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4879,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,Z5634,Z1861,Z1861⟩,⟨Z2673,(R Z6776 u16 16),Z2673,Z2673⟩,⟨Z3524,(R Z7736 u30 30),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3555,Z7759,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4911 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,(R (R (R Z5653 u27 27) u91 91) u96 96),Z1878,Z1878⟩,⟨(R u49 Z2687 49),Z6788,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z174,Z3810,Z174,Z174⟩,⟨(R u87 Z1070 87),(R Z5065 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u40 Z2065 40),(R Z5763 u96 96),(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨(R u40 Z2846 40),Z6999,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z328,(R Z4176 u78 78),Z328,Z328⟩,⟨(R Z1304 u91 91),(R Z5177 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2309 45),Z6058,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3098 124),(R (R Z7263 u30 30) u74 74),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4733 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1567 u96 96),(R (R Z5358 u27 27) u91 91),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u113 Z2517 113),Z6388,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,Z7413,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,(R (R Z4954 u27 27) u91 91),Z931,Z931⟩,⟨(R u109 Z1930 109),(R (R (R Z5671 u27 27) u91 91) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2743,(R Z6852 u30 30),Z2743,Z2743⟩⟩,⟨⟨Z192,Z3868,Z192,Z192⟩,⟨(R u88 Z1124 88),(R Z5094 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2178,(R Z5785 u96 96),Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z4452,Z354,Z354⟩,⟨Z1338,Z5218,Z1338,Z1338⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3153,(R Z7310 u16 16),Z3153,Z3153⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4772 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5410,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),Z6506,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,(R Z7459 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z5008,Z993,Z993⟩,⟨Z1987,(R (R Z5689 u27 27) u91 91),Z1987,Z1987⟩,⟨Z2778,(R Z6915 u74 74),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4003 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1146,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1146,Z1146⟩,⟨(R u107 Z2227 107),Z5837,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2975 124),(R (R Z7174 u16 16) u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4495 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,Z5264,Z1430,Z1430⟩,⟨(R u109 Z2360 109),(R Z6220 u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3200 128),(R Z7343 u16 16),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4826 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6624,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,(R Z7537 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1025,Z5034,Z1025,Z1025⟩,⟨Z2048,(R Z5712 u96 96),Z2048,Z2048⟩,⟨(R Z2810 u23 23),Z6944,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z289,Z4104,Z289,Z289⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5156 u78 78) u96 96),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u43 Z2246 43),Z5974,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7200 u74 74),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z512,(R Z4558 u96 96),Z512,Z512⟩,⟨Z1497,Z5293,Z1497,Z1497⟩,⟨(R Z2483 u104 104),(R Z6284 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u128 Z3292 128),(R (R Z7365 u16 16) u30 30),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z776,(R Z4861 u96 96),Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R Z5596 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2654 u60 60),(R (R Z6748 u16 16) u74 74),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3496,Z7693,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z7773 u30 30),(R u65 Z20 65)⟩,⟨Z901,(R Z4916 u78 78),Z901,Z901⟩,⟨(R Z1885 u104 104),(R (R Z5657 u27 27) u91 91),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2700 49),Z6803,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z178,Z3823,Z178,Z178⟩,⟨(R u87 Z1083 87),(R Z5071 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u40 Z2069 40),(R Z5768 u96 96),(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨(R u88 Z2870 88),(R Z7005 u30 30),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4207 u27 27) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1309,(R Z5182 u78 78),Z1309,Z1309⟩,⟨(R u109 Z2313 109),(R Z6068 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3113 45),(R Z7294 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z608,Z4745,Z608,Z608⟩,⟨Z1572,(R Z5363 u96 96),Z1572,Z1572⟩,⟨(R u113 Z2521 113),(R Z6416 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,Z7434,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨Z1943,(R (R Z5675 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2754,Z6874,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨(R Z2203 u74 74),Z5791,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2942,(R Z7073 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4470 u27 27) u91 91),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1346,Z5236,Z1346,Z1346⟩,⟨(R u45 Z2330 45),Z6140,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7316 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4787 u27 27) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5443 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,Z7483,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨Z1003,(R Z5014 u96 96),Z1003,Z1003⟩,⟨(R Z1991 u104 104),(R (R Z5694 u27 27) u91 91),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2782,(R Z6921 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z251,(R Z4052 u78 78),Z251,Z251⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u107 Z2232 107),Z5846,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2984 124),(R (R (R Z7179 u16 16) u30 30) u74 74),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z463,(R (R Z4499 u27 27) u91 91),Z463,Z463⟩,⟨(R u124 Z1454 124),(R Z5269 u96 96),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7348 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4840 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,Z5492,Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z6692,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,Z7590,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z152,Z3763,Z152,Z152⟩,⟨Z1029,Z5043,Z1029,Z1029⟩,⟨(R u40 Z2053 40),Z5720,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u87 Z2822 87),(R Z6962 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z296,(R (R (R Z4141 u27 27) u78 78) u91 91),Z296,Z296⟩,⟨(R u88 Z1239 88),(R Z5160 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2269 107),(R Z5994 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3080 124),(R Z7238 u74 74),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4574 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1509,Z5309,Z1509,Z1509⟩,⟨(R u49 Z2495 49),Z6306,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3298 128),(R Z7373 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z821,(R Z4867 u96 96),Z821,Z821⟩,⟨(R u107 Z1828 107),(R Z5612 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,(R Z6765 u16 16),Z2664,Z2664⟩,⟨Z3503,(R Z7700 u30 30),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7779 u30 30),(R u65 Z24 65)⟩,⟨Z907,(R (R Z4925 u27 27) u91 91),Z907,Z907⟩,⟨(R Z1889 u104 104),(R (R Z5662 u27 27) u91 91),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2714 113),Z6835,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z183,Z3830,Z183,Z183⟩,⟨Z1102,(R (R Z5078 u78 78) u96 96),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5774 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2877 128),Z7032,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z341,Z4318,Z341,Z341⟩,⟨Z1316,(R Z5188 u78 78),Z1316,Z1316⟩,⟨(R u109 Z2317 109),Z6076,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3137 109),(R Z7299 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4758 u78 78) u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1588,(R Z5376 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2525 49),Z6432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z7448,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u27 27),(R (R Z4994 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u40 Z1956 40),(R (R Z5680 u27 27) u91 91),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2763,(R Z6892 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1134 88),(R Z5120 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u43 Z2213 43),Z5798,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,Z7099,Z2963,Z2963⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4476 u27 27) u91 91) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1356 u74 74),(R (R Z5250 u27 27) u91 91),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u45 Z2335 45),(R Z6178 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3186 128),(R Z7322 u16 16),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4793,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5447 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z6562,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3412,(R Z7522 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1016 88),(R Z5020 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1995 u104 104),(R (R Z5700 u27 27) u91 91),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2786,(R Z6927 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z262,(R (R Z4076 u27 27) u91 91),Z262,Z262⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5147 u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u107 Z2236 107),Z5858,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2988 124),(R (R Z7184 u16 16) u74 74),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z472,(R (R Z4509 u27 27) u91 91),Z472,Z472⟩,⟨Z1466,(R Z5273 u96 96),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 Z3238 128),(R (R Z7353 u16 16) u30 30),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z751,(R (R Z4844 u27 27) u91 91),Z751,Z751⟩,⟨Z1776,(R (R Z5587 u27 27) u91 91),Z1776,Z1776⟩,⟨Z2626,Z6721,Z2626,Z2626⟩,⟨Z3462,(R Z7598 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨(R u88 Z1034 88),Z5050,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u40 Z2057 40),Z5749,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2830,(R Z6983 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z300,(R (R Z4150 u78 78) u96 96),Z300,Z300⟩,⟨(R Z1275 u27 27),(R Z5166 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2273 107),Z6032,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7248 u30 30) u74 74),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1516,Z5344,Z1516,Z1516⟩,⟨(R u113 Z2507 113),Z6320,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7388 u16 16),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R Z828 u96 96),Z4872,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u40 Z1850 40),Z5624,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2670,(R Z6772 u16 16),Z2670,Z2670⟩,⟨Z3519,Z7728,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7791 u30 30),(R u65 Z28 65)⟩,⟨Z926,Z4939,Z926,Z926⟩,⟨Z1913,(R (R (R Z5666 u27 27) u91 91) u96 96),Z1913,Z1913⟩,⟨(R u113 Z2726 113),Z6844,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z187,Z3848,Z187,Z187⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5083 u78 78),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5779 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R Z7054 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4421 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1323,Z5199,Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R Z7304 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z616,(R Z4763 u78 78),Z616,Z616⟩,⟨Z1614,Z5384,Z1614,Z1614⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R Z7454 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u91 91),(R (R Z4998 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1975,(R (R Z5685 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2772,(R Z6906 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1138,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1138,Z1138⟩,⟨(R u43 Z2221 43),Z5818,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2970 u60 60),(R Z7141 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4490 u27 27) u91 91),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1413,(R (R Z5254 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u45 Z2339 45),(R Z6204 u74 74),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3195 128),(R Z7327 u16 16),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4802,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1742,(R (R Z5452 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z6588 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3432,(R Z7532 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1021 88),Z5029,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2043 u104 104),(R (R Z5707 u27 27) u91 91),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2793,Z6936,Z2793,Z2793⟩⟩,⟨⟨Z270,(R Z4084 u96 96),Z270,Z270⟩,⟨(R u87 Z1188 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2240 107),Z5956,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),(R Z7191 u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z481,(R Z4514 u96 96),Z481,Z481⟩,⟨(R Z1491 u30 30),Z5278,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2435,(R Z6268 u16 16),Z2435,Z2435⟩,⟨(R u128 Z3246 128),(R Z7358 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z772,(R Z4849 u96 96),Z772,Z772⟩,⟨Z1780,(R (R Z5591 u27 27) u91 91),Z1780,Z1780⟩,⟨(R Z2650 u60 60),Z6727,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3489,(R Z7603 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R Z1064 u23 23),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u40 Z2061 40),(R Z5756 u96 96),(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2834,Z6994,Z2834,Z2834⟩⟩,⟨⟨(R Z323 u23 23),(R Z4162 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1287,(R Z5171 u78 78),Z1287,Z1287⟩,⟨(R u107 Z2277 107),Z6044,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3094 124),(R (R Z7257 u30 30) u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4692,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1552,(R (R (R Z5353 u27 27) u91 91) u96 96),Z1552,Z1552⟩,⟨(R u113 Z2511 113),Z6352,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z7395 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4881,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z5643,Z1866,Z1866⟩,⟨(R u124 Z2674 124),(R Z6777 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3525,(R Z7737 u30 30),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,Z7764,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R (R Z5654 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6790,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z175,Z3811,Z175,Z175⟩,⟨(R u87 Z1071 87),(R Z5066 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u40 Z2066 40),(R Z5764 u96 96),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u40 Z2852 40),(R Z7001 u30 30),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4184 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1305,(R Z5178 u78 78),Z1305,Z1305⟩,⟨(R u45 Z2310 45),Z6060,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3102 124),(R Z7274 u74 74),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z596,(R (R Z4739 u27 27) u91 91),Z596,Z596⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5359 u27 27) u91 91),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2518 113),Z6406,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z7414 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R (R Z4979 u27 27) u91 91),Z932,Z932⟩,⟨(R u109 Z1931 109),(R (R Z5672 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R Z6853 u30 30),Z2748,Z2748⟩⟩,⟨⟨Z193,Z3873,Z193,Z193⟩,⟨(R u88 Z1125 88),(R Z5095 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2180,(R Z5788 u96 96),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R Z7060 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4464,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1340,Z5220,Z1340,Z1340⟩,⟨(R u109 Z2327 109),Z6120,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3158,(R (R Z7311 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z627 45),(R Z4774 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5431 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,Z5010,Z997,Z997⟩,⟨Z1988,(R (R Z5691 u27 27) u91 91),Z1988,Z1988⟩,⟨Z2779,(R Z6917 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z244,(R (R Z4004 u27 27) u91 91),Z244,Z244⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u107 Z2228 107),Z5838,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2976 124),(R (R Z7175 u16 16) u74 74),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4496 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1436 u27 27) u60 60),Z5266,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2361 109),(R Z6226 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,(R (R Z7344 u16 16) u30 30),Z3202,Z3202⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4828 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1768,Z5482,Z1768,Z1768⟩,⟨(R u113 Z2602 113),Z6638,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,Z7557,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R u88 Z1026 88),Z5036,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u40 Z2050 40),(R Z5713 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u87 Z2817 87),Z6949,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z292,Z4108,Z292,Z292⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5157 u78 78),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u43 Z2247 43),Z5978,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),(R (R Z7206 u30 30) u74 74),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4561 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1498,Z5299,Z1498,Z1498⟩,⟨(R u49 Z2490 49),(R Z6288 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3293 128),(R (R Z7366 u16 16) u30 30),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z808,(R Z4863 u96 96),Z808,Z808⟩,⟨(R u107 Z1818 107),(R (R Z5597 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2659 124),(R (R Z6755 u30 30) u74 74),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3498,Z7695,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7774 u30 30),(R u65 Z21 65)⟩,⟨Z904,(R Z4917 u78 78),Z904,Z904⟩,⟨(R Z1886 u104 104),(R (R Z5658 u27 27) u91 91),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2708 113),Z6808,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z180,Z3825,Z180,Z180⟩,⟨Z1093,(R Z5072 u78 78),Z1093,Z1093⟩,⟨(R u40 Z2070 40),(R Z5769 u96 96),(R u40 Z2070 40),(R u40 Z2070 40)⟩,⟨(R u128 Z2871 128),(R Z7006 u30 30),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z335,(R (R Z4208 u27 27) u91 91),Z335,Z335⟩,⟨Z1310,(R Z5183 u78 78),Z1310,Z1310⟩,⟨(R u109 Z2314 109),Z6070,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3115 45),(R Z7296 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z609,(R Z4753 u78 78),Z609,Z609⟩,⟨Z1575,Z5368,Z1575,Z1575⟩,⟨Z2522,Z6420,Z2522,Z2522⟩,⟨Z3351,(R Z7435 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4991 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1950,(R (R Z5676 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2755,Z6875,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3877,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z5116 u78 78),Z1129,Z1129⟩,⟨(R Z2204 u74 74),Z5792,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2946,(R Z7086 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z380,(R (R Z4471 u27 27) u91 91),Z380,Z380⟩,⟨Z1348,(R (R Z5247 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7317 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4789 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R (R (R Z5444 u27 27) u91 91) u96 96),Z1678,Z1678⟩,⟨(R u113 Z2554 113),Z6542,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z7484,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R Z5015 u96 96),Z1004,Z1004⟩,⟨(R Z1992 u104 104),(R (R Z5696 u27 27) u91 91),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2783,(R Z6922 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z255,(R (R Z4073 u27 27) u91 91),Z255,Z255⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u107 Z2233 107),Z5852,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2985 124),(R (R Z7180 u16 16) u74 74),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z466,(R (R Z4500 u27 27) u91 91),Z466,Z466⟩,⟨(R u124 Z1455 124),(R Z5270 u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7349 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4841 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1773,Z5495,Z1773,Z1773⟩,⟨(R u113 Z2613 113),Z6694,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3456,Z7592,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z1031,Z5046,Z1031,Z1031⟩,⟨(R u40 Z2054 40),Z5731,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u87 Z2823 87),Z6968,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1246 88),(R Z5163 u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2270 107),(R Z5996 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7239 u30 30) u74 74),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4592,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1513,(R (R Z5315 u27 27) u91 91),Z1513,Z1513⟩,⟨(R u49 Z2496 49),Z6310,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7378 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z4868,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1833,(R Z5613 u96 96),Z1833,Z1833⟩,⟨(R u124 Z2665 124),(R Z6766 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3505,(R Z7701 u30 30),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3606,(R Z7787 u30 30),(R u65 Z25 65)⟩,⟨Z908,(R Z4927 u96 96),Z908,Z908⟩,⟨Z1890,(R (R (R Z5663 u27 27) u91 91) u96 96),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z6839 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z184,Z3842,Z184,Z184⟩,⟨Z1105,(R Z5080 u78 78),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5775 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2879 88),(R (R Z7037 u16 16) u74 74),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4321 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1317,(R Z5192 u78 78),Z1317,Z1317⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3139 109),(R Z7300 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z613 u74 74),(R Z4759 u78 78),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5377 u96 96),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2526 49),Z6434,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z7449,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z4995 u27 27) u91 91),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u40 Z1959 40),(R (R Z5681 u27 27) u91 91),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2768,Z6893,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1135 88),(R Z5122 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u43 Z2214 43),Z5802,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2964,(R Z7119 u30 30),Z2964,Z2964⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4484 u27 27) u91 91),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1357 u74 74),(R (R Z5251 u27 27) u91 91),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u45 Z2336 45),(R Z6182 u74 74),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3188 128),(R (R Z7323 u16 16) u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4794,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5448 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6574 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z7526,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,Z5021,Z1017,Z1017⟩,⟨(R u40 Z2006 40),(R (R Z5701 u27 27) u91 91),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2787,(R Z6928 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z263,(R Z4081 u96 96),Z263,Z263⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5148 u78 78) u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u107 Z2237 107),Z5864,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2991,(R (R Z7185 u16 16) u74 74),Z2991,Z2991⟩⟩,⟨⟨Z475,(R (R Z4510 u27 27) u91 91),Z475,Z475⟩,⟨Z1477,(R Z5275 u96 96),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6257 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 Z3239 128),(R Z7354 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z752,(R (R Z4845 u27 27) u91 91),Z752,Z752⟩,⟨Z1777,(R (R (R Z5588 u27 27) u91 91) u96 96),Z1777,Z1777⟩,⟨Z2628,(R Z6722 u30 30),Z2628,Z2628⟩,⟨Z3465,(R Z7600 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z162,Z3771,Z162,Z162⟩,⟨Z1035,Z5052,Z1035,Z1035⟩,⟨(R u40 Z2058 40),(R Z5753 u96 96),(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨(R u87 Z2831 87),Z6988,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z309,(R Z4156 u78 78),Z309,Z309⟩,⟨(R Z1278 u27 27),(R Z5167 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6034 u74 74),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7253 u74 74),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4624,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1517,Z5346,Z1517,Z1517⟩,⟨(R u113 Z2508 113),Z6336,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7390 u16 16),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4876,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1853,Z5625,Z1853,Z1853⟩,⟨(R u124 Z2671 124),(R Z6774 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3521,(R Z7733 u30 30),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7792 u30 30),(R u65 Z29 65)⟩,⟨Z927,(R (R Z4940 u27 27) u91 91),Z927,Z927⟩,⟨(R u109 Z1918 109),(R (R (R Z5667 u27 27) u91 91) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R Z6848 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z188,Z3854,Z188,Z188⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5086 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2155,(R Z5781 u96 96),Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R Z7055 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4423 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1327,(R (R Z5210 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u109 Z2323 109),(R Z6108 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3147 109),(R Z7305 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z617 u74 74),(R Z4766 u78 78),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u87 Z1618 87),Z5389,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2530 49),Z6442,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3378,(R Z7456 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z5000 u27 27) u91 91),Z989,Z989⟩,⟨Z1976,(R (R Z5686 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2774,(R Z6907 u74 74),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3976,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),Z1139,Z1139⟩,⟨(R u43 Z2224 43),Z5819,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2971,(R Z7142 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4492 u27 27) u91 91),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1424,(R (R Z5256 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u109 Z2356 109),(R Z6206 u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3197 128),(R Z7328 u16 16),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4808,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1753,(R (R Z5453 u27 27) u91 91),Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R Z6592 u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3433,(R Z7534 u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1022 88),Z5030,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2044 u104 104),(R Z5709 u96 96),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2795,(R Z6937 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z277,Z4088,Z277,Z277⟩,⟨(R u87 Z1200 87),(R (R Z5152 u78 78) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2241 107),Z5960,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3016 43),(R Z7192 u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z483,Z4536,Z483,Z483⟩,⟨Z1492,Z5280,Z1492,Z1492⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6276 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3255,(R Z7360 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z773,Z4852,Z773,Z773⟩,⟨Z1781,(R (R Z5592 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2651,(R Z6732 u16 16),Z2651,Z2651⟩,⟨Z3491,Z7627,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z166,Z3794,Z166,Z166⟩,⟨(R Z1065 u23 23),(R Z5062 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u40 Z2062 40),(R Z5757 u96 96),(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨Z2840,Z6996,Z2840,Z2840⟩⟩,⟨⟨(R Z324 u23 23),(R Z4166 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1290,(R Z5172 u78 78),Z1290,Z1290⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6048,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7258 u30 30) u74 74),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4704,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1554,(R (R Z5355 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u113 Z2512 113),(R Z6366 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R Z7402 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4885,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,Z5645,Z1867,Z1867⟩,⟨Z2677,(R Z6784 u30 30),Z2677,Z2677⟩,⟨Z3528,(R Z7738 u30 30),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33650 ok33650)
