import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s15786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954865381221597242) (lf 155653) (lf 155653)) (lf 17114325175) (lf 68726792429613) (lf 1597560)) (node (node (lf 1225023080049508360) (lf 1153055654153191432) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 59928820162629) (lf 13872496542763149099064) (lf 116553870049304)) (node (node (lf 1351843) (lf 8560226076996030562318) (lf 1351843) (lf 1351843)) (lf 974919) (lf 3195179) (lf 113260301500446)) (node (node (lf 1089973376620322978) (lf 1062952873400696888) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1826975) (lf 3416479) (lf 1144016568389681196))) (node (node (node (lf 2483101701) (lf 9371900862525073948744) (lf 2483101701) (lf 2483101701)) (lf 97926681079912863791333380) (lf 17114718443) (lf 112163272884288)) (node (node (lf 2080563219) (lf 130852622024716) (lf 2080563219) (lf 2080563219)) (lf 131405666967755) (lf 14020088513050675216444) (lf 927841584031383576)) (node (node (lf 15503646887) (lf 855787294031331388) (lf 15503646887) (lf 15503646887)) (lf 5973385241) (lf 3547567) (lf 918821193455861790)) (node (node (lf 31339772715033) (lf 1153052360450097232) (lf 31339772715033) (lf 31339772715033)) (lf 876647) (lf 548888) (lf 109963645616186))) (node (node (node (lf 10134610055) (lf 7674512142180183867400) (lf 10134610055) (lf 10134610055)) (lf 13893181639) (lf 16577896691) (lf 1144026468625399884)) (node (node (lf 2080595987) (lf 104457765847052) (lf 2080595987) (lf 2080595987)) (lf 6510223437) (lf 17249059040) (lf 918844280247222296)) (node (node (lf 10994736881380117200906) (lf 765702100364902436) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 614427) (lf 3424599) (lf 109955995140136)) (node (lf 138001394393259) (lf 7315693605) (lf 954870333990141982) (lf 112163608428616))) (node (node (node (lf 5167751181) (lf 7674611221371986198536) (lf 5167751181) (lf 5167751181)) (lf 7969930299079227113608) (lf 8121147507) (lf 954849988058529816)) (node (node (lf 120958896832660) (lf 1044923084010487822) (lf 120958896832660) (lf 120958896832660)) (lf 1728659) (lf 3522841) (lf 139646433460248)) (node (node (lf 1400975) (lf 8707908128071660404772) (lf 1400975) (lf 1400975)) (lf 6241820749) (lf 3342697) (lf 12482723884)) (node (lf 35738356244511) (lf 9076870068535266164902) (lf 12215148598) (lf 13825441870)))) (node (node (node (node (lf 1204357) (lf 927843786141843514) (lf 1204357) (lf 1204357)) (lf 1441187619047702584) (lf 130307833233612) (lf 1597564)) (node (node (lf 3422724115) (lf 765690004797243404) (lf 3422724115) (lf 3422724115)) (lf 114912724082885) (lf 8389615675) (lf 12482723864)) (node (node (lf 1351717) (lf 1153035863346249742) (lf 1351717) (lf 1351717)) (lf 1777863) (lf 3227955) (lf 10604216350)) (node (node (lf 34638441930791) (lf 1044949469739221048) (lf 34638441930791) (lf 34638441930791)) (lf 1585320401457348696) (lf 3539325) (lf 139646433427500))) (node (node (node (lf 10000343173) (lf 113258020143182) (lf 10000343173) (lf 10000343173)) (lf 125907840344261) (lf 1958125) (lf 13087244352)) (node (node (lf 10671546503) (lf 846766893925957644) (lf 10671546503) (lf 10671546503)) (lf 8781650092566125297806) (lf 14093884496544902529118) (lf 900822184887795736)) (node (node (lf 22542605918217) (lf 1071961175657136190) (lf 22542605918217) (lf 22542605918217)) (lf 8120901705) (lf 3293509) (lf 9371900839435329765406)) (node (lf 66524816023593) (lf 1990885) (lf 13086752792) (lf 123157785346106))) (node (node (node (lf 4899151881) (lf 1062937482117349384) (lf 4899151881) (lf 4899151881)) (lf 13893165191) (lf 16846315699) (lf 123158389522528)) (node (node (lf 1269907) (lf 1062952873400696844) (lf 1269907) (lf 1269907)) (lf 123709085573321) (lf 3547567) (lf 109959484866584)) (node (node (lf 24741897609229) (lf 8707628904894762926116) (lf 24741897609229) (lf 24741897609229)) (lf 2056413) (lf 3318163) (lf 8322023464)) (node (lf 9224227824150620029082) (lf 15638241445) (lf 107212987924510) (lf 13422755912))) (node (node (node (lf 5301854223) (lf 1044909887320424456) (lf 5301854223) (lf 5301854223)) (lf 1663051) (lf 8523800631) (lf 327704)) (node (node (lf 10551960982613777399822) (lf 6272631653468280750094) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 102762974726248130400632852) (lf 3473695) (lf 86869471985694)) (node (node (lf 1958055) (lf 8560226090190170095654) (lf 1958055) (lf 1958055)) (lf 15101305037) (lf 3482023) (lf 14227767340)) (node (lf 69823350956063) (lf 15638257865) (lf 1335360) (lf 14228095060)))) (node (node (node (node (lf 1335431) (lf 109959484866624) (lf 1335431) (lf 1335431)) (lf 565315) (lf 1648386740300103782) (lf 900827140072210486)) (node (node (lf 1243006692703223812) (lf 1071934784021839884) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1062970472298815690) (lf 17114816699) (lf 13825064984)) (node (node (lf 10773348923200854310916) (lf 765702107344224292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1728663) (lf 3359035) (lf 7822257243650597011486)) (node (node (lf 855784546461073558) (lf 8560226102284798001212) (lf 855784546461073558) (lf 855784546461073558)) (lf 141302345441441) (lf 3441023) (lf 112162400469046))) (node (node (node (lf 13221666949) (lf 104459175182392) (lf 13221666949) (lf 13221666949)) (lf 125908377247941) (lf 17248919785) (lf 109964249989192)) (node (node (lf 31337759301641) (lf 1062939679260966924) (lf 31337759301641) (lf 31337759301641)) (lf 44535523156041) (lf 141304358985975) (lf 1144016568389681176)) (node (node (lf 57727112241161) (lf 1098992669026058320) (lf 57727112241161) (lf 57727112241161)) (lf 14564368585) (lf 3490125) (lf 4295327784)) (node (lf 34638710399027) (lf 1925315) (lf 13087211544) (lf 13422362688))) (node (node (node (lf 109960357789828) (lf 6936714436824497684488) (lf 109960357789828) (lf 109960357789828)) (lf 57729796874249) (lf 66528306159701) (lf 86864103194648)) (node (node (lf 12684894363) (lf 1071971067906097164) (lf 12684894363) (lf 12684894363)) (lf 14027432137) (lf 3457297) (lf 1144026463994478616)) (node (node (lf 59926403964941) (lf 1062939679261130788) (lf 59926403964941) (lf 59926403964941)) (lf 2056395) (lf 3490145) (lf 1144024264971190312)) (node (lf 1548349) (lf 16443547845) (lf 109964249595944) (lf 116561923440716))) (node (node (node (lf 13892706439) (lf 1153024867827154952) (lf 13892706439) (lf 13892706439)) (lf 13893214411) (lf 17114783927) (lf 116553870016536)) (node (node (lf 8191210140627843104910) (lf 8707601871202370748430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9002984002601856041108) (lf 3195173) (lf 837756396002181150)) (node (node (lf 11476983951) (lf 7674692304856976687146) (lf 11476983951) (lf 11476983951)) (lf 1810637) (lf 3424633) (lf 17046683692)) (node (lf 69823216672799) (lf 7315742763) (lf 13691805772) (lf 139653010145376)))) (node (node (node (node (lf 1597587) (lf 1144027563506122816) (lf 1597587) (lf 1597587)) (lf 1663171) (lf 1958119) (lf 107214598537270)) (node (node (lf 116558232961156) (lf 93469226123276) (lf 116558232961156) (lf 116558232961156)) (lf 100949364644900102929465414) (lf 68727732084845) (lf 1015832)) (node (node (lf 10846928731713944436742) (lf 103364830920760) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 9076798002143725928598) (lf 3440961) (lf 86869740617758)) (node (node (lf 9076653868811560468630) (lf 1153035866567475262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9445746397716005191840) (lf 13086556184) (lf 12214796342))) (node (node (node (lf 2617368583) (lf 846751500762972168) (lf 2617368583) (lf 2617368583)) (lf 1630279) (lf 1941713) (lf 954875284275494988)) (node (node (lf 10330573028832560988180) (lf 855777391849848844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 5436465225) (lf 9445881521099197104318) (lf 116553870213144)) (node (node (lf 57728185999369) (lf 747687701855387684) (lf 57728185999369) (lf 57728185999369)) (lf 761883) (lf 3457359) (lf 1015848)) (node (lf 34638576115755) (lf 1876069) (lf 10940039198) (lf 15033172032))) (node (node (node (lf 2885787659) (lf 8560036922513145774088) (lf 2885787659) (lf 2885787659)) (lf 99135754527527676485861384) (lf 16443654372) (lf 86865713807384)) (node (node (lf 120957017735316) (lf 720657313769357326) (lf 120957017735316) (lf 120957017735316)) (lf 696403) (lf 3375385) (lf 1144027563506122776)) (node (node (lf 59927477723149) (lf 1153024869706203172) (lf 59927477723149) (lf 59927477723149)) (lf 1810525) (lf 3195235) (lf 8322482216)) (node (lf 68723839311917) (lf 7047274535) (lf 116561319460908) (lf 139651667968076))) (node (node (node (lf 5435940877) (lf 8707800026287440527368) (lf 5435940877) (lf 5435940877)) (lf 13893197963) (lf 13872496543863466164312) (lf 139646432772120)) (node (node (lf 303139) (lf 1044913185855307790) (lf 303139) (lf 303139)) (lf 729111) (lf 3211559) (lf 102265185058846)) (node (node (lf 11289920813158002606098) (lf 855781789896474674) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 778271) (lf 3187075) (lf 1144014369366392876)) (node (lf 12819325087) (lf 16040943819) (lf 15033172003) (lf 1144014369366474806))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102262634971194) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 140200551833759) (lf 68726792233005) (lf 1015843)) (node (node (lf 149538950201356) (lf 87970459795468) (lf 149538950201356) (lf 149538950201356)) (lf 59928551661581) (lf 2056315) (lf 8053424152)) (node (node (lf 1368227) (lf 8707800029585975410702) (lf 1368227) (lf 1368227)) (lf 581655) (lf 3244331) (lf 116558836432926)) (node (node (lf 1089971177395601554) (lf 1071960072789655608) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1843297) (lf 3441021) (lf 1144024264971190316))) (node (node (node (lf 2483134469) (lf 1144024264971583560) (lf 2483134469) (lf 2483134469)) (lf 97926681115941660810297348) (lf 17114718439) (lf 116561319460928)) (node (node (lf 3691241495) (lf 134151156957196) (lf 3691241495) (lf 3691241495)) (lf 131405532717199) (lf 14020088513050138345532) (lf 1008906378532012056)) (node (node (lf 127005875298439) (lf 882809991307231294) (lf 127005875298439) (lf 127005875298439)) (lf 6510288969) (lf 3178821) (lf 9371864810638310735902)) (node (node (lf 66524279136297) (lf 1153055658985029712) (lf 66524279136297) (lf 66524279136297)) (lf 106994141370981130044981282) (lf 1597464) (lf 112162668904506))) (node (node (node (lf 13355835527) (lf 765699906710355976) (lf 13355835527) (lf 13355835527)) (lf 15503794375) (lf 16846332147) (lf 116561319755860)) (node (node (lf 2080595979) (lf 129749620293644) (lf 2080595979) (lf 2080595979)) (lf 6510223433) (lf 3162371) (lf 927851479636181016)) (node (node (lf 15772115115) (lf 6936741473815424745508) (lf 15772115115) (lf 15772115115)) (lf 1007643) (lf 3490135) (lf 113254932676648)) (node (lf 105015911276715) (lf 6778560549) (lf 1008913529518686238) (lf 113263120072776))) (node (node (node (lf 9887797121270128132100) (lf 7674647250169005228040) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8560226109437932765320) (lf 8523817079) (lf 86869471903768)) (node (node (lf 1302559) (lf 1098966279539032078) (lf 1302559) (lf 1302559)) (lf 1744981) (lf 3359007) (lf 10603528222)) (node (node (lf 1958059) (lf 846767993437749286) (lf 1958059) (lf 1958059)) (lf 8389369941) (lf 3162479) (lf 524332)) (node (lf 69823350956091) (lf 1908841) (lf 13087719478) (lf 139651802185806)))) (node (node (node (node (lf 1597573) (lf 102262903865402) (lf 1597573) (lf 1597573)) (lf 175926223028284) (lf 1957999) (lf 17046683683)) (node (node (lf 12013707411) (lf 936826793187459084) (lf 12013707411) (lf 12013707411)) (lf 8707854109071898132676) (lf 8523833403) (lf 524312)) (node (node (lf 10773096719422698307588) (lf 8707908115977032499214) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 2023641) (lf 3359031) (lf 139648580960286)) (node (node (lf 34638307680295) (lf 140753863868472) (lf 34638307680295) (lf 34638307680295)) (lf 1585320401457348688) (lf 3359103) (lf 102266795671606))) (node (node (node (lf 11074084997) (lf 1144027563506466894) (lf 11074084997) (lf 11074084997)) (lf 112713432342661) (lf 17248936169) (lf 139648916504640)) (node (node (lf 12282224791) (lf 855774093314916364) (lf 12282224791) (lf 12282224791)) (lf 8781650092566125265038) (lf 14093884496544902398014) (lf 927843783054671896)) (node (node (lf 57727112241189) (lf 1098982773421408318) (lf 57727112241189) (lf 57727112241189)) (lf 5973286937) (lf 3375433) (lf 86869741076510)) (node (lf 66524816023577) (lf 1876163) (lf 109964249595928) (lf 12483231802))) (node (node (node (lf 4899282953) (lf 140748226887688) (lf 4899282953) (lf 4899282953)) (lf 1646665) (lf 9224480056519836713138) (lf 123158389555296)) (node (node (lf 1532059) (lf 1062953972912341004) (lf 1532059) (lf 1532059)) (lf 14027448521) (lf 3244301) (lf 1144024264971190296)) (node (node (lf 59926403964965) (lf 846766893926121508) (lf 59926403964965) (lf 59926403964965)) (lf 1810587) (lf 3375457) (lf 139646432968744)) (node (lf 9224227824150619963546) (lf 16443613413) (lf 1144021518340046878) (lf 13422788680))) (node (node (node (lf 10671480971) (lf 1062924286098341896) (lf 10671480971) (lf 10671480971)) (lf 5302231115) (lf 17114783987) (lf 100059182333976)) (node (node (lf 10551960982613777367054) (lf 738668407972724750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 9003002018649834406084) (lf 3490079) (lf 86869740421150)) (node (node (lf 1564815) (lf 1153035864956862502) (lf 1564815) (lf 1564815)) (lf 1843421) (lf 3252619) (lf 15033172012)) (node (lf 34638576148511) (lf 15638241481) (lf 1597504) (lf 139652204838996)))) (node (node (node (node (lf 1597575) (lf 1144024264971190336) (lf 1597575) (lf 1597575)) (lf 581699) (lf 16040943823) (lf 918841538581725238)) (node (node (lf 1243039678052057092) (lf 87970862497804) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1062970472097464516) (lf 16846315707) (lf 14227767320)) (node (node (lf 11074289796) (lf 855774099891798052) (lf 11074289796) (lf 11074289796)) (lf 2023623) (lf 3350935) (lf 837756400163045406)) (node (node (lf 1107989974220161190) (lf 1153035866433257532) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 141302345375905) (lf 3473791) (lf 113261912113206))) (node (node (node (lf 13221798021) (lf 140752455172156) (lf 13221798021) (lf 13221798021)) (lf 7822338331541218279556) (lf 1941737) (lf 109964250021960)) (node (node (lf 31337759285257) (lf 936839987327189004) (lf 31337759285257) (lf 31337759285257)) (lf 53331750412365) (lf 141304358953199) (lf 109955995140120)) (node (node (lf 31338833158153) (lf 140751448309840) (lf 31338833158153) (lf 31338833158153)) (lf 15101272265) (lf 3359055) (lf 524328)) (node (lf 34638710399019) (lf 1990851) (lf 13087244312) (lf 13690830912))) (node (node (node (lf 109960357789828) (lf 7674584199774221926408) (lf 109960357789828) (lf 109960357789828)) (lf 99135754527527676485877828) (lf 68727597867093) (lf 86864371630104)) (node (node (lf 12684894357) (lf 140751447654412) (lf 12684894357) (lf 12684894357)) (lf 15101206733) (lf 3490065) (lf 954876376337989656)) (node (node (lf 33538124849165) (lf 7674692301558441803812) (lf 33538124849165) (lf 33538124849165)) (lf 1663131) (lf 3514795) (lf 113257751363624)) (node (lf 35738222026797) (lf 16443547813) (lf 13087211560) (lf 123158993305676))) (node (node (node (lf 13892837519) (lf 7674701293364533772296) (lf 13892837519) (lf 13892837519)) (lf 15772262603) (lf 16577781943) (lf 123151745089560)) (node (node (lf 8191210140077751713934) (lf 7674611224670521081870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9003002017000365523092) (lf 3227941) (lf 86869472018462)) (node (node (lf 16040419471) (lf 8707709972986590625834) (lf 16040419471) (lf 16040419471)) (lf 794719) (lf 3449251) (lf 837769590141796396)) (node (lf 12819325111) (lf 7449960491) (lf 13826023502) (lf 1015928)))) (node (node (node (node (lf 7158066364012550996100) (lf 8322482240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1613893) (lf 17114718415) (lf 900827140340645946)) (node (node (lf 1237015) (lf 104464342564876) (lf 1237015) (lf 1237015)) (lf 100948774286038799349235726) (lf 68727329366077) (lf 17046683672)) (node (node (lf 10847144912192706764834) (lf 104464342564920) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 6510288981) (lf 3473729) (lf 1144001175226941470)) (node (node (lf 35737953558569) (lf 9002947964452679057476) (lf 35737953558569) (lf 35737953558569)) (lf 9445746397716005126304) (lf 13086588952) (lf 12214829110))) (node (node (node (lf 9597689991) (lf 936823494652559368) (lf 9597689991) (lf 9597689991)) (lf 5302198343) (lf 2105577) (lf 1008918479804039244)) (node (node (lf 10330573028832560988168) (lf 936842186350477324) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 6510223439) (lf 9445881518900173848766) (lf 8053587992)) (node (node (lf 1400875) (lf 6936723459416915230756) (lf 1400875) (lf 1400875)) (lf 680011) (lf 3391829) (lf 900819985864507432)) (node (lf 94905178124558541550665754) (lf 7047258181) (lf 13087522846) (lf 983104))) (node (node (node (lf 2885804043) (lf 8707610875103090622472) (lf 2885804043) (lf 2885804043)) (lf 114912455614661) (lf 16443654356) (lf 900806791724777496)) (node (node (lf 990895282853200020) (lf 7674512145478718750734) (lf 990895282853200020) (lf 990895282853200020)) (lf 1745107) (lf 3408153) (lf 1144030862041055256)) (node (node (lf 11068532865973856059404) (lf 8707718976887310499876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6510321749) (lf 3309923) (lf 139646433427496)) (node (lf 1548474) (lf 7449927719) (lf 13087211564) (lf 116562057658446))) (node (node (node (lf 5435940873) (lf 8781587002582412951560) (lf 5435940873) (lf 5435940873)) (lf 8634004080183119200394) (lf 13872496543863466164280) (lf 360472)) (node (node (lf 319523) (lf 1062927584633225230) (lf 319523) (lf 319523)) (lf 680007) (lf 3227943) (lf 10603724830)) (node (node (lf 11289920815357025861650) (lf 855787287454646328) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1843423) (lf 3219847) (lf 102258876825644)) (node (lf 17114325179) (lf 15772246187) (lf 15033720928) (lf 900822184887844922))))) (node (node (node (node (node (lf 1106053) (lf 1144016568389730362) (lf 1106053) (lf 1106053)) (lf 17114325151) (lf 15906726093) (lf 1335420)) (node (node (lf 149538950201352) (lf 738668406630367244) (lf 149538950201352) (lf 149538950201352)) (lf 100344827939109294114947140) (lf 8523849851) (lf 139646432804888)) (node (node (lf 1400995) (lf 8781587005880947834894) (lf 1400995) (lf 1400995)) (lf 974871) (lf 3457325) (lf 123155906297886)) (node (node (lf 1089973376418857106) (lf 140750105313336) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 12986944728738600517712) (lf 3473789) (lf 1144027563506122796))) (node (node (node (lf 4630683653) (lf 1144024264971616328) (lf 4630683653) (lf 4630683653)) (lf 97926681115943859833552900) (lf 17114718415) (lf 123158389325888)) (node (node (lf 10671546515) (lf 765702099425329164) (lf 10671546515) (lf 10671546515)) (lf 8781650092566125297862) (lf 14020088509751603462204) (lf 100063880069144)) (node (node (lf 1035927981061849222) (lf 1044939577892864062) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8120967257) (lf 3195205) (lf 7822347315643144585246)) (node (lf 66524279136281) (lf 1892581) (lf 107214597963800) (lf 113262180548666))) (node (node (node (lf 1122313) (lf 87970057486344) (lf 1122313) (lf 1122313)) (lf 13490512007) (lf 16443662515) (lf 116561319788628)) (node (node (lf 3959676955) (lf 936852081955274764) (lf 3959676955) (lf 3959676955)) (lf 123709085573325) (lf 3187075) (lf 954873077803057176)) (node (node (lf 1053944578863022218) (lf 7010528450110397169700) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 104576584825608356753915930) (lf 3359067) (lf 116553870213160)) (node (lf 7010609527555859234970) (lf 16443580645) (lf 107212987891742) (lf 116561655005256))) (node (node (node (lf 1171471) (lf 846751500763332616) (lf 1171471) (lf 1171471)) (lf 8560262142083443769480) (lf 8121147495) (lf 86869740339224)) (node (node (lf 10551960965571011592206) (lf 140748226936846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 64327135043605) (lf 3408159) (lf 86865713889310)) (node (node (lf 1564839) (lf 1044926379994841126) (lf 1564839) (lf 1564839)) (lf 8389369933) (lf 3211631) (lf 13422362668)) (node (lf 35738356211743) (lf 66527500509225) (lf 12483584058) (lf 123159530176596)))) (node (node (node (node (lf 1138823) (lf 954873077803057216) (lf 1138823) (lf 1138823)) (lf 175926223028280) (lf 69826438324303) (lf 17046986878)) (node (node (lf 1220629) (lf 1044913185854963724) (lf 1220629) (lf 1220629)) (lf 990906280989769924) (lf 17114816755) (lf 13422362648)) (node (node (lf 10773348923201055662114) (lf 1153055654555844622) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1777815) (lf 3424567) (lf 819742001921966110)) (node (node (lf 93696104730989123407855638) (lf 7674701321951836094524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457315920) (lf 3383707) (lf 12214337590))) (node (node (node (lf 13221568645) (lf 1144027563506499662) (lf 13221568645) (lf 13221568645)) (lf 125908377215173) (lf 17248936145) (lf 139651063988288)) (node (node (lf 12282159239) (lf 936838887815544844) (lf 12282159239) (lf 12282159239)) (lf 8781650092016033906830) (lf 14093884496544365527102) (lf 954865381221548056)) (node (node (lf 31338833174537) (lf 140750240350270) (lf 31338833174537) (lf 31338833174537)) (lf 8120901657) (lf 3424585) (lf 1144001175227432990)) (node (lf 66524279021593) (lf 1892547) (lf 112163272884248) (lf 12483264570))) (node (node (node (lf 40134926082057) (lf 6125057697579801018376) (lf 40134926082057) (lf 40134926082057)) (lf 44535120437257) (lf 2007157) (lf 13087244408)) (node (node (lf 12550660251) (lf 1044949469739221004) (lf 12550660251) (lf 12550660251)) (lf 15101206735) (lf 3375377) (lf 112158239719448)) (node (node (lf 33538124898317) (lf 936838887815708708) (lf 33538124898317) (lf 33538124898317)) (lf 1827019) (lf 3408225) (lf 109959216431144)) (node (lf 9224218816401005428890) (lf 15906676933) (lf 107214597963816) (lf 139651399532616))) (node (node (node (lf 13892706443) (lf 1098953083654176776) (lf 13892706443) (lf 13892706443)) (lf 7181279307) (lf 16577880247) (lf 4295295000)) (node (node (lf 8191075032088930599054) (lf 7674584203072756809742) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8117540287063797563540) (lf 3522847) (lf 1144001175226744862)) (node (node (lf 1958079) (lf 9003074048749571244070) (lf 1958079) (lf 1958079)) (lf 14832804045) (lf 3375481) (lf 983084)) (node (lf 69823216705591) (lf 128108541542600) (lf 13423370312) (lf 15033368672)))) (node (node (node (node (lf 1204363) (lf 1144026463994478656) (lf 1204363) (lf 1204363)) (lf 1614019) (lf 1958123) (lf 954870335600754742)) (node (node (lf 14295408787) (lf 90170691190796) (lf 14295408787) (lf 14295408787)) (lf 1062970472298815684) (lf 16846250171) (lf 15033171992)) (node (node (lf 15302172834) (lf 93469226237994) (lf 15302172834) (lf 15302172834)) (lf 1630359) (lf 3375425) (lf 837756400431480862)) (node (node (lf 1107989974220161174) (lf 8707908141265799938108) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9445746397716005191888) (lf 3506559) (lf 116560447045686))) (node (node (node (lf 1006706695) (lf 87970057125896) (lf 1006706695) (lf 1006706695)) (lf 8412634141899923931268) (lf 17248919761) (lf 1144024264971190307)) (node (node (lf 10330428896601853558792) (lf 93462246801420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 5436465229) (lf 9445881521099734106334) (lf 112155286831128)) (node (node (lf 57728185999397) (lf 1099008062188847212) (lf 57728185999397) (lf 57728185999397)) (lf 761931) (lf 3408207) (lf 13690830888)) (node (lf 33539064487963) (lf 1597603) (lf 139651063988248) (lf 13825065024))) (node (node (node (lf 13422895238) (lf 8560027915313891016712) (lf 13422895238) (lf 13422895238)) (lf 99135164195684672269221896) (lf 66528306045013) (lf 10603446296)) (node (node (lf 14832607393) (lf 1062977062656868364) (lf 14832607393) (lf 14832607393)) (lf 15101206729) (lf 3522833) (lf 113257751363608)) (node (node (lf 59927477723173) (lf 8560136017098110894116) (lf 59927477723173) (lf 59927477723173)) (lf 2056347) (lf 3539297) (lf 113258019799080)) (node (lf 68723839311931) (lf 15369543845) (lf 1335340) (lf 13691191372))) (node (node (node (lf 927828394254614662) (lf 7674728314962298044424) (lf 927828394254614662) (lf 927828394254614662)) (lf 13758980235) (lf 66528440295481) (lf 8053391384)) (node (node (lf 15100813471) (lf 846754799298215950) (lf 15100813471) (lf 15100813471)) (lf 729159) (lf 3326245) (lf 1144001175226777630)) (node (node (lf 1466419) (lf 8707718980185845383210) (lf 1466419) (lf 1466419)) (lf 778319) (lf 3506553) (lf 927841584031383596)) (node (lf 105015911309471) (lf 15906726059) (lf 14227767331) (lf 17046683768)))) (node (node (node (node (lf 1089541) (lf 139646433427520) (lf 1089541) (lf 1089541)) (lf 46734412161093) (lf 2089199) (lf 954870335869190202)) (node (node (lf 2080579607) (lf 107762877497356) (lf 2080579607) (lf 2080579607)) (lf 100949364644900102929465358) (lf 14020088513050675347548) (lf 100059853537304)) (node (node (lf 10847144904496058220550) (lf 134151156957240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 5973385289) (lf 3506497) (lf 7822320294045380313118)) (node (node (lf 35737953558553) (lf 1153055658179723332) (lf 35737953558553) (lf 35737953558553)) (lf 843877) (lf 286744) (lf 139650191573046))) (node (node (node (lf 10134560903) (lf 639585917635510280) (lf 10134560903) (lf 10134560903)) (lf 6912860231) (lf 2105553) (lf 112163273244748)) (node (node (lf 10330573028832560971784) (lf 1062942977795899404) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 53331750395977) (lf 9408965512754617893054) (lf 8322023448)) (node (node (lf 10994736881380184383522) (lf 7674593222366639472676) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 679963) (lf 3424597) (lf 1008906378532012072)) (node (lf 94905178124558541550600218) (lf 7047258149) (lf 900827138461597726) (lf 1015872))) (node (node (node (lf 13624270987) (lf 765686707202113544) (lf 13624270987) (lf 13624270987)) (lf 110514274869385) (lf 16443539668) (lf 918821190502694936)) (node (node (lf 120958896832666) (lf 882793497424855054) (lf 120958896832666) (lf 120958896832666)) (lf 1728707) (lf 3424537) (lf 8322482200)) (node (node (lf 1400999) (lf 8560226089090658467876) (lf 1400999) (lf 1400999)) (lf 6510321741) (lf 3178857) (lf 139646433460264)) (node (lf 1564735) (lf 16577781927) (lf 139648916504620) (lf 123159127523406))) (node (node (node (lf 5435924489) (lf 9002947931467330224136) (lf 5435924489) (lf 5435924489)) (lf 1679437) (lf 13872496543863466033208) (lf 100059182366744)) (node (node (lf 352291) (lf 1098956382189060110) (lf 352291) (lf 352291)) (lf 679959) (lf 3326247) (lf 109961766567966)) (node (node (lf 102816619585683) (lf 882808885621522488) (lf 102816619585683) (lf 102816619585683)) (lf 1827023) (lf 3375485) (lf 918836583665713196)) (node (lf 140200551866527) (lf 9224444023324234301610) (lf 15033983072) (lf 918836583665762362))))) (node (node (node (node (node (lf 1138821) (lf 900822188377571386) (lf 1138821) (lf 1138821)) (lf 35738356260921) (lf 15906676941) (lf 1015875)) (node (node (lf 149538950184968) (lf 747675606019325964) (lf 149538950184968) (lf 149538950184968)) (lf 100344827939109294114947084) (lf 8389615723) (lf 12214255640)) (node (node (lf 1466531) (lf 9002947934765865107470) (lf 1466531) (lf 1466531)) (lf 103367511432038938879508502) (lf 3195187) (lf 10604183582)) (node (node (lf 1499191) (lf 936853181466918968) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3506557) (lf 1144030862041055276))) (node (node (node (lf 4630814725) (lf 1144026463994839116) (lf 4630814725) (lf 4630814725)) (lf 117111747322053) (lf 17248936173) (lf 13087211584)) (node (node (lf 12282159251) (lf 90163711868940) (lf 12282159251) (lf 12282159251)) (lf 8191291231262545068174) (lf 2089087) (lf 102258876825624)) (node (node (lf 31338833174565) (lf 1062953976402378814) (lf 31338833174565) (lf 31338833174565)) (lf 6510288921) (lf 3227973) (lf 927828392710619166)) (node (lf 35737953443865) (lf 1925349) (lf 10939269144) (lf 116560715481146))) (node (node (node (lf 2751668233) (lf 882793497022201864) (lf 2751668233) (lf 2751668233)) (lf 15503843527) (lf 16577880243) (lf 1144030866671910996)) (node (node (lf 1302683) (lf 1044938474622779404) (lf 1302683) (lf 1302683)) (lf 14027448525) (lf 3252619) (lf 109959216431128)) (node (node (lf 33538124898341) (lf 7674611236765148987428) (lf 33538124898341) (lf 33538124898341)) (lf 1810635) (lf 3391835) (lf 8053588008)) (node (lf 9224227824150620029098) (lf 15638241477) (lf 89620801880094) (lf 123158724870216))) (node (node (node (lf 2080497671) (lf 936823494652919816) (lf 2080497671) (lf 2080497671)) (lf 8560262142083443753096) (lf 8121147447) (lf 1144001175226662936)) (node (node (lf 10551960982613777399830) (lf 6125057700878335901710) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 102762974726248130400632900) (lf 3440927) (lf 900806791724859422)) (node (node (lf 1368207) (lf 1062940778772758566) (lf 1368207) (lf 1368207)) (lf 15101305045) (lf 3342703) (lf 13825065004)) (node (lf 69823350956087) (lf 13282128667113555558440) (lf 13087752250) (lf 14228062292)))) (node (node (node (node (lf 1204359) (lf 109959216431168) (lf 1204359) (lf 1204359)) (lf 175926223011896) (lf 69826438291535) (lf 17047249022)) (node (node (lf 46730922074117) (lf 1062927584632881164) (lf 46730922074117) (lf 46730922074117)) (lf 1062963875027697860) (lf 17114816747) (lf 13690830872)) (node (node (lf 10773348921001831055364) (lf 765699907515662356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1728711) (lf 3506487) (lf 837756396404949022)) (node (node (lf 93696104730989123407757334) (lf 8707718990081450033212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709622460577) (lf 3408255) (lf 109963377180726))) (node (node (node (lf 11074183301) (lf 1144030862041350228) (lf 11074183301) (lf 11074183301)) (lf 117111478853765) (lf 2105583) (lf 954873085252239432)) (node (node (lf 819742003734659206) (lf 1044925280483049484) (lf 819742003734659206) (lf 819742003734659206)) (lf 1712209) (lf 14093884494345342271550) (lf 102262903357464)) (node (node (lf 57728185999399) (lf 140750643003460) (lf 57728185999399) (lf 57728185999399)) (lf 15101272277) (lf 3391821) (lf 360488)) (node (lf 1531963) (lf 1990891) (lf 116561319460888) (lf 139650460008506))) (node (node (node (lf 9195012228) (lf 738665109437841416) (lf 9195012228) (lf 9195012228)) (lf 57729259970569) (lf 68727597867123) (lf 139651063988348)) (node (node (lf 10805797013) (lf 1062963868517138444) (lf 10805797013) (lf 10805797013)) (lf 123709085556937) (lf 3440913) (lf 112158508154904)) (node (node (lf 59927477723179) (lf 1044925280483213348) (lf 59927477723179) (lf 59927477723179)) (lf 1728715) (lf 3440993) (lf 109959484866600)) (node (lf 9224227823600260169882) (lf 15906676901) (lf 13086752808) (lf 113263388508236))) (node (node (node (lf 10671480967) (lf 7674692286165279014920) (lf 10671480967) (lf 10671480967)) (lf 5167996939) (lf 17114783975) (lf 109955994943512)) (node (node (lf 8191210140627843104918) (lf 8560027918612425900046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9003002018649834406036) (lf 3178789) (lf 10603560990)) (node (node (lf 1958031) (lf 1062942977796014122) (lf 1958031) (lf 1958031)) (lf 1810645) (lf 3408249) (lf 1015852)) (node (lf 69823216705567) (lf 7449976939) (lf 13690830883) (lf 15033401440)))) (node (node (node (node (lf 1597579) (lf 113258019799104) (lf 1597579) (lf 1597579)) (lf 1630403) (lf 16040911055) (lf 107214598504502)) (node (node (lf 14295408773) (lf 91270202834956) (lf 14295408773) (lf 14295408773)) (lf 1695823) (lf 1144052310303654074) (lf 983064)) (node (node (lf 125355399856260) (lf 1044928582776586282) (lf 125355399856260) (lf 125355399856260)) (lf 2023575) (lf 3408193) (lf 954849988058808350)) (node (node (lf 1107989974220062870) (lf 1153049060572987452) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 8302034753247350751392) (lf 107212987154456) (lf 123157516910646))) (node (node (node (lf 2617319431) (lf 74770548883464) (lf 2617319431) (lf 2617319431)) (lf 8412670170696942895236) (lf 2105581) (lf 1144024269602144328)) (node (node (lf 10330573011789929414664) (lf 846770192460890124) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 53331750412361) (lf 9445881521099733975230) (lf 113254932676632)) (node (node (lf 57727112224777) (lf 140753864228980) (lf 57727112224777) (lf 57727112224777)) (lf 1007709) (lf 3440975) (lf 983080)) (node (lf 67624059232307) (lf 8929278100447367282850) (lf 107212987269150) (lf 14227767360))) (node (node (node (lf 13422895236) (lf 7674593206973476683784) (lf 13422895236) (lf 13422895236)) (lf 99135754527527676485877768) (lf 134706416615636) (lf 837756396002066456)) (node (node (lf 103364831690900) (lf 140753863868428) (lf 103364831690900) (lf 103364831690900)) (lf 1008921229322191048) (lf 3178773) (lf 113258019799064)) (node (node (lf 59926403915789) (lf 8707709969688055742500) (lf 59926403915789) (lf 59926403915789)) (lf 9224371956932425629850) (lf 3162467) (lf 1144027563506122792)) (node (lf 68723570860077) (lf 7449944167) (lf 1597484) (lf 13691224140))) (node (node (node (lf 1006739465) (lf 8560226073697495678984) (lf 1006739465) (lf 1006739465)) (lf 15772278987) (lf 66528306077753) (lf 8321826840)) (node (node (lf 15033704606) (lf 855761998687174670) (lf 15033704606) (lf 15033704606)) (lf 974937) (lf 3162407) (lf 100066161770526)) (node (node (lf 11289668611578869858322) (lf 1153035865225297962) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1040479) (lf 3539321) (lf 100063611633708)) (node (lf 140200551866551) (lf 16846282987) (lf 14228676692) (lf 17046683772)))) (node (node (node (node (lf 1409359877) (lf 139646433460288) (lf 1409359877) (lf 1409359877)) (lf 55531042086981) (lf 1958095) (lf 109964249595968)) (node (node (lf 3691192343) (lf 127554087092236) (lf 3691192343) (lf 3691192343)) (lf 100949364644900102929432590) (lf 14020088513050675347516) (lf 900819985864507416)) (node (node (lf 10847144912192639614982) (lf 17181179960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8120901717) (lf 3522881) (lf 9371846796239801221150)) (node (node (lf 66524816023607) (lf 8707908152260916215888) (lf 66524816023607) (lf 66524816023607)) (lf 876645) (lf 1335320) (lf 12482773050))) (node (node (node (lf 13355786375) (lf 7674485120582419595272) (lf 13355786375) (lf 13355786375)) (lf 5302181895) (lf 7852679219) (lf 112163273277516)) (node (node (lf 1269787) (lf 103358120001548) (lf 1269787) (lf 1269787)) (lf 5436448841) (lf 17249067233) (lf 139646432968728)) (node (node (lf 10994736873683535806474) (lf 8560036937906308562980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1007691) (lf 3473749) (lf 900822184887795752)) (node (lf 103916399648939) (lf 7315693637) (lf 918841536971112478) (lf 17046683712))) (node (node (node (lf 13624500363) (lf 6936741458422261956616) (lf 13624500363) (lf 13624500363)) (lf 8560262142083443769540) (lf 2023543) (lf 927828389891653656)) (node (node (lf 120958896783508) (lf 936836692953399310) (lf 120958896783508) (lf 120958896783508)) (lf 1990867) (lf 3490073) (lf 139646433427480)) (node (node (lf 1564843) (lf 8707800041680603316260) (lf 1564843) (lf 1564843)) (lf 8389402717) (lf 3211625) (lf 12214255660)) (node (lf 35738356244535) (lf 15503777959) (lf 139651063988268) (lf 13825409102))) (node (node (node (lf 149534520999944) (lf 1153035862943596552) (lf 149534520999944) (lf 149534520999944)) (lf 59928551710789) (lf 13872496543862660726840) (lf 112155286667288)) (node (node (lf 417827) (lf 7674728318260832927758) (lf 417827) (lf 417827)) (lf 778263) (lf 3162411) (lf 112160789856286)) (node (node (lf 133603213631667) (lf 936852081955274808) (lf 133603213631667) (lf 133603213631667)) (lf 2089183) (lf 3391869) (lf 102262634922028)) (node (lf 12819292319) (lf 1941613) (lf 1335416) (lf 927843783054721082))))))
set_option maxRecDepth 524288 in
private def p15786 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x138c2c580e7068612aa503c0b9004611f20c9c5810add06460c883170325071e0e380e6940b0b6422982e88a030e042804a0383aa0822085c1f70215280623181e309ed27fe0738177041927f60b6820a93f727242b749f988c60f720e1c373064a0d7c0e1405985b601624fbc2d9043a0b9a285c58d0a1527d62b7847c93e714f42b6485388d611bc1db44f183ca13c4429401d85b600724f8c3430a1127be1bd82d506660e52278c4e303aa13c228fc5210a3d149e28a84d9041202e40e885268a7715440ea853a93db164c29cc5690a7127ae02480ba93d312ac2a48388936b0e040fe89b493c30dec07a89e08a0f099c28349e785be0d5a283c1f30392072c0bf850693cb0b0c024800093c302ac0ff89aa93bf01ac00d49c786d20b4c1ca49b986460b0c1c344238a2a14742c6855309c6154421180e689db13fc04e855501ce1484276450d8ae6143243ec54f10f715cc26e487986d60bba0c5c18b01cd14ee29d820890eb16042bf84a290e7145428e858d0aa6138c2a880e706720e22437c1e709e713cc294416d82da162a0fcc38103f226d2431c41b0549123e247848d076d13ae275853b041521861bf849103fa12f2177c2db05dd215e1b880de85d7089c17548538146130a420c2db05d520ee2a985508ef726e405c4731813a130a02bc37f040a107425d405580aa001402b442385f20e22210c42108460eda2b5c48903aa12821cec3770712152c2c684e30b160e721d0c32105b20e822abc5510a77154c28e43c1878214ea2a4c54b0a7b16342c5452986ee11a40f384aa8a4f023406d450986ee11a40f884aa8a0f050c1db450183ea02ac4da44ff864e0e2227bc4ab09e7162c278c58d0a2a0822277c24104c9137e0dc84a089b716042bf44c386f2078406280e687bf15cc29e43dd86ee121409184ab0afe0f062c0858e87430ba405c839f8a76160426d439d81ce0c14255429583f612da0e1c4a1071206e64e3857e8367154c27541b18aa2154c2ba418b841205de271816d8b1a1452091c4850941046e1bd89e082330cc41b782ec822b0db411382ec822706ac19680ba82230f7c1ee83188217124407cc471096d008e2ba80098aa6137a000c00910a600041e083bd10f210cc43b4001852a21e408588730046218c0048853022a15ec27885010a0e044c4308001035e06c40ed886e80030024429800102ae20ea000c02310c6042c439815d10ae062c004885301f205dc0008110822703e40dc814b0225045643f8115087621da08ac4f9052a21e4433810b10e6008c431800910a603e408c813510c206e40a584c30225043e1d78458821b03e4087410b87420e7c085886f02be2184004885301f2076c0d7816b02da20fc43d805b07e60f6c09181408217057c430800910a6051c0af886100120e7442940238012214c41d802309de06cc07c810d035e070c08a88610236042a086c4f3021a2182279c15f036504360d984ef03b621bc279800910a605940b5810d10ad13be0d983a190ce00244298127073f059442b41b38366142443387630e5e06a43b641b383b621bc439886709e6081c00488530e621dec09381b30a4e215a1cec16b021b20fc01c80f9073e04741ce83a1021a13fc294439f81f213dc27c85790af613bc280810d073e14a21c7c30906160e3a294c05b027d0466004885302ba057c42b8873024e0462284c115107513fe0c384ee8307041c2248182827b152429441158012214c0a481530229046e277857909fe002442980f902da046c09e450383de1bea279c00910a6054c41d44e1848a006a111c21105ca088a261c5030ad613cc086418983c2077c37b417386620c62091c5030246277a08dc3f310f5000e2618002823303ec0c4811b02320f6c01c887b02e620fa264c4c909c113ee1a88290898f14242b58502837f15e427b4123898e13ea08ac1bf10c1044e1f8813c82030edc00d8123076e006c23980ad032d002601988750202045400481128a4f057443041178202045a265c3d3098b040408a4295886e21fa147c101079204520c3c57909fd047e27c857b0a0d018e14a8347051d0166198801d86de0bba004c02f108220ec00e8009042204041d483b907920f3c1e9887710f221f414182e5044a148c29384c5098e13dc2ab84cb023e218402c815100c5047e0b1816102ba21ec41f885707de0f5c01c80fb0746047c21f81870306218a1eac101022500ce080803307a9278e1fd805f028906fe0df886e93c30d9c197839693bf03f401c811c93bb1634271466b8352067c0d5866a8347068c0d6869c93b7041c06480cb0309276634b89d780921f224eac03707b204724e9c5710ae614621c7c37b07220e3c25a8351054927461bd82db065e0c624e7c09901b103b606380ec939b0df44e043f9839a099e24a8493076d098e133830904c50f561ea811687ef0fe41fb8356939715344e4c5810a75271e2c0854c938b09e415642ff860a0bfc25549c386f60b244e0c241055526fe24884b8937b0dec1678369072926ee138828a9373138c2c684d8936f0de4062848b01d2071e25584eb0aa616520e2c1c706aa07124dac0cd01dd26ce30085ff076d26c619681a508f926be0f289a6935b0dcc18d835b071126ae06380ee93531a5c3dd819d0f31269e05180e6870b0d741b982c1064e0e124d2c08b0305) (q (ReplayFast.packedGroup 6 0x8ec52c4a5d88ce2972554c40309451dee04e877b145529660248a58954f0cdc1c44aa5813e02e2551c46314b9271e24289c706ed2a8623e81b1070d2a7e166839a94bb0c7c229836314b92a7604f8a0693e70b4c1cd41ed936227cc0f64a9b8f32114c3cd4a998942074406d4a7b83ca028c1b98208845f032c53d4119845e025c08c4a97835a011c05a4a9588a611f2549c00700a12a4611d8a58951f011c0424a8d80e60ab2545c3470729218e0d6886295130b1c1544a87934a037a542c21906ad2a0e20e84ba937f10744df4a818af206c44d64a7f88360a9253ec31701e514ce2c88532873b03140f7848b07390e8e231847c827b0e8c09e822094f712440e44a79801202ea53bc143039529d603480e494e70dc41ab455f80d2157a2a1c5430ae929c641d83888887110c22c4a6f892212f2536c241054929ae19f828694d309ac1a24a6786a60a4211bc237079a0a42518c2c704e228c2532c23b0ac526ee16389ba94c710b425e42df82fe0b7a14cc2b3053128de0f580c5146d298618982ac94bf080c0774a5d93f60ba252dc4491349296604e8069016e162643d8508899313242c44a5786d6037252ac2d506d60ccc1cb4a53815607fc0774a47847601a4523850894a302ac0764a478a5a095a514ca290a11065605584710406065212cc32b089a0bcc10d8259148e0952016c02d00a1293e23882030979158e0348562949b081424884b6949714e42744a49860a11f251dc273076d12a619f84a893e30d0c1bb456793ba14f4299c9f10a65104e197856684ef09dc20982a48a6f0334079402980520142284c4e70a6e158a0f8c1f114761422523c30308ee02ea522c46306ed289e2268a2685470fdc151827a943f069450f4a43843a2852520c275051928fe04f81a5017528f623189e88abf08ec14d45458a8a157a056c4530742268a053c0ad014d28ee2ca81b301d528c620f82a89443121424e4a1586b6114c4d689cb93960b9a4fac54b13ba03924eac0a5003526e623189b7890a0dda439c30d01d911761e8823488b709c415243a188ba0ea422d43218642114c1b182e90742272418289f48b1b09ac14d458186820a6a2bdc00309ad15e622989b08ae702ec43d854f02f115c62a58178853309ac14c4569805200b4176456786ce0e52053c0a70035158e1ba8a30899f0ae4267437386e621ca211c373084515860628a208aa7067c50a452183de26da255c2cb0a410e361b989b8834706a40d1417b82622752074c37901d105e61b9838c81ff03fc0bc413f81fe05ea08ec0fb023903f607e813e828303f40a0422184220882112c21104490a6e1ba829a85d30b6417442e785b20b9a1c5c37307150dde1bb84aa81cb0de407240eb86f203aa256c377095912a61bb84a8853f0dd414f429986ea0a6214ec3750539150e2a9854289a7154c26945458af61512292c57b0a4914162b4850489a315a426843078ae60c1a2adc5730ae115062c085408a5f160429743458b1a0d12288c58d0a21144e28985668ab3144c2b040038af2000a2a3c5790ac50e8e2ad83a28a8b15641d143458a8a0d122a0c54706890c1e2a083068a87150c1834a3988c6283624580c5141928de05180e786f2039a4e2c327070f0dcc1c342eb86620db417544af86ee12ba4d8c467136126be1bc89ae93830b2c4e0411985b60462076c38101d926fe1bf89be88970df44e24237842a08da16fc2df08950496081812487370dec1cd439986f60e621cbc37b072d0e561bd839485e70b6c17942ed85b60bb2178c2db05e109ee10c827a846708541194235842a08d2153c37d054d0516082814485530df415442a586fa0a92155c37d05550ab61be82ac897b0dfc25e44b586fe12d225cc37f0971061608381848303041c0c049a5820e26924d5c381135503be1c080ee81e30e0407844b786fe12da25dc37f097514c61998530941707d450549e3820a278a4dec333137928d60638a33815607fc079c38101e528c607283410535284e1388290938f27cc23e4551808a086c130453186f60da4167839689ff161c2a9853089bb0dec4e3429586fe124414a404d86e613fc2a8854f0aa615cc2ba84dd065a06b402683e514250e261b98388945f064c2504023865a06b402683e50176008c23f4a2d8ade11e2515c379013a039a514c87b017505b60b6820c944f02341774a258a2a082a296c5730a59288e26e85730a320822509ca130175270620f89c094030ddc2458a008b1716341bb858b095507b6245837703da11a4255439d873a0be417b81c6899f012c2674a21864a122c0f7839c943f119c23f40f98702080c07c452b817a14aa4e0c38100e6270250ec04b010d27fe1bc89fe94270c1423f44cf943602142968573099d138e0f4846303520de404e8a1309c513b61bc84ec934f027405c4863808e02ea299c37903e2269a085c37f02151486120886289ab148426a40bd8b1a14ca05ac0bd05f202d2175c2db05d5045616d811494370f94194804b04760ae412b4a198aaa285e28f820e942b079c1044a138b1a284628a820c83170de40c5457f88fa064e0c9857e82ef078404e820902ee130a507c4db0a2d28360f781c786ee071a503c32d140d27ee4fd847c89ef0ddc27b4a0b870202ac06680f2941311c41bf81f70922107425e49e986e60d7c24289e889c7) (ReplayFast.packedGroup 6 0x44a4e1c4bf1505112e1b58a65143e28a421f40a782320cbc55e8241083e112c4e180a700e22744573846d094a0164116845894cb0dac21f8a29071e12fc20982af03562bd43d081ab15ea0274024811309b2277405e8a650f4928a60d58af515d61eba1c7c4bf08360b3454f838f07290bee1bc826b00d20ad457780e505f615042724245814e11c41224a1f897e27ba286c069047628a221fc7bd0a1a10fc402c1ad0e6510fe3b1843f03b612fc4c2450d813a1e7c51c87be887f075c3cf418f890a1224402418b88ce067c23e413f833e028c0c5411f86ca29b2044c1ab0ab621ec2868a1f1362253c089818d031e10fc044813f023e03ea586c453094121d61b281d9080608240c58517068621d2571c41d09792aae34a8ae315562c343cb8b130f72079404e87ef162a07ec3b581d912f52c561b281d10412062c3b585170686100c43a4b138bf21ee43f883770fdd2b8e34a8b0d0f7217e43f7837714121fc21bbc1ab013a0cb41bc846303d212141bb8ae30b2216542b684d9036611f408980b908a6007a571c9dd0a7a2b8a588c44d00b114fe29c853e93ef10744fb4b0f814e0912586c7b90fde1a543d48b0b83562bd2088c11102492aee1d983b104322aea3f5c4530fd50a9e156842d054d2c261bc80c5091209fa338c04b0ce12c1e119803101ad1cfe024873e945701244254a0780c2020a1fac47d0ada277429e89f1145506160458184848b09140b9414587ea0512080c10702fa0402502c31f14090e9e04e8a06821f0e9c0874b0580d20a6a560c48515812c0e36d821d0d952aae555869495832b044dc4aab834a1e5a4fbc471155612f2299c6d313ee1b0a20cc2b304250fae0518385034a21f44ef43e98d1229b433d424384860fac1f4850684870cc4420822d0a0e11cc121812108320f82273c4e70a652c061b783568993132405d4aff86de0f461e8801c95fb114c3d349cd8596273257dc4530f2929b624481d715512886229840314410a1e2018061050d272e1658a6c89030b04109427f89b627241b2831f08a60b9c13f8480857b0af410e89cb070d2be6201849e84ff09fc24e4af783561a3257ac1d502ed2bce507849e95e3283c10544ef86660b242774aef84d601a40728a4b05350e4e1c9891895db283c1074ae593ba14f45724aeb813a06ac2c54ae983d2062c1a184f693ff03140f089fe94d70cdc5354ae7812a025c00d458b88c607a410689ff0a2a0d0c2c54ae583d22b8e5228343145505b60f1816d158d2b860ea81d30edd2b7e04184cd15bb277429e80e9068629121c9c97f07262612170c7bd08a61eda064c21705ba0c6200ac01505c2032256dc15f02ba065a555c34915552b660fd841d14dd2b5e16a839689030b641b0854088f711ec17b848094db107c536444b80da112a2e3c5c70b92006a569c1e303aa2b4a56ac46303d20f724e6c41f13992b4e231836108a60f72568c365043a27ea567c309072d2b3610d8abe90c70cb44314a438646290a151c347054507c605181f0942b0c6c50a4a1f865a287a51fc32d147d2b2e242852892870da44a14ac980560f52556c32d155929061b88a4094bf02ac52f44ab86fe12aa252c32f09492b1e24581e3148915fe27580e884f30aac154824904f105ce16d8172868b27741bc84890986031417e834485470174151412388c615fc0914abd842a0ecc1d5836f157921a61358868958b0dc406e4ac38bee114c3044ac18b1e136c24e4abf865e0d9c4204abd88b2210255dc49706ad26ce18e83290c8522a610a821905250eb61d583b307620eb44d94147828e22a254ec1ef14330ddc4b9c30501cd25c6084857b02aa22c24b2c36f05d9255e055819692a7190431b821d0c8d253e0d589de894b0d9c176449f893e0cdc2524949866e0d0c2764415883210541db41cd8e8e1d14229874882f7041c08281cc81f703ec0bd493f943226b2464c0c5145523161ed811c917b0e2c0bc833505ea0a6a2acc11d07ce156427e48b7807601d2434c23b056e0a6a20bc417048e0a9242cc36d04e20b1c2038231051521561918178829b0dbc06c412d829a253c49f812d10a905360a68127026621620a6c869025225920a3c14712a605244624147829a051c45648a992e222ec0a989468af722f42bd88b7029622a22bdc1510af522f64648957029225ca458c8b1029a054c4a448b1917a051c4584a2789aa15524a1c2c5072915ee0ab8942879f0f3c262454586ce0cbc1cc44e98616015a109c35d070d024e19382c3009205e443e8a3e806b15141f3401f803e28ac075833d0186030401a83070126084c2bd444986be0d743eb41158ab621ec22440e186620bac08a844d011a038219dc4e90a72139c1bc806904760c1c19d829a93bf0cb405c4449865a26c451380b881c3119c54e40a98302112422384b6814b029407089ab018e03c404b80a913bd2ae61b78ab887a311641e882ec9573032c06e427984f2006a55ac3310229296e0e58a5b038903861b78ab481af035c1a580e0956f12242504ab5818e036227ac3270711043608683e70ab213d2234c46913d1029605289aa95670acc135829c9563113450344b986a212e2557c09f013a1bda4eac0a913a92ab618f83290d8927ee22989fa93e70da44f949fb93f60b9a1cfc39f05cd0326064827b06ad2aae1aa80d894b3))) (q (ReplayFast.packedGroup 6 0x29ac060437986f2074455c801e86f30b2c1b28071064a0e242a6852f09220dfc00f82db09b2282416080cb06de0d5c13482870ebd0b2e0d7807107060c941ae83890a9e0f0423381e50146022434c401f803e0b2c1f1836500e20c941c4854b13ba0de21f1c7e905970d8418f801f00e20e242a683e314862c2416587a087d7077457143e386c20c7c03883890a962774129801f803e01c21e0c79b141213043fb81e903e624b2165c07106ba0c941c4854b13ba007c16583798f4e07844648692859701c400f835d064a0e242a7887b0ab6152c05e89dd0a9a094c2298a151612086c34481ab013a044c23e847b008a0c041f18263055e0b2c1e042538d321cc43d6401f87420d7419283890a9e21ec2a589dd06f2094c3f484d709de247457d85f50d26119c0f2809f147e007c1f544ef833e1e5226bc35d064a0e242a5853d05fa0e8426b8a090fd5094e1d084ef08a6094c335891c850306ac34342538706114c49b8253050113be1d081af06ba0c941c4854f01c613bc286891d0d322a6c557846703ca0222286c19f03561a92277c35d064a0e242a5869915ca28243fb44d78706135c49b44e183c2280a213c2b30b190a061c18453142a24c449b8281098224d423881f7084e29ba26cc325033e29ea26bca090981126e20d8234893307840f2878a87d308743d842c9843a0b221e3c1d101b90f062b187a4873f0d4c15242c9863e0d84173427f82ea08ba129c4c1085a08d623881f714dd030e3f284530fdd03061b281d91551025e1b2856a80e3000c555406d86660b241ca406788e208044e140038006002434c400386d6019c50f806d073e002434985a10b3a1a6c18f800280db0e7c033800906d601b43488071143e1a6a038c06904d607a417e85930b2a14e40d98071060603aa048c3fb04f501b603380090122113402c859f06662af4036409584ce0d5a048c009073e0d94033836b071e02441998abd0d361a242cf8ad503a20252048c56b0afa272c134834480cf0e7c0048235012e1a32001c45306ca0de40f4848507820bf42c789c904fe281417380c10186009404882830502135c56f80670005025e04b8253057e0d9422986d304d6136429a852f050e1a02129caad06ca094c24c82fd07d2090c35686ab043a0f1a24cc58f0b26272429c84d90a650fa636d86d916060f1e26c853f05cd094e1b282530ad50bf60f489b8812f0dac1c7809704f3114c3494097955a0d94349869b043a025a11ac39f001208d413c868c85f701a4135836506f203140f0848901d20bec27282fd0a8109e60048279078e090c34443c78d221a6c26c81e913da26e213cc365035e0fa4129c1d503c22bc211ac0090d1a0cbc55e839f001209e415f832f06d609f41c782cd0236094c226849b09322afc43c869b006208d4069846303d20f1c27b84771321094e1b5838f04f2094c34480cb09de0744270850c89df100c1b28ad50d0909e61978279089a21e4270c59f00d909e61b5838f06ca09e434283c183d22b0213cc36503b22b5434d4253857e0d9413c848903aa07841948463158e2b5427b8a390b22113423b83030a5a094a13cc36b071e1a6a04bc1e913720f04173409580da2a42038c2b5053501b604a8097059a107c13c807100da2b9a26cc2bf04d6157a1cfc68b00130024121839e8993058c0e544a587422472121c4bf045b07ec4df4023865e21e2004c009035602742c58009073e090c01181ab09921fdc1168770874f085c270422d845a07642018af280470ccc1b58ad700462a44046809d0356253c43d851905b31dc4116c20f03b21fda011c33305b606ac04e80cb06d60dec0e880d305b20164252810f045a110c22c8357088a083c0d5809d04fa145428c89dd0ab621ec23d811307c60114277827b00be073c0ee802301d601a44164253959a094a121c39f00120e9c04e80cb0a1a02344a784d915ca1fdc04e80cb0a1a02344a784d915ca090c0ec877089cf076457c44c98fd61fda1d3c00903a2090a16cc1ab089a00740468239129d090e0d5809d087e1f340248113047321ec28c820e804721d43b84009804600241b58a1e814f06943c64009900a008c05387b7013a0de41b082d906660cb417082d50f7e118c004847d0472150a053c02309920e7c04e80a7152202344ef887b0f7e139c3c640a786660dac55e80cb048618ac04e8a91011a277c26c80bd13ba0e9c18084630ac6029a315c33306d62af4065862b048711342f482428c572a4404682b5074e118c053c62b014e2062548c0cb0a19008e01184c9073e032c196836b0a1a02343d882bf00920e3c54887b48a1b0dac06f4023813a1ec43df846300461cca264c36b0992287c19981d106d62b5c06988050a1a0cb43de87bf06ca048a286c44d00b20b82264c39f099214340d285510f191436264809d065a0dac3d8838f057e012428687b48aa312fc08544c9900a07443b1809d065a1efc3de87b106ca100c24280490992128a21fc46315d10026196847d0ade15d44e4800905ce154405d439f887e0e7c4ff87ac962706ac54fc09d153d27fe0d5809d13fd2a7e23381e514db022428c820c94cb11c410084bc94530124034823b0b12044a225c47104022a0a1fac1ab065a118c0f483f4873f10fc1b5844b1452287c0d58af506ca027419687a10f4e012410e8453073e) (q (ReplayFast.packedGroup 6 0xce419a82f501d2292c58242318462110a26cc2c310a912be15d838b091e152a256c1fb14dd0d0e4ee853d095a12bc1a1897286e707a428a851d06e614f441d8aa705fd05fe43e80b6820305fc08044d780921d32263c83b0595068602381a0896701243e241a1834202ea255c38301ed123e05e89dd00d203ac07483030b01120604e80ea88df0c9c165445d811a0162053c0a70d1511661ad87d0889f0b74542443193621a2a210c19f064a028c0f2841b86e6083220bc09d129d10161c180e301ed0fae0ec820e84e309c4544409585b60df413882c7082e02521f1c27113950ede16180490ae50a4e55a82eb011a2ac213bc37106a60a4a133c0490109025642c809484830b1c138841706fa090413b8267080e08a44dd4267876e099c4f343dd84e20b1c53f43d384e212aa1e6c87712ba04a44b4417b819605ea1e5c8050d150f1e0df811c878b01c433f42ef8a2613f2176c2ed08ba0bba14cc23b10aa152c05e8298877329c428e438f805e0f521bcc1a9035619a211bc3250a2a147429e883b046d0dde03886c0868b113401142f995ce016212ac23b05620952174c3cd07962102171c4c1123d0a061af84ec84ff0c7c54a427986522b42129c31f06c6114c0c581930ad508de5538a44844b08dc14641c786c606f6229856a83670da4169839681ff076410540e789d6039a050c38f08360b341a38349054a0c4c25a400381fe02843fb80030fde1a64089c32503d2118c04e8ae51292152c17c81c6800703fc34c80ff00061f5c29887cb065202841b487f703d206ac04e8ae514721eb4065852681ff044c07f82fd0b2a20ec0bb85f906ee1a520bbc325059503fe07f811282870d8c50240ff85fa163c26d89c903d2118c001814301fe05dc1b18453140a0f742b583f5011a074434480cb10ad05de2fa83770d25050e2f783770d1d044e05080030fb2050c26087f102ee0c94165854f10f61a6c0d5809d0226277c024808d156a1f320a1c0a100061f6429880ff0f9a0e843f582d312620ae40a187e282ef0e843f589368287107c17140ff85a6046a06bc227156a29041f140bf86c615aa050c0bf01421e6c0cf80ff0fde079419281b302ea136406b87ad03a207ec11740ff817e02843cd80030fae14c41b487cb01fe12fc1cd40ff855e0b1412987e0814302fc03387ef141203fc3f480a11359035e0f080c503a2035c046869903561dea07fc003017e1f5c1b6847104022b8c1aa83c7017e28243d681e1037903760d58176817f000c0a1827f01fe0f4c05f80dd03aa12241e2879715f6070a06ec7a90f4e1e2c192845306f102fe1b680bf16160f1434340bf8f521e2c19282cb09b2152c0e889dd135e02fc06e40ff81fe0e841128b0b03c209e41dc422581fe0e840a1827f08e21ea43d3832506be0b2c229854d1392136c174808d044a0fac1dc42258692120c1aa8a9881ff03fc0ea81e1028606f610081db124103fe0a1827f01fe1ea42f285e700060a0423884a704022b8c20e8351091a24a411281bc81ff050c13f87a9064a0b2c2a7887b0bca179c001828108e20fac241835101fe070c22681bd85d61e840de87a510b20b1c20b848e837b0adc0de42818f462c2c347427f8286000c13f834507a60a041d0840508a62bec3d384ef09e1101625f8936850314c408d82af058a101406281d5078a0a043c944058f421e94129878a87a71e8c3c883c5833e13c21a2c143068a0f1422987a716161a4a1e2c14304fe0d141d083b9840224aa171c369058a2b3c22d428180d215fa13fc1dd093211c44e141bd837a1a220a1c0030502090c20284a703f62b64496847108d612cc49482251256114c0a180c315f613bc192827e828707ec495892d096611c4185849106da210410a823105c6067c23b85e1124a214c218814285c707ec48d42258742116417183b9080e08c41e983c5124e248c489892507de009c1eb8411044a14942b244058fa60c940fd8ad908e21e440cf827f89b206cc0e8827e868b12fc2a242818922000c0f28281089a28243c88afb0bc617841b68ad9061611ac2378841046210841a283b68503090c0f28a090f2e0c941658ad90a9e117c2ad828108f90ff60d5868e87c704645878ae68367119c05181b2868b10140a1c27302860ff20d9c18d0a1e20ec0d9834486f3062c2b6857513ba20ec1a2c9af05f30ce41c442cb86be0e22137c35f064a2a82136c41d14c9094e034832908ce0794051833b01d506f604e8a288377285c2bb40fd897e27ca00fc2f91491000e00f82cb01fa1eb43fb81e108c6122c5068a4505f2165441d800309021fba07ec01f05960d9400180fd018a078403885610846138408fc1ab0d3503f63d487af064a118c0f489e8803f0b2c00f80030fde0c941ae83890143152c4ee8252803f0d9403883250712152c2a689dd0a22136c050836500e20c941c485550a3e153c43d82cb003e03f407f8379041903fe0e8836f03ba1264103847115c60d5406d8689011a269a07ec2cb06ca01c419283890aaa147c07e8379041103f6165807109b21e2c1b283250712153c43d81dd0d1206ac4d3808d13ed028606281e103aa12241a284c3146e15ac08f81bb037a09b413780a1089e03fc26380fc86f306ac34442cb85960d941bc8071064a0e242a5854d0a7a14bc26d82fd05821dc41e0c40300c2) (ReplayFast.packedGroup 6 0xfbc4b6428d8c7e184c2d68a810c710a2e02985e6837b12441bf821905ba032c5394173842a16b42d585b30b5e0ac4229821d1335032632384530c9d014e2f985eb00a60eb4145828d064a05cc15d81790a1e152c2a689dd09b6032419885af06b606f42d9417385aa17cc2f58053075a0a2c14680ab018e0e041928217057605e4287854d09b60b5c23881730c120d7c0de85f685af06bc16e864f15760d7c0de836f0c8d0b562f583ad051a108c1c180f7051a17ac1d681ab0be60c9415d81790aaa147c2b183eb0b910a3614680528517014c145828d84c217f2145c3ad0bd617cc2f1828b0a3a20ec15d850c8517067c0ef820c84ef114c25040c98b6a0dfc23880c90792026c261859684c30854005821700260ccc16a826081fb170c038863a80a717ac2f980170026014c2f68277051601d425f83b30756138422b80fd0b6616c42d7859708a601a448640fd87660eac27084571366002c0098051042a03f42e282d70572012404e806905a612f452340fd8016004c02884bf035603f458585c10092114c440428b897e131207ec00b0026014410a8645082e05a42e480f501fa211c10e863e84ef0dac2f9823b035e002c1d883b30032005c00984e1092e14441468439064609dc0ea863f0516171a21cc63d0c9a0bec2e2432386d60ecc0d783b1092e14441c1800b0032005c00983230c7e01c42e3432386d60ecc0d783b1092e144419185bf0b962b4c2e04323870601c42d6428d86d6085410c828c84ef03742e485cb04ee1702146c2d305190b5e11d863d0b8a0a2e158845484ef078c2bf40538bda17f413b85f3064610642a7852d04fa0adc005801305ae014c1458a1b000211442cc428b8ba6012c00042778be217cc2f585fd056e0c8c13b81790516153c2ed852d14361cba145c1d30be60adc19181790a9e1554296851f0516082c22581df0c2e286c2e6428b887a10dc1454277835e130427481d303b60dc410a82dd1066264c55d843904ed13a62ed850f0bbd0986027826089c30cbc55e44a18942136c51644c589d20e6222ac0c5013a2bba228c049008e174215ec31b0579105e2d980490c65053e4b8814e8517085410c837105150fc61bd836b0196113a1ecc1ab08c609fa05fc27f08a615bc26d80be87ab0e04066844e87930e0405580c8877f138435843a5914e22d40a588c28107020c1c3414186d20e5207dc09d0281036607d80d884ab08ec10e826b04aa14ac14d42f785960bdc4db436d833a067c3414089811214620b6c1a5013e119c0f3816d14d90cf6132826304560e9a19dc0f50ddd0c1e0468416814312fc05042f583ce159c0ce8a10851f0bd4512423383aa2802111ca550ec906860d5876c806b11542288034830f0cec183833d14e905a603482b9047602742c4852482830cac0248a46824b288c29240fb806208ca059c327012b027c0d0405b8f0a0db404a402b95c21d82012c3d90056054444a802500560544019889c804b00ac0a883d9112a00940158151051e227a012c3d90056054444a8025049e00ac0a88ac91069009601580b3077e05441f884cb07aa2b2426288a3000a00bc41a83a51126009429181bf030e151c07d889702ca05a40b38125113622844418a5107ae104402d814103c6140a059c02b02a20f6444a402b922a0f6448883d5098a00bc01583c9121e210c48b8139016619a2012c02504450f660a58157113100e609583d900721562044c46701110bc601982f08b1b0c7c22984af13a6062a08ac09f0229162e03987dc8afb011c18284b985ee02ea23bc02901b10cd60f4857c850f09ac1434259863e114c23189c6816f12e419a40b184b2023405a80b708ee02c22c0c55b04fd134e269851c850303141404191820e040c0c843cd819a12440fe81ca8213042449e8131079904260848137079912f641f824f11fd0ab61028073097a0d441aa82ad062a03ca2bfc36308a627e22bec48503b227f4522457b83aa07643bf457783aa1fca2bac70903aa1be22b9c107020a073a2b6c0c714bd15ae3dd87b30acb01c437d45638bb6000c2db456187ee1c222afcac30c0115261b282868a870b843dd43f788a61c0a13dc3f7054209ea263c4c70b0d15061928a3c8a7f0ee4105453981ea14021ccc36b01ea0e62298c35f064e0ee42984423880a000a1b9c51506e6108c29e82f713e1144e05584ea83ff07fc28940b9813e069405c4535833a21ba1a1c463035613da180ca7d0979084e0f483431449084615982130602152a09ec211027914ce25986710d89053e2bd88b102b2053c4524531833a12ba293c19d1549149619589ea8a2702ac03984f9818e03ca12bc2c100c212a4041ca2701050886110852509f102c619583030162095a288c381018e113a287c50d0a922b1a286c32502f10a7605e853d053913f622983f489e30cb40d5847c868b02341a240f1818e03c2277c66b135112a61ae82c107150c061ba835d14d10a7e58186d084cf0b0c133429d853e0a7418084a889db152c29e8ac70a9e118c04f81e7011113ae07a89aa89c3011c39f44bb83ce27f456544af83be280a245c453038511b61af838a81d30aec247854b01d10a8e1a982a285bf11b416f4115834a0452221c9db150d03860d280e086770ae419d433594c212ea17ac0c50a7a27742458a9c81d301a415d84af02f2)))) (q (q (ReplayFast.packedGroup 6 0x524110807b111a055c4854221933e055c466414991de01ec4ae410987ae04240a4823f02ba10ac1de8221006e240c0ab888a806f094403e83e7110e157401b83c6844301ec03b88b30072092c110442b885623b403e8884885701ec0a8c077115905260a881490296223c03d88ce821304dc0988151021201ec474815d11cd04264a3815d02110546215807b110a0544478442b915a05444af4419887a10bc215842f087a1062216c4190857241403e8890883301ec03b88d0847f08fc03b807d11e5105e41c885f0292214220ac00d15251046025881087870d2427d434b8696299a18ec31d08b60c4c54142c593aa03b2126c2c50612250a020c04100e90886177866c804f0f0c0138129006e093411088c487e70e9c38343f195ee1f221f7c09d00e206ac21f87d886ef0ddc36343e98d66012c33641c5838a196c0258650838b011c0e243db813e067409240e7818a039a1ecc6b500e21aea10ec65d0cc2087432d427788c6121413b43d58d72114c35d42a3890a20041518802879722fc4a58157130103ce23980f287930fa43d942ef8092011c3a0411d87e600dc1ed811d05de1042112c00704ea08920ddc1bb08f902260f38553013e02221dcc20913a613c21dbc049009619e213dc34f04f50d962b0870681ab0e3c06a42c9842e0b221a6c49106c902461a6809081630ca405843b196162c4a13dc34704f50eb615a845480730ef401c4109808a042207dc2b901f50e9e0d58654874719ac48c4265874e09921a2c32d0ab621ec1d18345152d0cae3708a010d5d0c8e35881e10ccd021e02482b9010d0c760b58a3085930eac1d982c881cf0784073419b833606740d3873c85630cac1914255863a0ac412a43a58de61c9c178872087371a0c17886cc8703107c162437d83c607a4389428f83d20a3a164c2c904322a3400b42f7833a0bda1bcc063052208a451d42c5858a116a1b9c4bf09b90db6238820312ad0c5e43081fd062e14da1b2c1fd019a073a0cdc19b0d450d4626f82ca8337066c33940f981f20d5452f4323833a288c293429580920ae4042407f834e011c10784d300fd050614a830b02810c461a88353039106c60d8818a85ef079c19382090a6a0cdc1dc42f386d603d41cd42f1816e13fc060415382a60bc44aa8159115d0bc60aa8157118d054e46a896102a6265202fc05f06ad04ae095896285bf21c44ac8137132d0b760a8886a85170a2c4b783a50292254216bc121135108f60908697047a1eea16ac01706fa113a152c21704320a9400b42c9883e005c20a42bd8196072a0e2c0490dcd060e0e2818303950ade1c2809d13e90ab61b1848503560a8e2318453145e09fa14dc20b0a2a147429e883b05ed0a664fe89b8851b0a3414c894502a222aa14cc157029622e2146c8cb12b605244ba425784ae0db43bb428b874a05440ab8940850f034c4d54239847202ea137c2d10fad09ae0d586988313062424c86f884c30cbc1e8425f858a284a12bc1ab06da19f2017c02f01bd08fe444807b117508f60d38736843f0b6c58042078d1e19540388696837f114c16441bd83d20dca0d1c32b076d05c61b1817081730cb405c40b786ca02da00cc32b0031065e1ae82bc81230d3c151405f80be02420b9c18b086105c618f89fa82430de41e540f38242065a077c49305bd035626582f081930e041ab831101dd02de15a8286816b26d418b886080a708142128073016e0ab4258830080330ae452c40178032038c1d685f30766005c1d5801300a602d4314862509c2115c311845300e201d4310806905a6241c13082b90c3d02d602985fd05160fc424884e10032038c1d685f3002e004c03a80b5019216d419a859a819306ac1d983ab08ae01a457580c911f902d63278aeb0b65014e05a83ad0032014c1c1828b01c617cc00b80130c520d7c202807502ee01a415d854d11ca14bc2608287037a188205ac01908460eb2029c4230ec5006602985e7016a17f42dd80d501ea0c34066800b00320dac55e89ce81ab16ec07a81f90b7502d62dd828b0bd6035407983ad0be62af41b7833102e2118c19282bb02f2153c2ad887b0b462af4198836f042a06ac278844d05e6023422880b482e30c9432785b50c6e0b2c0d582b7076e01242a783050a5a21ec058826e81ab03540b885eb0c120eb423185f302e616bc15d81ab158609ba0b9c3d509060eb4229835f08c60c941c485410386153c103858082e303cc30740d581e60dc406a862d0c8217cc1d683250832153426d864f0192139c2ef40d586e20d641d683250be6035431086230c5210642a684db14421d8a06ac3ad064a17cc06a86450c72121420c854d09b603042ec40d5875a0d641a480cd02e214040fa8a0b01aa05840e54171864a0e242a7855b02e218641ec85a482e3152c29e8acb09da16ca079c49107aa0dbc0de83b3075a0eac22b849107aa0d6419283891412153c2ad85f3042a085c14682b301e60c3418b8a4d10c2102c216842b0532097c0b9862f0c2215e431940f38be60eb424883d506b20c941c4854b017a28240fe828d056609ac1d983ab08ae153c2ad854d09b614bc25380cd076226d407980d500ca0f3456c81710812117c4348ab3053608f411f81a304ae1dba0d1c1a30c460f042ec41a3864a09fc50a84530346087c23c83e70aba06fc2a388c50822) (q (ReplayFast.packedGroup 6 0xfe3f980790e1100863ec870b00e21fd200ec1db03da07c425f801d06d6003c0e881090fb20084166820b007e0cbc2b4811b01a6013a01fc6db0e520024417402182120dac0078045065e15a401f82ed01a6008201fc37b019604241b5804505b6017c19781ed001e2954069802312ca2bfc087825d0926111422080150632073c01f805c82130114016c2d3001e0cbc08d80d30046259457f8ab5021200b2022c1ed03e212fc00e800f008a074410986db0e5201e4417421383a2082e305869b0ee2007c3fa41f1803a12fc3fb41ef8f561c1c3ea82fb0fbd035e16780d680230dac008413d827a145a084c441007d00760f6801d001e0114076c1d10d2e1c1c11e8108802303d4008401d801e007452a805480eb07a40764021887a046a00ec4a703da0dac007839101a6008400e8569009f008c57f8441007e013a02ec1f3015d00fe01e803f13a100760e8801d03560fcc349802583d215fa00ec48508c6074409184f703d20074330402181a60e441c181d100ea01740108065081600920f6c0f506d6003c008ca55000b031c002801308ed00160638477082a0014008803b058902fe19681ab038e02fc2c3830514f1073632a80710d1d07161e28652814f029c4d44037806e20720e0c7b10f6a05a434541bf8d5e07bc33241ad8a8612920d4c7a316161bfa078c3a1108a24744ec84530965032632a80030d2d017e0e0805e816b1c1c14787aa8123031c24881fd016a032404880f0834b07f407a80f102de02d20c7c81308a606fc4e483df0ade160c4d881510ff214040c740418082150c0ee85130f1a06940f682a30ffa0d84400417d89ca136c3ea80c10ed903fe0608a0f01fd055e231868f0d2609e434641498d1e1a4c5698688808709ac021413d89b60302076c48501da078c2bf83430cc103b632b82ad0e21023e24286ef0dfe0bc4380401f83560fac28c887b0ab6145c26d89c9065a114c1b1832104fe054400f849f09ce0b9c047846508c2121c2928401027903560d58321011e0d8c229832d041e01e40dd85170a32119423089c909b6156c173815109ce11ec1dd824f090e04f203fc26b065501d600e87f680bb1b8433281e9035a2892021ca010f590076575801c804b1b84332807103d21b3c10582710a2a1b5c03481ac80431b841098664801f003c3dd8021087a010c0124041937212142c784db02a21eda01bc71b00e22052012c43d001e008421d843702c21d8c01b804114aa0bbc012404187221d8c090828b099600cc06a82630a860bbc4364037804205840b5843d001e10ec21b84bf0706074435f86bd0cda1964231848507b2010408d8a55006e1ae41ea8aad06c61282020c4630b4e0dac032839101a207c4290825f07860a4434e86a70d6e073c02e84cf02fa0cf4359400f804210f421b84bf001e0104021c16b0351010603281d102c201043c4875b0dbe069c03f806102ae209a020c1d10082121411e81d10086083c28a851913ba21ec03a81e90dd21bcc023807f05ba217203ac48109ee15f437440438cc607a4105851513ba14f417f80ea80831d6439586dd008e0522007c4bf087a00840b581a9086e01940e281cd03a2003c37686670dea011c03f80610e46018c01980ec801f12fc21d843d004205ac0d4843702c201940e281cd06d60dec1c181d1000601c41c880d101a61f6412f83c30522018c1a7805d043600cc0208075001e0044021833d0632117c11081cf047a111c145817104c21e1a110c22113fe0efc03c422186460a3434241cd890a074414c81e9047a083c28b851909b6054432a86e3068a1c0a0e2c1d1038a1d7439686e1008e01e20e2c1d1047a083c28a8709035b07a456e41a986d603d4275830d072d055e0318033051505461b18b0c82970dac07a8873072d007623181d1065a06ac0dd844d003a158203cc32d0356027411c4021887a008403c4149834e042209bc823057e209a084c09d03d2082c28c887b021101e611e8867106e01e441e410d80e20fbc3ec82fd0d9d042625c8ae881db0484427886b02ae20da01bc3e5044206b43594025804a2122010c43d087610dc21784bf02120084265803304c603b4397803702920432076c03304c60e3c0e680ed035204da076c1cd07060f9407680f500c6011c1bb81c481db0734011853306d60e5c184830d055603b40a58151120e236c17288fe839b011c02586c682a30f9402381c500d21b0a0a5c07b11ba236417288e2826f262403d88f8804310f421d8021026d043652a810d00f6238209bc137120201dc466413780f601f44464021821210f421b842f097e04dc01b8021085900de39781d1006e04340a4c0f5038a05240a584d70ce9052e19a8aeb0ced05261db8750821b0dac1cb8309061a0aac07681c511be01a43a98755066a1d5a01bc2510ea21d3c3a684bb066a1cec4f081c480430f5c1258037029200841de810c82930544476403787ae1cbc03d807d110a223c1de814b006e057411f4137829204dc09c843d1299052609b813900f623aa084c43d087612fc0e8810909960e3c019802304c607340a487490e8e1d2c3a2874106520d8c13b41498822012c40688130292203a0e6c31f039a1d04128824f13350c7e025813904432034409880f1022048e1b18453063e048a0a4c363063e09da084c437087610f43b184190212) (ReplayFast.packedGroup 6 0x50c52e83df0ee6160c0e34067833a083202dc76f0afe0012022c2bb064e0a742b84005800a1da2011c2fd07ea1644226887b060e008a002c005044603d402286ee800b0114377867b01ea1d8c0d5804904960d9c0028844808b1d8c03380af065e0e0c55e80710196090c2ee87d90d0a02740d580b10ef201143c1816900b50116149845f008902c6057806704861a140d581af153d019e033838300e20cbc057877d06e61e02033c76f015e07540628b0b03c204fc34280670cf902be575867a815b2a3c39740a78a2a147405e883b117901763fa805d0e0d024606187ec811f0d7422c4089864e02740bf84f4810f1f841e987ca810727043da407f861611ac1e8401585820052021c2b5008501d6003839280db0ed4164406991520de202fc49514ed01760f48515037a277429e8339066e2862025c2bb010901061af8350806f0d7c2638ab6803b0124058401586ba01840414011895206e425482c10a9a14bc1e0400f82ee155c1f5400d883a0b1c18e400780220dac0078037003a0dec16d84130a8a0cbc07a80d101a62bfc4b283af08d6123425a84b706ae0a8413d8015001a001c176825b13a20804057402580ba2042008c00f06d627bc01b80a1003a0e0c020801100be13bc01286970f921f7c0b48706804b012c012405f8df6029c0e0404b89de0e840388365131500963e086ff0d1e013c3e74011801e007401b804106d627bc07a80910022017c27780250fe603c434b40258096009202fc0a70359012e3358a2b0d321a1c344858d0d2500963d88af70f9603c4012404186d627bc05083830216017c034806d008201d402587030d26013c3ed407583de1fca025c1cd00e21bec384804b0df101b637e87a10f621f243e58b0b0d1901a63ea87b30fae06a4347405f81ea03e202ec1090d79012e02480be80831a2c37d87b100821ed2021c069091e13345034041809208ec03483ad04aa200201bc0430f76010c345804300ba0024007807500860174004801d001e0e0c0e8804b008200dc40f839901ea0ccc0c7404b86d61c5c1cc80f506660014515880c8083012c021805d001200740e887bd00821bea021c0430d2e010c3fa80430096003c0e8805f016a0dac07a800513ae212a02fc36b13dd010e025804306d60074007838300be1f640388667073203d4063832f0666036414f892e80bf0074007838300be01b41cc81cc80db0cbc0a4405f83a201fa021c04b003a003c0e880430a8a03d40d5838307de1c2c50086f880870e841c183ef0086021c03687eb00be24da043c33307321c2a021c1ab1402010c15687a680db0dac396882501ea0014515404b80961eec025800f003a0e0c02e807100da01d62a280f50df501b61c1856b05c20e8407a893680bb00743d9404b80961a5c025836b00ba007400780750fb220ac3c4806d059a018409b88d280eb1f7c1b5800f13de0b3417987c9009203b2025c05d003a003c0e8804b070601d404487d900e2021a044c46306d60e0c4f7868f00e21a44166841305e6087433083f302e101d61c183ef00ea021e04382cd0fc5021e179870a80eb0e0c1f781ab055a01d4166848508260bcc3e880790ddd012e0e88383003a09ac10785150a7a043402e800f009620b439682cd05e501e609e83ea80bf03d4385405d803a003c02e87f30fea12141cd8485052e017c1d2809d00d207a40be80ea80bf0e6407a830d03f1017600e800f0706074402f80790fb2047c038805d0e1501e614b838300ea01e41cc8539065e0ccc277815680f312140e2833505e2197203ac48507060fbc1a181dd011e0e6418684ea80bf0dac00e800f070607443b7826b041e145428d853d09a2043402587d90dc201844f780871049012e34c81d104d606bc007808900961c3402ec0f5123d012e29c8708807f1fcc38487cb009e1f8200ec03f003a1a2a012c6c90d8e1a7c35482530d890076012803f00be074400780d7003a26f402e807505a6104c02586d50d5603140f0813f00ce1a8203ac6c70d5203140f0813f00ce1a7a02fc00f004a0b4c0a0405d801e26f433286630cb6197c16982b9082602b4330402580be003c0128545065e01e406989650462008a012c03f021e074402e86d50dae1b6401286d280bb00fc07d404b857201a400789bd03a20174484804b02ce05840b5816f12d625dc4cc89a1023a01d40df40fb81f6043c00780d705a6003c4de805d009619a2087c1d1001e035c33186650cce0b4c209866107e6048a07dc00f137a074436582d30d8e104c17986c50cb607a42bf86c881ab114c1b1827f03262ada03cc00f06f6104c2a2832f01a2034c10f828912c90076007801c807f003c01f82d30282076a02ec069057221fc4848415116d00fe07d800f137a00fc007805f05a626f4007841303a201743df80d500921c2c03c87f481ab1e0c38f8821104618d406a405d80ba12141d081d1021e012407682ad068607a439283650572268a087c48507e21f24091834303d21c7201fc1d10f96012401f87bc80eb01d41be41099036205c027871881f7003c06bc2d305e5017e007894306120e02027c23b05720dd4196809d00d205a407d850908ea061a016c19d013e077c092401d884a0932007c01d001e0e0c008856b097e013c00e802d0f7e01763dd87b703a20484091404f803a1ef2022c37b01ad))) (q (q (ReplayFast.packedGroup 6 0x28243fa40e7801e1fcc0e8835f0a7e0c9c34b401180221f5206ec00f0fe6010406180698f5607841408696808308f400780410fce074449f40418082081403480c9815613e40b3836c80d3003c020809f0f561a5c3cc85310fe50106020800f03a201a43d587f503c60a6a034c00f0fe5010600787f30192003c3fa848506be003c00981d10d2e1f5419382f708de0dc402087990a9a155422680ab03ea282c26d84d501de0194251826707fe1f2407980688193003c3f980110009003e007809c815b01643d0400f818e076c00781d1047a0c94009820f0a3a20ec23784d9071214343e5835908920aec05687e0801f08f4002800f0d310246009868b064e074424282cb0a9e0104296887b089a03243c6846903ba024406980590f62024c3dd40c9889a1a2c1b780c714a607fc06987b500b20aec3d8801d0f7501a616880688187001c3828707013b0274061832503a21ef438487f70d3206ac53d80dd0f3628243d6409d813a19543458405019102760bb854f10f6039c37d809d10c61cca073c1770aaa147c0e881ab041d030e19281d1094e039c06182cb0a8215540f4851f07e6083a073c4a7000e1bec26084050242247a06cc2950f8d030e38487f70d32044c3f940bb85d2102205ac00703361ee2015c1d301cd002e005802a8163002c05840ad80160902052c00b0201025e0058ae68123002c052408f8016141a040c00b07f1006e005801a80db0554036886b024e216a036c1330252259a028c051026a04aa028c93b025e252a013c97f130625f44a58865004e258a026c15502b2229a00bc0070121004e2f480510bca013430681e3002e167c1938013015a1812026c0510bca005c036804d0b7101b60368016809b01342f0859f0a621812028c01700a216e4036c4230bfd01463028017020a041c1a6860d0b3e121419382cb0a9614f429485e103ea064200bc0170bf501362388103020e080c0558198802f005c003804d0bd2167c30285e50bfe075458585b901ea15b41d1404d892205ea00bc5e90bf6183400b85b90bfe2bac2cf40178b3e27842f0816d0bfd004e2ff81ab0b3d002e30080170176002c31f8629157a0dbc27085b30662192c06181ab070a18cc0d1854f060a156c296887b003a13c2005c06d002e2af419884e10176180406c835f0016187c2d4804d0b9d002e00b84e10c0202ec06c81770aaa135407b800b00262af419880510006165c2de80811455005e05a8017043203ac05d808f0c52189c311862108a6065c4e5861e811f157c07580bb01e201b407d8017083e0a94157808f0a9a136c2978219139603b407c849d067e1214142809712a503ee31e84230b7d03e60758017083e08644e580f107660eac22b80f90982025e04b8643032e18c207cc215133a0a0c46b40f1817618fc32280eb002e08644e586330abe065a04bc0eb01da0c9415282af070e153c2ad854d09b6025c0c580f1032e187411a861481e3186c11a861081db0d6c1af864481d702ec03680d8816b005c16680b481af031c07a80d681b303f43244081802e086410b82a700ca0e0c005801300a2085407b85bd00920b0c05d89e50102211c2df84350506212206bc00714ad03460ec84ba811f023c1c540c38c960b0431f40bb802e0b1c05ac41f0549019e0a7800480570dfc12240058056076c0338763000a1bbc211876c80cf0014015876f00ce19ec3b68a09013e030c3af409f819612441b782d503fa15cc0528ad901a601fa02dc325036205da015c67b00b61dc401580b5013d02ce06580af880a2b12015c02b0ec502b629d82ca8057068405685550a3e00ac10740ad800a0c9c057409f8ec61d7c05680bb013e07940ef86f0813f1d7c05680bb0ec60014059819d013e0014193841a8177019c0658005070602b407b875f0ec607ec11781750176117c3b7819d013e001419382cb0a96153c285887b031a149c0f2808d0de60534061ca810ed102ee0338491019607ec0e5816314dd02b605d81af0ec60014193876f0596153c2aa887b0a3e135405640bb8ec61d7c002876f0a621d82059c6f10a621dba057c2cb0edd019e3b8805b80b600143b68763022619ea02dc6ef0cf61dbc3b1876d0356118c002832700b61da41b78541059608cc0f3854f0bae17543af87610ab614b443d8a0b03fe01ac278806f0ece113415d82f9003a1d9202dc05b015e02cc2808763000a0c6c1ad83890a9614f4033867d15961dba033c05b015e02cc280806681671bbc3b1805b00061db2058c1f301e6141a02dc67b00b6019e00287630ebe0c6c1ad83890aaa147c0f38066815b1cbc0d380050166011c10687730176077404d853700ca01cc05682bb0ee9016e02d80af800a0c6c1ad83890a9614f43b18761158e1db202dc05b03fe19ec3b38a0b00ca001415d800506360d6c1c4855509aa02b202dc005080a1bba002c7630eda02bc3b8867b03561dac3b7800509fa016c5518259011a07740f380b10de2144c3b940b186d6001c065833b01b5016e3b781e303aa016a057c67b0ed6001c05880af016b032c24881f7099208d2057c76b0ede1db40028763015e02d45858760816b06ac37881d515da071a058c76b0ede1db43b180af0dde0ec43af40af86d61dbc00381a5018e03d42b6822301b6095c04680af0efe1ddc2bd81df05621a0a057c76f000a) (ReplayFast.packedGroup 6 0x1f4c03c8004804b002400c80d7040e12fc06b800f004a0fcc12185751309009605080d706d6287c012801900561f7c3ea87c905f605a43d5855105ad00ae00c80a1097e035c1b58a1f004a00245858071045a1e8a012c03f0d31007e34a870515ea1ea2004c02b03ba0024064801f004e0b2c2aa851f0a9e21ec01282d7005e0754107402f8d121eac3c5805b0172024c2268afd011a02b2015c01f004e0b2c2aa851f004a00ac0ea86890f5606ac106402b803e009c16585550a3e08f41044027864e0c9434b401f883a002400f8195004a031c0078a4f069212340c280de803f002434c8327003e00943d680c7001e1e6c0ce81df004e00ac4bc883112f6261c0db81b500a61fcc3f08093042209bc3e5402b840a0022013c0090d321e6c01287ad03be067400f82050302123423580a914c6261a012c0090047003c0658491079a07f420e81610601004623589a500fd0026004802308460094013801108461eac3cc80a300560012008c7df15b2001418983dd0021009e211800f004e02cc017800f0faa08b400281fb08060acc0ec898f086a2632017c1e50f31009e0c480e8804b11c456c80090046108c03440238e0e0024011800f083a07ec50484ad045e1bdc185846b134a016c57f83f6804700240bb85550a3e15d41d3820e80130024384401f806e0b043eb400988461fca003c023000e04ec0048485000a03040ec84030b0a1414030815a8013001c00480d700460e0c002870903d201c40218828800f0e0c011801f00e2035c38483830046007c03880d70caa007c0d58463000e121401384f6800f007c0d5802f00460e0c038802501ae032c1b58019000e077402f8703065e00140ec80bb08062602017c023003e0e0c03880d70caa0ab4013c1d90009007e00f81e9004a008c003802703e60af43f9848301fe0012013c01f0f320bd434b402581ae008c01287ab004e008c0128577051d009e011801f004b0e0c0388655070601c40d5802504661c22012c38300e21be2011c0d700321bfc00c80230fa207a43ea83fd04b21f5a011c01901ae1bfc3ea868f00461f5a00fc0d70e0d005e11380171569006e24481ab15da054200cc2d30066001406b801f003600641998055065e00940b0823d005e076402c401f85a6001c00280d7003e032c00d801906660cbc186830b06120da413e801301be019c2038433085202c452d802702ca022c1f08080804f015411e8183013205940188027004a07640174025847a0e8402a854300da21b200fc007000a006419983090702009400d8055065e0da41698225007210dc0a28433028e105c03682df003e094403e88c680730a444f1814e80370064184838106660c2c00384bf0486015c11e8985004a001200cc005036603d426e837305a60da4003803300ea0234067807b00ee284c1488063029e09d44f18031020a10ec0b0815d02be054c188808b0036006402a803d049608a405882d7009a23ec4b3803912a10066003826500a2020c33687410dca00643a1408383b2007c3ac86770dd6013c3aa407b85a61374019807b086e0da4003829100c6053c13a827313c608ac114815f0622029416b83ca80f7001c169803300aa01dc0a78161047a016203bc43709b901d606f8437069500ce01983cf00c501b617783e8804b01b401281d30e2a202c3578809009e201a036c1d903ae1ffc401870f0ff6013c353402f8f7a1c2439c86990fe6138c3fb40298052037a004c02f083e0b340b082710296002202cc00710ca01d403d88f4801319a439b873500121b8a017c00502c22734166841f00aa0aa41fd8353068e0aac1238249061e0c541848271000e0dec08289e300b20fb4047840902220144017811680b30b3420f81610552278c1a382ab06260c5400383a902be0c4456d844280a304b4028805900da04c409c893880b301b4096884f025e213200fc7510dce1d34575866e803b0aac15483091515005e5208096801f003c00387ed001e001c3dc801700071c1407b8002802f001c007801d0b16003c00387b90d2a074400f8797016a016403b87ed065a119c0dd809f002d01de02c8007001e1ee400f80b50f2e1a540e887a903be1fbc10287ed1236119c06a80d307b60ee43f28b110f8d01660078007003e1e5c3f8800f000e1ee400280d10fdd007e00e8065001e001c3dc86950bf2074405587ed065a06ac03b87f11402118c3d4800503ea1fbc1f5801f050e06ec28d87e5089a134402c80d880ef28240ed401d801e001c3dc8695003a06ac3f6401d801e001c00e8a350f2d0076003800f0f721a5403b87a903be1fbc2448083040a12bc28c887b0fda007451f4083801e001c3dc81d109e61fc203bc00f000e1ee40e88a0b0fde1e5c25d87f1083a0c5a00ec8f700ee2302007c00f0f76003c00e87bf03a21ef424281c30a86020c04880c2803b003c00e809d0186033402987b50f7a0aec236854f0ab6021c04f8ad914121edc22f82d704fd021e00787ba806f0aec1618086803b003c3cf809d0186003c3dd81d10f7a122400e87bf091602443db401d801e1eec3de832503a205dc01b854f089a150c296887b01ba1ec4161836f003a1a2a06ec36f0d160cc402c811501a615b43c6409d801e1eec041c0e301390106345838d138a1ec415d8082801f0104061800f01ba039c0f281e90f32)) (q (ReplayFast.packedGroup 5 0x277451b878d04da0d545624005800600143dd85650006035c3dc4005800612a42a7855b10f61a2c19380050f1a1eec049817301721ec4226845d0a85001600180050df6031c519806503fe1ed4254854b017a109c181868b0a9e21ec399800310c61eea002c0030012002c03289cd0f6212a42aa84d5058200140308a1d0e65002e001800b0f3e031415b868a8017000c3de800b0006002400084a90a9627741c1834101ca028c3c6849b0981002e254854d0a5e0b0400a40098952153429780030f6a1ef405b80048003000c00780090f72006406b836b0f661bec4f7868b0f62012415f80010f6a013c3dd400186d627bc166841f072a000400e8309073e006a004c00300121bec00587bf045a112c3cf878d146e07ac4ee80e90a961ed4254800d0f65002e00187bd06be002437d800f073a1e7c065800b0f6a0aec236854d0a5e001405b80af0f65002e001800b05860b043d883e30f65002e00180090df61ef41af839d0f3e032c236854d0a5e004c3d9800b139609a400ac5490009004e20282c71265002e00187b10f7a0d7c37d800f0956002c1b780db0d16023402480888017003c3db8b07079224ba004c0030f7a0d7c003c041018e155426a854f10f6000c34583270e66011c04a878d03fe28cc3da80650095000e00383830006002407b823d05c5002611e800903fe00240638a3300ca001c001800b0fc60aec053800305b1002e0028007004e00240638a3300de019400a80130aaa147c0054013802613644d68179055e0aec3e787db002e1f0a005c3eb0fe6001c1f58009018e28cc0328027002a118c3f086990fae181c30182bb008a05e4206840f0a9e15542ad84d508fe11f40428267089a011c3e5803505d61fa2004c007000600140058799064a0b5c00f80090f25007e00580030f3a007c0f486f70d0e0b5c0ee8007138201cc3c784f90136068a00fc00b0f32000c3ce80070a821e6a005c0050006001c005801f03ce008411b805c804303440f3820d033e1fca00fc7f508421c2a005c0050006001c16b802700161fd434d80930f9a27043f18009857605e42aa851f0011002e0f3820d0a2a147429e883b154e14a2004c3eb041a1e6c0f387f6800f000c00387ef09821fb40078695035600140ec8984800f000c00c800701ae0082001c02500121fb40018023001200943f6869503561fbc00f80c70f52075400780130056002c3e38049017e1f9401687970156080c27c806b00de025c42b401b807600a2005c009004a1a543d487ed00260b4400d80e1044e046400b87971482002a00dc7ef03aa1fb400d87e48057002401286950fda06ac3f787a90912) (ReplayFast.packedGroup 2 0x3001e000400287b300321ee41b887bd000e032c3dd84c1064a05dc20e8a09095a12440fd854f0f1a07242ad80110a8605ca003c003000a1ecc00c87b90f7a0d7c00480070df50026001879f000a1ecc00c87b90f7a0d7c007839d0f7e1eec0bb84050a96)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15786 : (runProg 6 (evenMask 217) (s15786,get4 s15786 0) p15786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h88 h90 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u92 := (R (R (R (R (R Z1465 u76 76) u84 84) u90 90) u96 96) u124 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s15786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5711 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u87 Z1616 87),Z2752,(R (R (R Z4460 u26 26) u90 90) u124 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z6883 u64 64),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,Z1955,(R Z3078 u64 64),(R (R Z4960 u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7158,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2222 43),Z3519,(R (R Z5240 u26 26) u90 90)⟩,⟨⟨(R Z1302 u90 90),(R Z7737 u92 92),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 (R u107 Z2421 107) 109),Z3875,(R Z5463 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5806,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1754,(R u87 Z2828 87),(R Z4560 u96 96)⟩,⟨⟨(R u43 Z525 43),(R (R Z6929 u16 16) u70 70),(R u43 Z525 43),(R u43 Z525 43)⟩,Z2025,(R Z3181 u64 64),(R Z4995 u76 76)⟩,⟨⟨(R u87 Z980 87),(R Z7362 u16 16),(R u87 Z980 87),(R u87 Z980 87)⟩,(R u43 Z2246 43),Z3620,(R Z5289 u124 124)⟩,⟨⟨Z1421,(R Z7841 u64 64),Z1421,Z1421⟩,(R u49 Z2495 49),(R (R (R Z4071 u26 26) u76 76) u90 90),(R (R Z5599 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6758,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u107 Z1815 107),(R u113 Z2921 113),Z4648⟩,⟨⟨(R u45 Z631 45),(R (R Z6993 u70 70) u92 92),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u8 Z2064 8),(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z5021 u76 76)⟩,⟨⟨(R Z1068 u23 23),(R Z7413 u92 92),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u45 Z2310 45),Z3719,(R (R Z5373 u84 84) u96 96)⟩,⟨Z1501,(R u49 Z2529 49),Z4232,(R (R Z5617 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z6812,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1885,(R u43 Z3002 43),(R Z4931 u76 76)⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z7063 u16 16),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,(R u109 (R u107 Z2141 107) 109),Z3439,(R (R Z5056 u76 76) u126 126)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z7479,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u45 Z2334 45),Z3800,(R (R (R Z5432 u26 26) u86 86) u90 90)⟩,⟨Z1575,Z2626,(R (R Z4422 u26 26) u90 90),(R (R (R Z5636 u26 26) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5736 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1648 u16 16) u64 64),(R (R Z2785 u86 86) u126 126),(R (R (R Z4464 u26 26) u90 90) u126 126)⟩,⟨⟨(R u1 Z414 1),(R Z6888 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1970,(R u45 Z3115 45),(R (R (R Z4980 u26 26) u76 76) u90 90)⟩,⟨⟨Z883,(R Z7162 u64 64),Z883,Z883⟩,(R u107 Z2228 107),Z3557,(R (R (R Z5245 u26 26) u90 90) u126 126)⟩,⟨⟨Z1365,(R Z7754 u92 92),Z1365,Z1365⟩,(R (R Z2458 u16 16) u64 64),Z3879,(R (R Z5507 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5850 u124 124) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1769,(R u120 (R u88 Z2870 88) 120),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u107 Z556 107),(R Z6937 u70 70),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2046,(R Z3232 u64 64),(R Z5003 u76 76)⟩,⟨⟨Z992,(R Z7374 u16 16),Z992,Z992⟩,(R u43 Z2250 43),Z3639,Z5302⟩,⟨Z1431,(R u113 Z2508 113),(R (R Z4084 u76 76) u96 96),(R (R Z5603 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z6775 u16 16),(R u8 Z159 8),(R u8 Z159 8)⟩,(R u107 Z1828 107),(R u113 Z2937 113),(R Z4700 u124 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z7005 u70 70),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z2080,Z3339,(R (R Z5027 u76 76) u126 126)⟩,⟨⟨Z1101,Z7419,Z1101,Z1101⟩,(R u109 Z2316 109),Z3756,(R (R (R Z5380 u84 84) u96 96) u126 126)⟩,⟨Z1515,(R u113 Z2552 113),(R Z4248 u126 126),(R (R (R Z5622 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z6843 u92 92),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1890,(R u43 Z3018 43),(R (R (R (R Z4939 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R Z748 u16 16),Z7069,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2178,Z3464,(R (R Z5205 u84 84) u124 124)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z7552,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u109 Z2357 109),Z3830,(R (R (R Z5437 u26 26) u86 86) u90 90)⟩,⟨Z1582,(R u120 Z2660 120),(R (R (R Z4430 u26 26) u90 90) u96 96),(R (R (R Z5641 u26 26) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5759 u96 96) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2809 u23 23) u56 56),Z4480⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z6898 u70 70),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R Z1993 u70 70),(R u109 Z3147 109),(R (R (R Z4984 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z908 u26 26),(R Z7294 u16 16),(R Z908 u26 26),(R Z908 u26 26)⟩,(R u107 Z2234 107),Z3589,Z5262⟩,⟨⟨(R Z1407 u92 92),Z7782,(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2480,Z3883,(R (R Z5590 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6537 u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1774,(R u120 Z2877 120),(R Z4612 u124 124)⟩,⟨⟨Z573,(R Z6942 u70 70),Z573,Z573⟩,Z2050,Z3238,(R Z5011 u76 76)⟩,⟨⟨Z999,(R Z7386 u16 16),Z999,Z999⟩,(R u107 Z2270 107),Z3677,(R (R (R Z5317 u84 84) u86 86) u96 96)⟩,⟨Z1467,(R u113 Z2516 113),(R (R Z4112 u76 76) u124 124),(R (R (R Z5608 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6784,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1856,Z2949,(R (R Z4921 u76 76) u84 84)⟩,⟨⟨(R u78 Z700 78),(R Z7024 u70 70),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u120 Z2087 120),Z3395,(R Z5035 u76 76)⟩,⟨⟨Z1105,(R Z7449 u92 92),Z1105,Z1105⟩,(R u109 Z2325 109),Z3762,(R Z5389 u84 84)⟩,⟨Z1519,(R u113 Z2556 113),(R Z4280 u84 84),(R (R Z5626 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z6855 u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,(R u109 Z1918 109),(R u107 Z3044 107),(R (R Z4946 u76 76) u84 84)⟩,⟨⟨Z774,Z7078,Z774,Z774⟩,Z2205,Z3489,(R Z5211 u86 86)⟩,⟨⟨(R u87 Z1186 87),Z7599,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 (R u78 Z2364 78) 109),Z3860,(R (R (R Z5442 u26 26) u86 86) u90 90)⟩,⟨Z1591,(R u49 Z2688 49),(R (R Z4440 u26 26) u90 90),(R (R Z5646 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5773 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u113 (R u65 Z1723 65) 113),(R u120 (R u87 Z2820 87) 120),(R Z4508 u126 126)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z6919 u16 16) u70 70),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z2017,Z3163,(R (R (R (R Z4989 u26 26) u76 76) u90 90) u126 126)⟩,⟨⟨(R Z957 u23 23),(R (R Z7353 u16 16) u92 92),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u107 Z2241 107),Z3616,(R (R Z5275 u96 96) u126 126)⟩,⟨⟨Z1412,(R Z7807 u64 64),Z1412,Z1412⟩,Z2484,(R (R Z4060 u76 76) u84 84),(R (R (R Z5595 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6722 u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1784,(R u120 (R u88 Z2882 88) 120),Z4628⟩,⟨⟨(R Z588 u16 16),(R Z6963 u70 70),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u8 Z2056 8),Z3261,(R (R Z5015 u76 76) u96 96)⟩,⟨⟨Z1009,(R Z7401 u92 92),Z1009,Z1009⟩,(R u45 Z2301 45),Z3684,(R (R (R (R Z5350 u26 26) u84 84) u90 90) u126 126)⟩,⟨Z1477,Z2522,(R (R Z4202 u26 26) u90 90),(R (R (R Z5612 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6801,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1863,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z4927 u76 76) u96 96)⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z7037 u16 16),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,(R u45 (R u43 Z2103 43) 45),Z3432,(R Z5041 u76 76)⟩,⟨⟨Z1115,(R Z7460 u64 64),Z1115,Z1115⟩,Z2329,Z3767,(R (R (R Z5415 u84 84) u124 124) u126 126)⟩,⟨Z1534,(R u49 Z2579 49),(R Z4348 u86 86),(R (R Z5631 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z6870,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u109 Z1931 109),(R Z3073 u64 64),(R (R Z4951 u76 76) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7132 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2214 43),Z3500,(R (R Z5236 u26 26) u90 90)⟩,⟨⟨(R Z1278 u26 26),(R Z7689 u92 92),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u45 (R u43 Z2395 43) 45),Z3866,(R Z5453 u86 86)⟩,⟨(R u87 Z1612 87),(R u113 Z2719 113),(R (R Z4449 u26 26) u90 90),(R Z5671 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5714 u96 96) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1617,Z2754,(R (R (R Z4461 u26 26) u90 90) u126 126)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z6885 u16 16) u70 70),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,Z1962,Z3105,(R (R (R Z4963 u76 76) u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7159,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2223 43),Z3521,(R (R Z5241 u26 26) u90 90)⟩,⟨⟨(R Z1304 u90 90),(R Z7738 u92 92),(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2435,Z3876,(R Z5480 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5815 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1755,(R u87 Z2831 87),(R Z4568 u96 96)⟩,⟨⟨(R u43 Z531 43),(R (R Z6930 u16 16) u70 70),(R u43 Z531 43),(R u43 Z531 43)⟩,Z2038,(R Z3182 u64 64),(R Z4997 u76 76)⟩,⟨⟨Z982,(R Z7370 u16 16),Z982,Z982⟩,(R u43 Z2247 43),Z3632,Z5291⟩,⟨⟨Z1422,(R Z7842 u64 64),Z1422,Z1422⟩,(R u49 Z2505 49),(R (R (R Z4072 u26 26) u76 76) u90 90),(R (R Z5600 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6766 u16 16),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u107 Z1818 107),(R u113 Z2924 113),(R Z4684 u124 124)⟩,⟨⟨(R u45 Z633 45),(R (R Z6997 u70 70) u92 92),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u8 Z2067 8),Z3317,(R Z5022 u76 76)⟩,⟨⟨(R u87 Z1083 87),Z7414,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u45 Z2311 45),Z3722,(R (R Z5375 u84 84) u96 96)⟩,⟨Z1503,(R u49 Z2532 49),Z4236,(R (R Z5618 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z6833,(R Z272 u14 14),(R Z272 u14 14)⟩,Z1886,(R u43 Z3005 43),(R (R Z4934 u76 76) u124 124)⟩,⟨⟨Z724,(R Z7066 u16 16),Z724,Z724⟩,Z2155,Z3460,(R (R (R Z5195 u26 26) u84 84) u90 90)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z7522 u92 92),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u45 Z2335 45),Z3818,(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96)⟩,⟨Z1576,Z2628,(R (R Z4424 u26 26) u90 90),(R (R Z5637 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5750 u124 124) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),Z2787,(R (R Z4465 u26 26) u90 90)⟩,⟨⟨(R u65 Z440 65),(R Z6895 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1990,(R u45 Z3121 45),(R (R (R (R Z4981 u26 26) u76 76) u90 90) u96 96)⟩,⟨⟨(R Z904 u26 26),Z7163,(R Z904 u26 26),(R Z904 u26 26)⟩,(R u107 Z2229 107),Z3572,(R (R Z5246 u26 26) u90 90)⟩,⟨⟨Z1371,(R (R Z7768 u64 64) u92 92),Z1371,Z1371⟩,(R (R Z2459 u16 16) u64 64),Z3880,(R (R Z5587 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5851 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1770,(R u120 Z2871 120),(R Z4586 u96 96)⟩,⟨⟨(R u107 Z557 107),(R Z6938 u70 70),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2047,(R Z3234 u64 64),(R Z5005 u76 76)⟩,⟨⟨Z993,(R Z7375 u16 16),Z993,Z993⟩,(R u43 Z2251 43),Z3652,(R (R Z5310 u124 124) u126 126)⟩,⟨Z1432,(R u113 Z2509 113),(R Z4088 u76 76),(R (R (R Z5605 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z6778 u16 16) u64 64),(R u8 Z160 8),(R u8 Z160 8)⟩,Z1837,Z2942,(R Z4704 u126 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z7012 u70 70),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u120 Z2081 120),Z3375,(R Z5028 u76 76)⟩,⟨⟨Z1102,(R Z7444 u92 92),Z1102,Z1102⟩,(R u109 Z2317 109),Z3758,(R (R Z5381 u84 84) u96 96)⟩,⟨Z1516,(R u113 Z2553 113),Z4252,(R (R (R Z5623 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z6844 u92 92),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u45 Z1892 45),(R u107 Z3037 107),(R (R Z4940 u76 76) u84 84)⟩,⟨⟨(R Z749 u16 16),(R Z7072 u92 92),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2202,Z3465,(R (R Z5206 u84 84) u126 126)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z7556 u64 64),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u109 (R u78 Z2359 78) 109),Z3854,(R (R (R Z5438 u26 26) u86 86) u90 90)⟩,⟨Z1584,(R u120 Z2666 120),(R (R (R Z4432 u26 26) u90 90) u96 96),(R (R Z5642 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5760 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u120 Z2816 120),Z4484⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z6901 u16 16) u70 70),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R Z1994 u70 70),(R u109 Z3150 109),(R (R (R Z4985 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z7299 u16 16),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,(R u107 Z2238 107),Z3613,(R Z5265 u124 124)⟩,⟨⟨(R Z1408 u92 92),(R Z7786 u64 64),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2481,Z3884,(R (R Z5591 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6600 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1779,(R u120 (R u88 Z2879 88) 120),(R Z4616 u126 126)⟩,⟨⟨Z579,(R Z6953 u70 70),Z579,Z579⟩,Z2051,Z3242,(R (R Z5012 u76 76) u96 96)⟩,⟨⟨Z1003,(R (R Z7387 u16 16) u64 64),Z1003,Z1003⟩,(R u107 Z2273 107),Z3680,(R (R (R (R Z5342 u26 26) u84 84) u90 90) u96 96)⟩,⟨Z1468,(R u113 Z2518 113),(R (R Z4116 u76 76) u126 126),(R (R (R Z5609 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6787,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1858,Z2958,(R (R Z4922 u76 76) u86 86)⟩,⟨⟨(R u78 Z709 78),(R (R Z7026 u64 64) u70 70),(R u78 Z709 78),(R u78 Z709 78)⟩,(R u120 Z2089 120),Z3397,(R Z5036 u76 76)⟩,⟨⟨Z1112,Z7455,Z1112,Z1112⟩,(R u109 Z2326 109),Z3763,(R (R Z5400 u84 84) u124 124)⟩,⟨Z1521,(R u113 Z2557 113),(R (R Z4304 u84 84) u124 124),(R (R Z5627 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z346 87),Z6857,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u109 Z1924 109),(R u107 Z3045 107),(R (R Z4947 u76 76) u84 84)⟩,⟨⟨Z776,Z7101,Z776,Z776⟩,Z2206,Z3491,(R (R Z5219 u86 86) u124 124)⟩,⟨⟨(R u87 Z1190 87),Z7601,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3861,(R Z5443 u86 86)⟩,⟨(R u87 Z1609 87),(R u49 Z2694 49),(R (R Z4444 u26 26) u90 90),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5786 u96 96) u124 124) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1731,(R u120 Z2821 120),Z4520⟩,⟨⟨Z512,(R (R Z6924 u16 16) u70 70),Z512,Z512⟩,Z2018,Z3176,(R (R (R Z4990 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z958 u23 23),(R (R Z7354 u16 16) u92 92),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u43 Z2243 43),Z3617,(R Z5276 u96 96)⟩,⟨⟨Z1418,Z7821,Z1418,Z1418⟩,Z2485,(R (R Z4064 u76 76) u86 86),(R (R (R Z5596 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6725 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u43 Z1789 43),(R u120 (R u88 Z2884 88) 120),Z4632⟩,⟨⟨(R Z590 u16 16),(R Z6965 u70 70),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u8 Z2058 8),Z3262,(R (R (R Z5018 u76 76) u96 96) u124 124)⟩,⟨⟨Z1042,Z7402,Z1042,Z1042⟩,(R u45 Z2306 45),Z3708,(R Z5354 u84 84)⟩,⟨Z1489,(R u49 Z2525 49),(R (R Z4204 u26 26) u90 90),(R (R (R (R Z5614 u26 26) u90 90) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6802,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1864,(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4928 u76 76)⟩,⟨⟨(R u78 Z720 78),Z7047,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u109 (R u107 Z2129 107) 109),Z3433,(R Z5046 u76 76)⟩,⟨⟨(R Z1119 u24 24),Z7464,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2330 45),Z3773,(R (R Z5416 u84 84) u124 124)⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R u49 Z2588 49),(R (R Z4360 u86 86) u124 124),(R (R Z5632 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z360 8),Z6871,(R u8 Z360 8),(R u8 Z360 8)⟩,Z1939,(R Z3074 u64 64),(R (R (R (R Z4953 u26 26) u76 76) u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7133 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2216 43),Z3501,(R (R (R Z5237 u26 26) u90 90) u96 96)⟩,⟨⟨(R Z1279 u26 26),(R Z7733 u92 92),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 (R u107 Z2409 107) 109),Z3868,(R (R Z5454 u86 86) u96 96)⟩,⟨(R u87 Z1613 87),(R u113 Z2726 113),(R (R Z4450 u26 26) u90 90),(R Z5708 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5716 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u87 Z1618 87),(R u120 Z2763 120),(R (R (R Z4462 u26 26) u90 90) u126 126)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z6886 u70 70),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,Z1964,(R u45 Z3108 45),(R (R Z4965 u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7160,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2224 43),Z3531,(R (R Z5242 u26 26) u90 90)⟩,⟨⟨(R Z1305 u90 90),(R (R Z7740 u64 64) u92 92),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R Z2456 u64 64),Z3877,(R Z5493 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5816 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1756,(R u87 Z2833 87),(R Z4572 u96 96)⟩,⟨⟨(R u107 Z551 107),(R Z6933 u70 70),(R u107 Z551 107),(R u107 Z551 107)⟩,Z2043,(R Z3184 u64 64),(R (R Z5000 u76 76) u126 126)⟩,⟨⟨(R Z986 u84 84),(R Z7372 u16 16),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u43 Z2248 43),Z3633,Z5292⟩,⟨Z1423,(R u113 Z2506 113),(R Z4076 u76 76),(R (R Z5601 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z6769 u16 16) u92 92),Z141,Z141⟩,(R u107 Z1819 107),(R u113 Z2928 113),(R Z4688 u126 126)⟩,⟨⟨(R u45 Z634 45),(R Z7003 u70 70),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2077,Z3318,(R Z5023 u76 76)⟩,⟨⟨(R Z1093 u86 86),Z7415,(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u45 Z2312 45),Z3733,(R (R Z5376 u84 84) u96 96)⟩,⟨Z1513,(R u113 Z2550 113),(R Z4244 u124 124),(R (R Z5619 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,(R Z6839 u92 92),Z300,Z300⟩,Z1888,(R u43 Z3007 43),(R (R Z4935 u76 76) u126 126)⟩,⟨⟨(R Z746 u16 16),(R (R Z7067 u16 16) u64 64),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2175,Z3462,(R (R Z5198 u84 84) u96 96)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R Z7526 u92 92),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u45 Z2337 45),Z3820,(R (R (R Z5434 u26 26) u86 86) u90 90)⟩,⟨Z1578,Z2648,(R (R Z4426 u26 26) u90 90),(R (R Z5638 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5755 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2801,(R (R Z4466 u26 26) u90 90)⟩,⟨⟨Z459,(R Z6896 u70 70),Z459,Z459⟩,(R Z1991 u70 70),(R u109 Z3143 109),(R (R (R Z4982 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z905 u26 26),(R Z7172 u64 64),(R Z905 u26 26),(R Z905 u26 26)⟩,(R u107 Z2230 107),Z3575,(R Z5256 u126 126)⟩,⟨⟨Z1383,Z7770,Z1383,Z1383⟩,(R (R Z2460 u16 16) u64 64),Z3881,(R (R (R Z5588 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5852 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1771,(R u120 Z2874 120),(R Z4588 u96 96)⟩,⟨⟨(R u107 Z558 107),(R Z6940 u70 70),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2048,(R Z3235 u64 64),(R Z5006 u76 76)⟩,⟨⟨Z997,(R (R Z7376 u16 16) u64 64),Z997,Z997⟩,(R u43 Z2252 43),Z3654,(R Z5312 u126 126)⟩,⟨Z1433,(R u113 Z2513 113),(R Z4092 u76 76),(R (R (R Z5606 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨Z161,Z6779,Z161,Z161⟩,Z1850,Z2946,(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u109 Z660 109),(R Z7022 u70 70),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u120 Z2083 120),Z3392,(R (R Z5033 u76 76) u124 124)⟩,⟨⟨Z1103,(R Z7447 u92 92),Z1103,Z1103⟩,(R u109 Z2319 109),Z3759,(R (R Z5387 u84 84) u124 124)⟩,⟨Z1517,(R u113 Z2554 113),(R Z4268 u84 84),(R (R Z5624 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z342 87),(R Z6846 u92 92),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u45 Z1898 45),(R u107 Z3041 107),(R (R (R Z4942 u76 76) u84 84) u96 96)⟩,⟨⟨Z772,Z7076,Z772,Z772⟩,Z2203,Z3467,(R Z5207 u84 84)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z7562,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u109 Z2360 109),Z3858,(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124)⟩,⟨Z1585,(R (R Z2678 u84 84) u124 124),(R (R Z4436 u26 26) u90 90),(R (R (R Z5644 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5767 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u120 (R u87 Z2817 87) 120),Z4492⟩,⟨⟨(R u78 Z492 78),(R (R Z6917 u16 16) u70 70),(R u78 Z492 78),(R u78 Z492 78)⟩,(R Z1995 u70 70),(R u109 Z3151 109),(R (R (R Z4986 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R Z7322 u16 16) u92 92),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,(R u107 Z2239 107),Z3614,(R Z5266 u126 126)⟩,⟨⟨(R Z1409 u92 92),Z7787,(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2482,Z3885,(R (R Z5592 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6715 u16 16) u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1780,(R u120 Z2880 120),Z4617⟩,⟨⟨(R Z586 u16 16),(R (R Z6961 u70 70) u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u8 Z2053 8),Z3258,(R (R Z5013 u76 76) u96 96)⟩,⟨⟨Z1004,(R Z7393 u16 16),Z1004,Z1004⟩,(R u45 Z2299 45),Z3682,(R (R (R Z5344 u26 26) u84 84) u90 90)⟩,⟨Z1472,(R u113 Z2520 113),(R Z4120 u76 76),(R (R (R Z5610 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6788,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,Z1859,Z2960,(R (R (R Z4924 u26 26) u76 76) u90 90)⟩,⟨⟨(R u78 Z713 78),(R Z7027 u70 70),(R u78 Z713 78),(R u78 Z713 78)⟩,(R u120 Z2092 120),Z3399,(R (R Z5039 u76 76) u124 124)⟩,⟨⟨Z1113,Z7456,Z1113,Z1113⟩,(R u109 Z2327 109),Z3764,(R (R Z5401 u84 84) u126 126)⟩,⟨Z1523,(R u113 Z2558 113),(R (R (R Z4318 u26 26) u86 86) u90 90),(R (R (R Z5629 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z348 u72 72),Z6863,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u109 Z1925 109),Z3061,(R (R (R Z4949 u76 76) u84 84) u124 124)⟩,⟨⟨(R u78 Z807 78),(R Z7128 u92 92),(R u78 Z807 78),(R u78 Z807 78)⟩,(R u43 Z2212 43),Z3496,(R Z5221 u86 86)⟩,⟨⟨Z1254,Z7608,Z1254,Z1254⟩,(R u45 (R u43 Z2393 43) 45),Z3863,(R Z5447 u86 86)⟩,⟨Z1610,(R u113 Z2714 113),(R (R Z4445 u26 26) u90 90),(R (R (R Z5651 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5787 u96 96) u124 124),Z35,Z35⟩,Z1742,(R u120 (R u87 Z2822 87) 120),Z4532⟩,⟨⟨(R u43 Z519 43),(R (R Z6925 u16 16) u70 70),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2020,(R Z3179 u64 64),(R (R Z4992 u76 76) u96 96)⟩,⟨⟨(R Z959 u23 23),(R (R Z7360 u16 16) u92 92),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u43 Z2244 43),Z3618,Z5279⟩,⟨⟨Z1419,(R Z7832 u64 64),Z1419,Z1419⟩,(R u49 Z2490 49),(R (R (R Z4069 u26 26) u76 76) u90 90),(R (R Z5597 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6738 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u43 Z1801 43),(R u120 (R u88 Z2886 88) 120),(R Z4640 u124 124)⟩,⟨⟨(R Z591 u16 16),(R Z6967 u70 70),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2060,Z3263,(R (R (R Z5019 u76 76) u96 96) u126 126)⟩,⟨⟨(R Z1064 u23 23),Z7405,(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u45 Z2308 45),Z3710,(R Z5358 u84 84)⟩,⟨Z1490,(R u49 Z2526 49),Z4220,(R (R (R (R Z5615 u26 26) u90 90) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6808 u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1867,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4929 u76 76)⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z7061 u16 16),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,(R u109 (R u107 Z2139 107) 109),Z3434,(R (R (R Z5054 u76 76) u124 124) u126 126)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z7474,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u45 Z2331 45),Z3793,(R (R Z5417 u84 84) u126 126)⟩,⟨Z1572,(R u113 Z2616 113),(R Z4366 u86 86),(R (R Z5633 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z366 8),Z6872,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1943,(R Z3075 u64 64),(R (R Z4954 u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7135 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2218 43),Z3506,(R (R Z5238 u26 26) u90 90)⟩,⟨⟨Z1292,(R Z7734 u92 92),Z1292,Z1292⟩,(R u109 (R u107 Z2419 107) 109),Z3873,(R Z5456 u86 86)⟩,⟨Z1614,Z2731,(R (R Z4452 u26 26) u90 90),(R Z5709 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5723 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1626,(R u120 Z2772 120),(R (R (R Z4463 u26 26) u90 90) u126 126)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z6887 u70 70),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,Z1967,(R u45 Z3113 45),(R (R (R Z4979 u26 26) u76 76) u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7161,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2225 43),Z3555,(R (R (R Z5244 u26 26) u90 90) u124 124)⟩,⟨⟨Z1360,(R Z7742 u92 92),Z1360,Z1360⟩,(R Z2457 u16 16),Z3878,(R Z5498 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5836 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1768,(R u120 Z2868 120),(R (R Z4580 u96 96) u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z6936 u70 70) u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,Z2044,Z3211,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z991,(R Z7373 u16 16),Z991,Z991⟩,(R u43 Z2249 43),Z3635,(R Z5295 u124 124)⟩,⟨Z1430,(R u113 Z2507 113),(R (R Z4082 u76 76) u96 96),(R (R Z5602 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z6772 u16 16),(R u8 Z158 8),(R u8 Z158 8)⟩,(R u107 Z1827 107),(R u113 Z2934 113),Z4692⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z7004 u70 70),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R u120 Z2078 120),Z3322,(R (R Z5026 u76 76) u124 124)⟩,⟨⟨Z1100,Z7417,Z1100,Z1100⟩,(R u109 Z2315 109),Z3735,(R (R (R Z5379 u84 84) u96 96) u124 124)⟩,⟨Z1514,(R u113 Z2551 113),(R Z4246 u126 126),(R (R Z5620 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z6842 u92 92),(R u8 Z305 8),(R u8 Z305 8)⟩,Z1889,(R u43 Z3009 43),(R Z4936 u76 76)⟩,⟨⟨(R Z747 u16 16),Z7068,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2176,Z3463,(R Z5199 u84 84)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z7527 u92 92),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u109 Z2356 109),Z3825,(R (R (R Z5436 u26 26) u86 86) u90 90)⟩,⟨Z1579,(R Z2651 u56 56),(R (R Z4428 u26 26) u90 90),(R (R (R Z5640 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5758 u96 96) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1651 u16 16) u24 24) u64 64),Z2804,(R (R Z4468 u26 26) u90 90)⟩,⟨⟨Z474,(R Z6897 u70 70),Z474,Z474⟩,(R Z1992 u70 70),(R u109 Z3145 109),(R (R (R Z4983 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z907 u26 26),(R Z7175 u16 16),(R Z907 u26 26),(R Z907 u26 26)⟩,(R u107 Z2232 107),Z3578,(R Z5258 u96 96)⟩,⟨⟨Z1385,Z7772,Z1385,Z1385⟩,Z2479,Z3882,(R (R Z5589 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5861 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1772,(R u120 (R u88 Z2875 88) 120),Z4600⟩,⟨⟨(R Z559 u76 76),(R Z6941 u70 70),(R Z559 u76 76),(R Z559 u76 76)⟩,Z2049,(R Z3236 u64 64),(R (R Z5010 u76 76) u126 126)⟩,⟨⟨Z998,(R (R Z7382 u16 16) u64 64),Z998,Z998⟩,(R u107 Z2269 107),Z3672,(R (R (R (R Z5314 u26 26) u84 84) u86 86) u90 90)⟩,⟨Z1466,(R u113 Z2515 113),(R Z4100 u76 76),(R (R Z5607 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z6783 u92 92),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1853,Z2947,(R Z4732 u126 126)⟩,⟨⟨(R u78 Z698 78),(R Z7023 u70 70),(R u78 Z698 78),(R u78 Z698 78)⟩,Z2086,Z3394,(R (R Z5034 u76 76) u126 126)⟩,⟨⟨Z1104,(R Z7448 u92 92),Z1104,Z1104⟩,(R u109 Z2322 109),Z3760,(R (R Z5388 u84 84) u126 126)⟩,⟨Z1518,(R u113 Z2555 113),(R (R Z4276 u84 84) u96 96),(R (R Z5625 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z343 87),Z6850,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u45 Z1899 45),(R u107 Z3042 107),(R (R Z4943 u76 76) u84 84)⟩,⟨⟨Z773,Z7077,Z773,Z773⟩,Z2204,Z3488,(R (R (R Z5209 u26 26) u86 86) u90 90)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R Z7593 u92 92),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u109 (R u78 Z2362 78) 109),Z3859,(R (R (R (R Z5441 u26 26) u86 86) u90 90) u126 126)⟩,⟨Z1588,(R u49 Z2682 49),(R (R Z4437 u26 26) u90 90),(R (R (R Z5645 u26 26) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5772 u96 96) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u120 Z2819 120),(R Z4504 u124 124)⟩,⟨⟨(R u78 Z503 78),(R (R Z6918 u16 16) u70 70),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1996,(R Z3153 u126 126),(R (R (R (R Z4988 u26 26) u76 76) u90 90) u124 124)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z7327 u16 16),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R u107 Z2240 107),Z3615,(R Z5271 u96 96)⟩,⟨⟨(R Z1411 u92 92),(R Z7790 u64 64),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2483,(R Z4056 u76 76),(R (R Z5593 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6721 u70 70) u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1781,(R u120 (R u88 Z2881 88) 120),Z4620⟩,⟨⟨(R Z587 u16 16),(R Z6962 u70 70),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2054,Z3260,(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z1005,(R (R Z7397 u16 16) u64 64),Z1005,Z1005⟩,(R u45 Z2300 45),Z3683,(R (R (R (R Z5349 u26 26) u84 84) u90 90) u124 124)⟩,⟨Z1473,(R u113 Z2521 113),(R Z4196 u86 86),(R (R (R Z5611 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z6800,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,Z1862,(R (R Z2993 u124 124) u126 126),(R Z4926 u76 76)⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z7036 u64 64) u70 70),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,(R Z2097 u72 72),Z3412,(R (R Z5040 u76 76) u126 126)⟩,⟨⟨Z1114,Z7457,Z1114,Z1114⟩,(R u109 Z2328 109),Z3765,(R Z5402 u84 84)⟩,⟨Z1528,(R u49 Z2576 49),(R (R (R Z4320 u26 26) u86 86) u90 90),(R (R (R Z5630 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u8 Z354 8),Z6869,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u109 Z1930 109),Z3067,(R (R (R Z4950 u76 76) u84 84) u126 126)⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),(R Z7129 u92 92),(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,(R u43 Z2213 43),Z3498,(R (R Z5235 u26 26) u90 90)⟩,⟨⟨(R Z1275 u26 26),(R Z7622 u64 64),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u45 (R u43 Z2394 43) 45),Z3864,(R (R Z5451 u86 86) u124 124)⟩,⟨Z1611,(R u113 Z2718 113),(R (R Z4448 u26 26) u90 90),(R (R (R Z5652 u26 26) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5788 u96 96) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1748,(R u120 (R u87 Z2823 87) 120),(R Z4556 u96 96)⟩,⟨⟨(R u43 Z522 43),(R (R Z6927 u16 16) u70 70),(R u43 Z522 43),(R u43 Z522 43)⟩,Z2021,(R Z3180 u64 64),(R Z4993 u76 76)⟩,⟨⟨(R Z962 u23 23),(R (R (R Z7361 u16 16) u64 64) u92 92),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u43 Z2245 43),Z3619,Z5284⟩,⟨⟨Z1420,Z7833,Z1420,Z1420⟩,(R u49 Z2491 49),(R (R (R Z4070 u26 26) u76 76) u90 90),(R (R (R Z5598 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6742,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u43 Z1802 43),(R u49 Z2902 49),(R Z4644 u126 126)⟩,⟨⟨Z618,(R (R Z6992 u70 70) u92 92),Z618,Z618⟩,(R u8 Z2062 8),(R u120 Z3298 120),(R (R Z5020 u76 76) u96 96)⟩,⟨⟨(R Z1065 u23 23),Z7406,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u45 Z2309 45),Z3712,(R Z5364 u84 84)⟩,⟨Z1497,(R u49 Z2528 49),Z4224,(R (R (R Z5616 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6809,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1884,Z2999,(R Z4930 u76 76)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z7062 u16 16),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,(R u109 (R u107 Z2140 107) 109),Z3437,(R (R Z5055 u76 76) u124 124)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z7475,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u45 Z2332 45),Z3794,(R (R (R Z5431 u26 26) u86 86) u90 90)⟩,⟨Z1573,(R u113 Z2617 113),(R Z4368 u86 86),(R (R (R Z5635 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z6873 u64 64),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,Z1949,(R Z3077 u64 64),(R (R Z4958 u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7152,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z2221 43),Z3517,(R (R Z5239 u26 26) u90 90)⟩,⟨⟨Z1293,(R Z7735 u92 92),Z1293,Z1293⟩,(R u109 (R u107 Z2420 107) 109),Z3874,(R (R Z5461 u86 86) u124 124)⟩,⟨(R u87 Z1615 87),Z2734,(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z5710 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15786 ok15786)
