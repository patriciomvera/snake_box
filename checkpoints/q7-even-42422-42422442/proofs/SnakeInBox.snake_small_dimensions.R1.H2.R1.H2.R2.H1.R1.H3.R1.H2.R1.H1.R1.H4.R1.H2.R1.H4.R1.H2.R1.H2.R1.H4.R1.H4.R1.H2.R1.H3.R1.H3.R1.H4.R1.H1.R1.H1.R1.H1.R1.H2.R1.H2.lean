import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 950362887279837232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 7231916391796985692180) (lf 15638257865) (lf 15638257865))) (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 16912449582) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071978770998051014) (lf 6936615357632695353352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419363505) (lf 9445588739837034741796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113809185431687) (lf 1597536) (lf 113809185431687) (lf 113809185431687)) (node (lf 131953275011216) (lf 1135039055815114848) (lf 131953275011216) (lf 131953275011216)) (node (lf 1826967) (lf 8781505937789120135176) (lf 1826967) (lf 1826967)) (node (lf 2072827) (lf 846770193803214890) (lf 2072827) (lf 2072827))) (node (node (lf 810731505810817156) (lf 10201333784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12215287960) (lf 950352989795991572) (lf 12215287960) (lf 12215287960)) (node (lf 843877) (lf 846753701128798220) (lf 843877) (lf 843877)) (node (lf 3260685) (lf 1153049056546455632) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 9298086841542593069086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1153037515030003762) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389533803) (lf 1153002877057892372) (lf 8389533803) (lf 8389533803))) (node (node (lf 1138699) (lf 107212047613968) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 131953475846196) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 6567779555349635563528) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329415221) (lf 8560054953404329705510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898505) (lf 79167521783824) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834789) (lf 122604673957896) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777817) (lf 6124985642184786214924) (lf 1777817) (lf 1777817)) (node (lf 139104664395965) (lf 846773492338098224) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282224791) (lf 112155286634524) (lf 12282224791) (lf 12282224791)) (node (lf 1126004373065187498) (lf 950356289404665892) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990891) (lf 9445804899425009385484) (lf 1990891) (lf 1990891)) (lf 3473695))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 918844280247222312) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1044951125180874820) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567834670) (lf 6494019616045590200356) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 42334217707533) (lf 116561319460892) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 13422559304) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 8560036922513145774088) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 7010609516003201613862) (lf 16443547829) (lf 16443547829))) (node (node (lf 97316511015049) (lf 98965710602256) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573477) (lf 950362884863918092) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056403) (lf 9002749775282748817420) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 9445579740334361378866) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302683) (lf 138546786975772) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 1153011673150939172) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 8781496933888400261134) (lf 7852564517) (lf 7852564517)) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 11543511084) (lf 15771984011) (lf 15771984011)) (node (lf 120960038027460) (lf 1153055659186454644) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211049) (lf 9002803831672416895012) (lf 7584211049) (lf 7584211049))) (node (node (lf 918813498284261508) (lf 138546787147822) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189333009) (lf 131955623329876) (lf 26941189333009) (lf 26941189333009)) (node (lf 729111) (lf 8781442887394336833544) (lf 729111) (lf 729111)) (node (lf 2023657) (lf 8781695105466144456742) (lf 2023657) (lf 2023657))) (node (node (lf 46732801122323) (lf 918817891967795224) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 1004399483456716814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8389369885) (lf 7231889365801174908940) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 8781695117560772362300) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552427150) (lf 927851479636181020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 1071979318001647654) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 9002749779680795328532) (lf 16577847527) (lf 16577847527)) (lf 3227955)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 1144001175226794014) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302198343) (lf 1044957720908464176) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 9445525680646158417940) (lf 16175145161) (lf 16175145161))) (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094009381) (lf 1135020364117164078) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092016033906830) (lf 8559928836122088685576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124957360) (lf 1044925280483409956) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 711647915559436422) (lf 16912449603) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11289650596080848748562) (lf 950340894362599432) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9076798002143725928598) (lf 1071931485487497224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056435) (lf 9445588743135569625130) (lf 2056435) (lf 2056435))) (node (node (lf 954862087049461892) (lf 7822320290746845429784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16845889725) (lf 950367283447365652) (lf 16845889725) (lf 16845889725)) (node (lf 942187) (lf 9445579719443640451084) (lf 942187) (lf 942187)) (node (lf 3326223) (lf 9445831971600308535400) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 112155286683688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 110514274869385) (lf 116011093852220) (lf 110514274869385) (lf 110514274869385)) (node (lf 7583932461) (lf 9445831925420820168724) (lf 7583932461) (lf 7583932461))) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 846773498580123788) (lf 109963377180726) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62127843418129) (lf 738665111048454152) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798452) (lf 6936768496512700645414) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140957193) (lf 1080943082922541072) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412517) (lf 1098994316682887176) (lf 64324987412517) (lf 64324987412517)) (node (lf 614427) (lf 666609716033650700) (lf 614427) (lf 614427)) (node (lf 1153060609606779068) (lf 9445579739234849751088) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10330573011789929414664) (lf 131948911853596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372394033306) (lf 950362886474530852) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1990819) (lf 8560027918612425900046) (lf 1990819) (lf 1990819)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 954875276826345512) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 127557509644368) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735783) (lf 7231889378995314442276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000834017446539126980612) (lf 10940039198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770743823) (lf 113263388508236) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762974726246480931749908) (lf 6494019600652427411464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298262528114529304756) (lf 8781496947082539794470) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 792713258540826760) (lf 112159850332176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443220149) (lf 950367282910494732) (lf 16443220149) (lf 16443220149)) (node (lf 2056347) (lf 6567788564747913576460) (lf 2056347) (lf 2056347)) (node (lf 9445881518900173848766) (lf 1153019369732309042) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4093878293) (lf 927840484519739420) (lf 4093878293) (lf 4093878293)) (node (lf 34638307647519) (lf 950352991003951142) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241445) (lf 1044913185855504398) (lf 15638241445) (lf 15638241445)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350187) (lf 7527172396562072010796) (lf 33538393350187) (lf 33538393350187)) (node (lf 990904631520952460) (lf 6272523563778688778248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 8560090981101837107236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 16912449632) (lf 62125695672361) (lf 62125695672361)) (node (lf 974871) (lf 8560090965708674318344) (lf 974871) (lf 974871)) (node (lf 2007273) (lf 9445804913718660546598) (lf 2007273) (lf 2007273))) (node (node (lf 46732801187861) (lf 10200875032) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388647) (lf 950367283044712462) (lf 12282388647) (lf 12282388647)) (node (lf 138553297895628) (lf 9445498654650347634700) (lf 138553297895628) (lf 138553297895628)) (node (lf 3252619) (lf 9445831947411052724284) (lf 3252619) (lf 3252619))) (node (node (lf 6509813789) (lf 954876376337989660) (lf 6509813789) (lf 6509813789)) (node (lf 97926681079912863791333380) (lf 950356289807319082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 6936723450620822208532) (lf 15503777959) (lf 15503777959)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 109961766567966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1153044111965552688) (lf 15503843527) (lf 15503843527)) (node (lf 876587) (lf 9445534687845413175316) (lf 876587) (lf 876587))) (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915728511147) (lf 131948912312366) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523155985) (lf 6567707497755597504520) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 8781695104366632828964) (lf 1990771) (lf 1990771))) (node (node (lf 927828394321764486) (lf 954873085252239432) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617462112403) (lf 1004393985495842824) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288969) (lf 9445777875628221857800) (lf 6510288969) (lf 6510288969)) (node (lf 8658067573) (lf 1071950177185169450) (lf 8658067573) (lf 8658067573))) (node (node (lf 3691241495) (lf 8855355973274968883224) (lf 3691241495) (lf 3691241495)) (node (lf 12684976283) (lf 1071979316793688084) (lf 12684976283) (lf 12684976283)) (node (lf 1925349) (lf 8560172032700990390284) (lf 1925349) (lf 1925349)) (lf 3293461))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 100066766635142) (lf 13422362664) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595131529) (lf 1098994320172548156) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788190295175299116) (lf 6936723459416915230756) (lf 13429788190295175299116) (lf 13429788190295175299116))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994347) (lf 12214599734) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192721) (lf 9445471630853560107016) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549875) (lf 9002803832771928522790) (lf 16980549875) (lf 16980549875))) (node (node (lf 5435957261) (lf 9664004112) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299797) (lf 950340894631034892) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810635) (lf 6272631652368769122316) (lf 1810635) (lf 1810635)) (node (lf 70927023726655) (lf 9445615768031868780592) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10268876937) (lf 11543085084) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 950367284521107492) (lf 68723570810909) (lf 68723570810909)) (node (lf 860261) (lf 7231871352502177021966) (lf 860261) (lf 860261)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331929636) (lf 98967589650476) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 140752454680656) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 9002776810074652622884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95117487743115) (lf 10939531304) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123585063) (lf 138552156323916) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704470204565) (lf 765686708812726280) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023655) (lf 9445588740936546369574) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1071979316256817164) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 8560036924712169029644) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 8560145037491505184828) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1302559) (lf 13690830876) (lf 1302559) (lf 1302559)) (node (lf 1432213954964668462) (lf 950362886608748582) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455)) (lf 3522863))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 12214255662) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 630578719991365640) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584161841) (lf 7231970443788607258660) (lf 7584161841) (lf 7584161841))) (node (node (lf 43432789811215) (lf 13691805772) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124826914795126824) (lf 139654889193596) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1777863) (lf 846751502105542664) (lf 1777863) (lf 1777863)) (node (lf 2105561) (lf 7010555475006696325162) (lf 2105561) (lf 2105561))) (node (node (lf 83418980840616371656237060) (lf 1143997876691861528) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819292311) (lf 1071979316391034894) (lf 12819292311) (lf 12819292311)) (node (lf 778271) (lf 792710505600253964) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 1044939574134571070) (lf 3514795) (lf 3514795))) (node (node (lf 6509797401) (lf 116554675683356) (lf 6509797401) (lf 6509797401)) (node (lf 125907840344261) (lf 950363986388828202) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 8781397857995132813332) (lf 62129453998121) (lf 62129453998121)) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 10603986974) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 116010422763570) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 9445579723841686962196) (lf 16040943787) (lf 16040943787))) (node (node (lf 900799099506311300) (lf 3473791) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059277) (lf 112162266251316) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 9002677715489687502856) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 9445831934216913190948) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973581) (lf 83572547584016) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 950362884595482632) (lf 16308953267) (lf 16308953267)) (node (lf 1777877) (lf 6936615359831718608908) (lf 1777877) (lf 1777877)) (node (lf 141304224768189) (lf 8560090987698906873904) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12282175639) (lf 927828389891653660) (lf 12282175639) (lf 12282175639)) (node (lf 16845889707) (lf 950350791846445092) (lf 16845889707) (lf 16845889707)) (node (lf 1925351) (lf 1152998479011381260) (lf 1925351) (lf 1925351)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 786472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 122608297836606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574767) (lf 8560036937906308562980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7453250302387237781643) (lf 1335324) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 7600977392753112088630) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 6936723444023752441864) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 801731998506172454) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398537) (lf 1143993478645350416) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058227) (lf 950352989259120652) (lf 12685058227) (lf 12685058227)) (node (lf 1827019) (lf 7010501415318493364236) (lf 1827019) (lf 1827019)) (node (lf 115457138711701987074490430) (lf 8781695110963702595632) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972861642219094152) (lf 112155286683676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11658900734476825231388) (lf 1071972720797663268) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 958565) (lf 9445525677347623534606) (lf 958565) (lf 958565)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 109962706092076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167947789) (lf 1153049062921994344) (lf 5167947789) (lf 5167947789)) (node (lf 1144046262788374734) (lf 7010555471708161441828) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112709673787525) (lf 1335342) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943849737030778894) (lf 131955220676686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9002984002601856041108) (lf 7010555456314998652936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1044926379995037734) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 900799096754339856) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 950349690858405902) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 6494019602851450667020) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002353) (lf 9445615774628938547260) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 105014031999119) (lf 16107044892) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551833759) (lf 116009617457190) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040927463) (lf 7010501419716539875348) (lf 16040927463) (lf 16040927463)) (lf 3309873))) (node (node (node (lf 40134926016521) (lf 3228021) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020251149) (lf 13825065006) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644899552838074382) (lf 6051171642093026263048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 9002857874867945439268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723237347941498886) (lf 14228676692) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833297) (lf 8855392031758801862734) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023635) (lf 9445579717244617195528) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 9445525692740786323498) (lf 8523849851) (lf 8523849851))) (node (node (lf 99516071190661) (lf 109961363914776) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405017) (lf 950349691261059092) (lf 12282405017) (lf 12282405017)) (node (lf 6510288977) (lf 8560090967907697573900) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 1135039055815114780) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960348811304) (lf 6936741465019331723284) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3244349))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 810734797835321374) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1004406082808283184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145189) (lf 8560081965106489327636) (lf 16175145189) (lf 16175145189))) (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094042157) (lf 17046683694) (lf 4094042157) (lf 4094042157)) (node (lf 999912930287337614) (lf 7010402333927667777544) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419314353) (lf 882795692287361060) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (node (lf 16107577488) (lf 950336496316022792) (lf 16107577488) (lf 16107577488)) (node (lf 2023623) (lf 9445588724443871952904) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 8560136020396645777450) (lf 17114816755) (lf 17114816755))) (node (node (lf 954846693886673028) (lf 131951596797976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341491) (lf 950356288330924052) (lf 12819341491) (lf 12819341491)) (node (lf 876645) (lf 8560136003903971360780) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 1153052355081388112) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 11543085096) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 1153044112099770418) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389484621) (lf 8781695095570539806740) (lf 8389484621) (lf 8389484621))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388905489) (lf 6936714436824497684488) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329300565) (lf 9002776811174164250662) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3288473615) (lf 79167924437008) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 1044951121154342920) (lf 33538661834773) (lf 33538661834773)) (node (lf 761931) (lf 6272559594774731063308) (lf 761931) (lf 761931)) (node (lf 1153060609606975708) (lf 8560136023695180660784) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159239) (lf 113254932480028) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187482) (lf 1004399484933111844) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1925315) (lf 9445831921022773657612) (lf 1925315) (lf 1925315)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 927851479636181032) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 1071972722945146948) (lf 5302231115) (lf 5302231115)) (node (lf 110620845065368920025317422) (lf 6567806592340562624548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217805837) (lf 13087014940) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743847) (lf 131954818023496) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632900) (lf 8781397851398063046664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443416757) (lf 7231970444888118886438) (lf 16443416757) (lf 16443416757))) (node (node (lf 97316510998665) (lf 7600869285471334072336) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573461) (lf 1004406080392364044) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728667) (lf 9445471633052583362572) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 9445588747533616136242) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269907) (lf 139646432821276) (lf 1269907) (lf 1269907)) (node (lf 139100905971885) (lf 1153037514090479652) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778560549) (lf 9445579720543152078862) (lf 6778560549) (lf 6778560549)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 1053936882281627786) (lf 131952938975276) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990904631520952460) (lf 1153055659991761012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657969263) (lf 9445525689442251440164) (lf 8657969263) (lf 8657969263))) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 138552693194836) (lf 62125695688745) (lf 62125695688745)) (node (lf 679959) (lf 9445525674049088651272) (lf 679959) (lf 679959)) (node (lf 17248985321) (lf 9003056034351061729318) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004497941) (lf 83569326391320) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 950362884998135822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 765688907835981836) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 9003056046445689634876) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 927853678659469340) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 1098994318696153126) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 9445471637450629873684) (lf 16040911047) (lf 16040911047)) (lf 3309875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29139809902597) (lf 98966650126366) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893181639) (lf 1071979318672736304) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110461640) (lf 6936777493816350752788) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020201997) (lf 1144027563506122798) (lf 3020201997) (lf 3020201997)) (node (lf 44535523156041) (lf 8781289765007005958152) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753663541424) (lf 1071946878650286116) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7600770206283894702214) (lf 16913031292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920813158069854242) (lf 950349690455752712) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 6510288981) (lf 1098953083654373384) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 882798990822244394) (lf 2056427) (lf 2056427))) (node (node (lf 954862087250813060) (lf 900803494800850968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685041835) (lf 116008409497620) (lf 12685041835) (lf 12685041835)) (node (lf 942147) (lf 8560145011103226118156) (lf 942147) (lf 942147)) (node (lf 3178773) (lf 9445831974898843418734) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 6442827816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 1044951124644003900) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389238829) (lf 6272640672762163413028) (lf 8389238829) (lf 8389238829))) (node (node (lf 10403029131) (lf 107212584632344) (lf 10403029131) (lf 10403029131)) (node (lf 846771849111306380) (lf 112162400469046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 8560027915313891016712) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724904574675183108148) (lf 792724799251415078) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 26939175837705) (lf 1134986279256293392) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 1153037512211431432) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007643) (lf 8559955859918876213260) (lf 1007643) (lf 1007643)) (node (lf 1139548161054572732) (lf 9445588746434104508464) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 84122774184073) (lf 138546786926620) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 1004406082002976804) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 8781388847497343172622) (lf 1597603) (lf 1597603)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 112156629106728) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 130856044576848) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058063) (lf 765702101975515172) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017453136398098442) (lf 13087522846) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 61027123585067) (lf 116561923440716) (lf 61027123585067) (lf 61027123585067)) (node (lf 134704738771141) (lf 6936741458422261956616) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 9002857875967457067046) (lf 8523800631) (lf 8523800631))) (node (node (lf 96766755192972) (lf 113259361976336) (lf 96766755192972) (lf 96766755192972)) (node (lf 12148056213) (lf 116007872626700) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956932425629850) (lf 6936723446222775697420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 9445777898717966041138) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4093878285) (lf 12214255644) (lf 4093878285) (lf 4093878285)) (node (lf 69823216672815) (lf 950356289538883622) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443547845) (lf 1071934784022380558) (lf 16443547845) (lf 16443547845)) (lf 3440943))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960037978252) (lf 6567671468958578475016) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129856913457) (lf 9002812838871671652388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 17046683744) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038938879508502) (lf 9002812823478508863496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007257) (lf 9445831935316424818726) (lf 2007257) (lf 2007257))) (node (node (lf 83417800140907063963435012) (lf 918817891967893528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388631) (lf 122605076611086) (lf 12282388631) (lf 12282388631)) (node (lf 794719) (lf 6567833600744187363340) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 882809985938522174) (lf 3285391) (lf 3285391))) (node (node (lf 6509813785) (lf 113256140750876) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115941660810297348) (lf 1004399485335765034) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 7231871355800711905300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 112160789856286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 950362887414054962) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 7231970434992514236436) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 1135039055815114798) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 6936642379230459625480) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 9003056033251550101540) (lf 7852679219) (lf 7852679219))) (node (node (lf 927828394254614662) (lf 1135017070347386952) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12148170899) (lf 950352988990685192) (lf 12148170899) (lf 12148170899)) (node (lf 6510288921) (lf 9445804897225986129928) (lf 6510288921) (lf 6510288921)) (node (lf 8658067517) (lf 1153014971685797930) (lf 8658067517) (lf 8658067517))) (node (node (lf 10268893331) (lf 86864103194652) (lf 10268893331) (lf 10268893331)) (node (lf 12819259563) (lf 1098994317488193556) (lf 12819259563) (lf 12819259563)) (node (lf 1990885) (lf 9445615748240659480588) (lf 1990885) (lf 1990885)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 126456052375714) (lf 13690830888) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906121) (lf 1099000917242314812) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788193593710182444) (lf 7010510435711887654948) (lf 13429788193593710182444) (lf 13429788193593710182444))) (node (node (lf 13624270987) (lf 10939072540) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 131953610063926) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901283135817486237712) (lf 6272640657369000624136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662549) (lf 9445525690541763067942) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398541) (lf 927820693310341136) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 950349690724188172) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634747998) (lf 1044931877553176624) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119307280490633) (lf 918828887084204060) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723570745373) (lf 116009483239460) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 6936741461720796839950) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 1071984268823871592) (lf 5436448837) (lf 5436448837)) (node (lf 9372026984762366017742) (lf 9445498667844487168036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112709673787531) (lf 11544059948) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 139651667968076) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406084) (lf 8560054936911655288840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 882796791798988838) (lf 2023607) (lf 2023607))) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 1098994316951322636) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 8781397853597086302220) (lf 8389402717) (lf 8389402717)) (node (lf 70927023743073) (lf 9445588753031174275132) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 4228112399) (lf 13825064988) (lf 4228112399) (lf 4228112399)) (node (lf 12819292319) (lf 1004406082137194534) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 6493992585651732906004) (lf 7449944167) (lf 7449944167)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 1135007169977434158) (lf 3020251173) (lf 3020251173)) (node (lf 100948774286038799349235726) (lf 8559919828922833928200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657969233) (lf 846766895268331556) (lf 8657969233) (lf 8657969233))) (node (node (lf 43433863553039) (lf 13825761358) (lf 43433863553039) (lf 43433863553039)) (node (lf 91882494582086001678942224) (lf 927853679867445324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2023641) (lf 8560136001704948105224) (lf 2023641) (lf 2023641)) (node (lf 1908953) (lf 7231916403891613597738) (lf 1908953) (lf 1908953))) (node (node (lf 99516071190675) (lf 94568200896536) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282290327) (lf 1098994317085540366) (lf 12282290327) (lf 12282290327)) (node (lf 1827023) (lf 8560081960708442816524) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 9445777905315035807806) (lf 3211529) (lf 3211529))) (node (node (lf 6509797393) (lf 1135023662652096540) (lf 6509797393) (lf 6509797393)) (node (lf 112713432342661) (lf 1004407181917274154) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040712) (lf 9002758786880050085908) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049378) (lf 131951999451166) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 1044951123972915250) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 9445588731040941719572) (lf 16846250155) (lf 16846250155))) (node (node (lf 900803497552822404) (lf 3506559) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 113261777895476) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 6125057697579801018376) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 6494019617145101828134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 684626314640162832) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 1004406080123928584) (lf 16308920467) (lf 16308920467)) (node (lf 14564368537) (lf 639588118269378572) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 9002812845468741419056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10671546515) (lf 86867861291036) (lf 10671546515) (lf 10671546515)) (node (lf 12013887643) (lf 1004393987374891044) (lf 12013887643) (lf 12013887643)) (node (lf 1990887) (lf 8781695091172493295628) (lf 1990887) (lf 1990887)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 16107044904) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1071979319612260414) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 8781397866791225835556) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1155085) (lf 548892) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 112163608428616) (lf 61026184060967) (lf 61026184060967)) (node (lf 1990867) (lf 7010510420318724866056) (lf 1990867) (lf 1990867)) (node (lf 16980549845) (lf 8560090982201348735014) (lf 16980549845) (lf 16980549845))) (node (node (lf 5436219409) (lf 94567664025616) (lf 5436219409) (lf 5436219409)) (node (lf 12148170917) (lf 950356287794053132) (lf 12148170917) (lf 12148170917)) (node (lf 2056415) (lf 738667310071709708) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 9445777897618454413360) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080612379) (lf 113254932529180) (lf 2080612379) (lf 2080612379)) (node (lf 11658900734476825231388) (lf 1071979317867429924) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 827461) (lf 7010609502809062080526) (lf 827461) (lf 827461)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 112161729380396) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 1099009165123027054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788341966) (lf 7231916400593078714404) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112711552868493) (lf 1597486) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 138552290541646) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 7231916385199915925512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1071947978161913894) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 1134986279256850448) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 1004392886386851854) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820701) (lf 6567806579146423091212) (lf 6241820701) (lf 6241820701)) (node (lf 17249067249) (lf 1044938474622943292) (lf 17249067249) (lf 17249067249))) (node (node (lf 999886538786652302) (lf 16912449564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139650796011678) (lf 1044951123167608870) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577798375) (lf 7231862348601457147924) (lf 16577798375) (lf 16577798375)) (lf 3326257))) (node (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350181) (lf 14227767342) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 6124958618387998687240) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 9445579732637779984420) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87420906365067) (lf 786467) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879678096) (lf 9371900865823608832078) (lf 11879678096) (lf 11879678096)) (node (lf 1728663) (lf 7231979435594699227144) (lf 1728663) (lf 1728663)) (node (lf 17114833147) (lf 9445534699940041080874) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499317) (lf 1004392886789505044) (lf 1499317) (lf 1499317)) (node (lf 8657838169) (lf 9445534683447366664204) (lf 8657838169) (lf 8657838169)) (node (lf 3178765) (lf 9445777908613570691140) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 1144046255204073500) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 1071972721200316458) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960214593576) (lf 9445498659048394145812) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3277117))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 10603577374) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1004407182319927344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 8781442893991406600212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288702989) (lf 112156629106734) (lf 3288702989) (lf 3288702989)) (node (lf 1071978770998050958) (lf 7231763262812585050120) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 8560172045895129923620) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 113810124955787) (lf 16107724912) (lf 113810124955787) (lf 113810124955787)) (node (lf 131953275011216) (lf 1004379691844468744) (lf 131953275011216) (lf 131953275011216)) (node (lf 1630359) (lf 882780299124572168) (lf 1630359) (lf 1630359)) (node (lf 17114816747) (lf 8781496949281563050026) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087250813074) (lf 138548666662936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341483) (lf 950357387842568212) (lf 12819341483) (lf 12819341483)) (node (lf 942181) (lf 8781496932788888633356) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 1153055653616320592) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 918828887084204072) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 1004407183125233724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389533773) (lf 9003056024455457079316) (lf 8389533773) (lf 8389533773))) (node (node (lf 2885787659) (lf 89619861667856) (lf 2885787659) (lf 2885787659)) (node (lf 846773498580123812) (lf 139650057355316) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62128917192781) (lf 7010501413119470108680) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329300533) (lf 9445498668943998795814) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5435957263) (lf 9663905808) (lf 5435957263) (lf 5435957263)) (node (lf 64325524299827) (lf 1044957718224109576) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007699) (lf 6493920523659648335884) (lf 1007699) (lf 1007699)) (node (lf 1153060609606975676) (lf 8781496952580097933360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253401) (lf 116553870016540) (lf 1253401) (lf 1253401)) (node (lf 1126004373065121946) (lf 950357388916310052) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1925283) (lf 6272631653468280750094) (lf 1925283) (lf 1925283)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 109957605818408) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 1098994320709419076) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735787) (lf 6936741473815424745508) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 80999653353768227677749252) (lf 138546787147804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 138551887888456) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 9002758780282980319240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 846767994779959334) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 792713258540826760) (lf 100065222246416) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685058213) (lf 950363984375562252) (lf 12685058213) (lf 12685058213)) (node (lf 2056395) (lf 6272640659568023879692) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 9445615769131380408370) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269899) (lf 12080021532) (lf 1269899) (lf 1269899)) (node (lf 138551150149804) (lf 1153011673151037476) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443580645) (lf 882783597659455502) (lf 16443580645) (lf 16443580645)) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 6051162634893771505672) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211025) (lf 6936777502612443775012) (lf 7584211025) (lf 7584211025))) (node (node (lf 918828891648401546) (lf 918841538447507508) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695688721) (lf 139652204838996) (lf 62125695688721) (lf 62125695688721)) (node (lf 974919) (lf 6936777487219280986120) (lf 974919) (lf 974919)) (node (lf 2105589) (lf 9445777892120896274470) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 711652306692849688) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503480342) (lf 1004406080526581774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16980353237) (lf 8560054939110678544396) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 9445777904215524180028) (lf 3195139) (lf 3195139))) (node (node (lf 2080612377) (lf 954875276826345500) (lf 2080612377) (lf 2080612377)) (node (lf 1613893) (lf 1099000915765919782) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 6494001592850987663380) (lf 16040911015) (lf 16040911015)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 100066161770526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 1098994319367241776) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 801722102901522452) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009357) (lf 1080980466318344238) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412365) (lf 6051198663690790535176) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011731804336) (lf 1098968476817162276) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927820697673220230) (lf 17046986878) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11289920812058490978322) (lf 1004392885984198664) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973385289) (lf 1152996279988125704) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 8560172049193664806954) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 8855337958876459368472) (lf 1237015) (lf 1237015)) (node (lf 12685041819) (lf 1044951121959649300) (lf 12685041819) (lf 12685041819)) (node (lf 106994141370981130044981282) (lf 9445588726642895208460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 12080021544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906181) (lf 1071972722408276028) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594113032236) (lf 6494001601647080685604) (lf 13429788193594113032236) (lf 13429788193594113032236))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 11476770955) (lf 11476770955)) (node (lf 846773498580074636) (lf 113261912113206) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750363153) (lf 8781388844198808289288) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676543674628493180980) (lf 8560081975002093977638) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361882121) (lf 711647908646338576) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661720085) (lf 1153044109281198088) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827037) (lf 9445399575458545303564) (lf 1827037) (lf 1827037)) (node (lf 1153060609204125884) (lf 882802289357127728) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10268893333) (lf 139646432772124) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 950363985986175012) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 9445471634152094990350) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 810742494416715820) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 134154579509328) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735759) (lf 8560054952304818077732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017453136196747268) (lf 4496670760) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026049810447) (lf 13690994764) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311307415701) (lf 7010528434717234380808) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023667) (lf 9445579733737291612198) (lf 2023667) (lf 2023667))) (node (node (lf 96766755192968) (lf 116557896908816) (lf 96766755192968) (lf 96766755192968)) (node (lf 16443154597) (lf 1044951121422778380) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 7010510422517748121612) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 9445804920315730313266) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 100062001020956) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672799) (lf 1004399485067329574) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547813) (lf 8781695092272004923406) (lf 16443547813) (lf 16443547813)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 3288703019) (lf 12080021550) (lf 3288703019) (lf 3288703019)) (node (lf 44535523106831) (lf 6936606350433440595976) (lf 44535523106831) (lf 44535523106831)) (node (lf 8657969257) (lf 9445534696641506197540) (lf 8657969257) (lf 8657969257))) (node (node (lf 25839664226315) (lf 13423370312) (lf 25839664226315) (lf 25839664226315)) (node (lf 62125695639569) (lf 138554572243056) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777875) (lf 7010609499510527197192) (lf 1777875) (lf 1777875)) (node (lf 17248887001) (lf 6567833617236861780010) (lf 17248887001) (lf 17248887001))) (node (node (lf 83418980840614172431630340) (lf 83569326489624) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577388723) (lf 1044957718626762766) (lf 16577388723) (lf 16577388723)) (node (lf 778319) (lf 6936768482219049484300) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 8560172060188781084734) (lf 3318163) (lf 3318163))) (node (node (lf 6509813777) (lf 1080977167783411740) (lf 6509813777) (lf 6509813777)) (node (lf 97926681115943859833552900) (lf 950357389318963242) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 747678907372978196) (lf 1908841) (lf 1908841)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 113260301500446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 1004406082942500914) (lf 15503777927) (lf 15503777927)) (node (lf 16846282987) (lf 8560136008302017871892) (lf 16846282987) (lf 16846282987))) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059301) (lf 1144052852273938478) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 7231790284410349322248) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 9445777891021384646692) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 116561319559252) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 1004399483054063624) (lf 16308936883) (lf 16308936883)) (node (lf 5973286937) (lf 9445831918823750402056) (lf 5973286937) (lf 5973286937)) (node (lf 8389566525) (lf 9445777894319919530026) (lf 8389566525) (lf 8389566525))) (node (node (lf 10671562903) (lf 86864505847836) (lf 10671562903) (lf 10671562903)) (node (lf 12819259547) (lf 1153037513016737812) (lf 12819259547) (lf 12819259547)) (node (lf 1876163) (lf 1044912086343876620) (lf 1876163) (lf 1876163)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3539285) (lf 1409392645) (lf 1409392645)) (node (lf 126455045701766) (lf 13825065000) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044953874296258756) (lf 1153037515701092412) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 7231871364596804927524) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 13086556188) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060971) (lf 138550679928886) (lf 61026184060971) (lf 61026184060971)) (node (lf 696403) (lf 6494001586253917896712) (lf 696403) (lf 696403)) (node (lf 16443662517) (lf 6936777503711955402790) (lf 16443662517) (lf 16443662517))) (node (node (lf 3288473609) (lf 79171279978512) (lf 3288473609) (lf 3288473609)) (node (lf 11363464594523139899412) (lf 1004392886252634124) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810587) (lf 6567779557548658819084) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634616894) (lf 1071953475720052784) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14563877013) (lf 1080958476085461020) (lf 14563877013) (lf 14563877013)) (node (lf 1423171020843745308) (lf 1044951123033391140) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 7047258181) (lf 9445498655749859262478) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 9297969755648862617644) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 1071984269629177960) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 6567833613938326896676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835723) (lf 13087637548) (lf 112711552835723) (lf 112711552835723)) (node (lf 61027123585039) (lf 116562057658446) (lf 61027123585039) (lf 61027123585039)) (node (lf 8117540287063797563540) (lf 8781415865796572561416) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 8560172046994641551398) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 139647641436176) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1153044109549633548) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 9002758782482003574796) (lf 6510321693) (lf 6510321693)) (node (lf 70926889525345) (lf 882808886426894396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 86441664369572064459407374) (lf 14227767324) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 1004407181648838694) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 6567779561946705330196) (lf 7047274535) (lf 7047274535)) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 13422362670) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 9002641686692668473352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657969201) (lf 8560136017098110894116) (lf 8657969201) (lf 8657969201))) (node (node (lf 43433863667727) (lf 13826023502) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124826914795126800) (lf 1080976068271931468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777815) (lf 8781496930589865377800) (lf 1777815) (lf 1777815)) (node (lf 1153056760913527000) (lf 792726998274670634) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 117108257235091) (lf 10200924184) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388711) (lf 1099000914155307022) (lf 16577388711) (lf 16577388711)) (node (lf 2089183) (lf 9002803818478277361676) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 9445831948510564352062) (lf 3227913) (lf 3227913))) (node (node (lf 6509764625) (lf 138546787385372) (lf 6509764625) (lf 6509764625)) (node (lf 125908377215173) (lf 950367284923760682) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040680) (lf 9445480644649884631060) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 138549069316126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1098994319501459506) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 9445615752638705991700) (lf 15772246187) (lf 15772246187))) (node (node (lf 900803498022609030) (lf 3539327) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 6272631650169745866760) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 6567806593440074252326) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 9297843639466133225488) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 950367282642059272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777865) (lf 8559928838321111941132) (lf 1777865) (lf 1777865)) (node (lf 141304224719037) (lf 9445534703238575964208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159251) (lf 3087335452) (lf 12282159251) (lf 12282159251)) (node (lf 16845791403) (lf 950352990869733412) (lf 16845791403) (lf 16845791403)) (node (lf 1892547) (lf 9003056020057410568204) (lf 1892547) (lf 1892547)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 16912449576) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 1153044112905076798) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438291503) (lf 9002758795676143108132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 24740957921293) (lf 1597468) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994319) (lf 113263120072776) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728659) (lf 7231871349203642138632) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 9002812839971183280166) (lf 16980549813) (lf 16980549813))) (node (node (lf 79724190736521) (lf 9664053264) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170901) (lf 1004399483322499084) (lf 12148170901) (lf 12148170901)) (node (lf 1826971) (lf 8560027917512914272268) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 9445831940813982957616) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671579283) (lf 6442827804) (lf 10671579283) (lf 10671579283)) (node (lf 12685058221) (lf 1098994318561935396) (lf 12685058221) (lf 12685058221)) (node (lf 827429) (lf 846754800640425998) (lf 827429) (lf 827429)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 113261241024556) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 1153052360651571310) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 792723699739787300) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552835717) (lf 109964249595950) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189365801) (lf 139651802185806) (lf 26941189365801) (lf 26941189365801)) (node (lf 729159) (lf 792708306576998408) (lf 729159) (lf 729159)) (node (lf 2023669) (lf 1098969576328790054) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 83565568294936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1004393985898496014) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369933) (lf 6936741460621285212172) (lf 8389369933) (lf 8389369933)) (node (lf 17249050865) (lf 1071960072789819452) (lf 17249050865) (lf 17249050865))) (node (node (lf 999903581552459926) (lf 17046683676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 1044957720237375526) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 738671708118220820) (lf 15638257863) (lf 15638257863)) (lf 3162419))) (node (node (node (lf 79790579942186610048679940) (lf 3309941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 786478) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 6272532570977943535624) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363561) (lf 7231979450987862016036) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113809185431691) (lf 1335392) (lf 113809185431691) (lf 113809185431691)) (node (lf 16107577516) (lf 1135020364117311566) (lf 16107577516) (lf 16107577516)) (node (lf 1827015) (lf 855758701360300040) (lf 1827015) (lf 1827015)) (node (lf 16980599027) (lf 7010609518202224869418) (lf 16980599027) (lf 16980599027))) (node (node (lf 117110136316053) (lf 113259898847256) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499289) (lf 950350790772703252) (lf 1499289) (lf 1499289)) (node (lf 8657838161) (lf 7010609501709550452748) (lf 8657838161) (lf 8657838161)) (node (lf 3195149) (lf 9445831951809099235396) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 10603528222) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 1098994318964588586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145191) (lf 6567833605142233874452) (lf 16175145191) (lf 16175145191)) (lf 3326269))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 1134993975837835294) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 950367285326413872) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 9002803822876323872788) (lf 15638241481) (lf 15638241481))) (node (node (lf 79791760605869320014209028) (lf 3375485) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 954876376337989678) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998018190) (lf 639585919246123016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731804336) (lf 9445615761434799013924) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 113810124955783) (lf 16912769148) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 950337595827666952) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1044909887320621064) (lf 2023575) (lf 2023575)) (node (lf 2089211) (lf 9445579735936314867754) (lf 2089211) (lf 2089211))) (node (node (lf 7822230218758660702340) (lf 139648178307096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341467) (lf 950362885400789012) (lf 12819341467) (lf 12819341467)) (node (lf 876647) (lf 9002857861673805905932) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 9445804950002544263272) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 376872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 950367286131720252) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533741) (lf 9445777882225291624468) (lf 8389533741) (lf 8389533741))) (node (node (lf 2885804043) (lf 10939924496) (lf 2885804043) (lf 2885804043)) (node (lf 792728653582860428) (lf 7822338320538517733428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395921) (lf 7231862342004387381256) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 6567833615037838524454) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398543) (lf 918813493921284112) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 1071972718918615048) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 6936642381429482881036) (lf 1007691) (lf 1007691)) (node (lf 9445872513900345000124) (lf 9002857881465015205936) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1677893641) (lf 6442778652) (lf 1677893641) (lf 1677893641)) (node (lf 1126003272882405530) (lf 1004400584444756004) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990851) (lf 6936714440123032567822) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 1144024264971190312) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 1153037516237963332) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090831) (lf 7010528450110397169700) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000833945388945089052676) (lf 138551552344092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026049810471) (lf 139651399532616) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 9445480638052814864392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 8560136018197622521894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724123619464) (lf 109960827043856) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685058197) (lf 1004407179904008204) (lf 12685058197) (lf 12685058197)) (node (lf 1663131) (lf 6494001588452941152268) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 1098976173398556722) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1946329101) (lf 918833285130780700) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 1153044111160246308) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 8781532962685419290638) (lf 15638241477) (lf 15638241477)) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131685) (lf 139649520484396) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960038027404) (lf 6124949611188743929864) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584210993) (lf 801730898994544676) (lf 7584210993) (lf 7584210993))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055115281) (lf 16107044960) (lf 26941055115281) (lf 26941055115281)) (node (lf 581655) (lf 801715505831755784) (lf 581655) (lf 581655)) (node (lf 16443580633) (lf 9003083055948826001446) (lf 16443580633) (lf 16443580633))) (node (node (lf 46732801155093) (lf 86871619387416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292339) (lf 1004407180038225934) (lf 12819292339) (lf 12819292339)) (node (lf 16980353229) (lf 9002776796880513089548) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 9445804925813288452156) (lf 3227907) (lf 3227907))) (node (node (lf 2080612369) (lf 1135019264605519900) (lf 2080612369) (lf 2080612369)) (node (lf 46734412161093) (lf 1153037514224697382) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 6567788569145960087572) (lf 16577781927) (lf 16577781927)) (lf 3506485)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 7527091324072197799966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512007) (lf 1153037514895786032) (lf 13490512007) (lf 13490512007)) (node (lf 909419) (lf 9002812830075578630164) (lf 909419) (lf 909419))) (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292645) (lf 1144030862041055278) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 6124985639985762959368) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663492272) (lf 1153011673150914596) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 927828394321764490) (lf 17047249022) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282405043) (lf 950350789967396872) (lf 12282405043) (lf 12282405043)) (node (lf 5973385241) (lf 8781695088973470040072) (lf 5973385241) (lf 5973385241)) (node (lf 8658067579) (lf 1044928579018293290) (lf 8658067579) (lf 8658067579))) (node (node (lf 3691192343) (lf 7822338305145354944536) (lf 3691192343) (lf 3691192343)) (node (lf 16845873331) (lf 1071972719723921428) (lf 16845873331) (lf 16845873331)) (node (lf 1892581) (lf 882782498147827724) (lf 1892581) (lf 1892581)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 12214255656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 1071979319478042684) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734147099646853164) (lf 6567788577942053109796) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 116560447045686) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843385361) (lf 9002749773083725561864) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936101521842143284) (lf 8781442903887011250214) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3288473613) (lf 86871082516496) (lf 3288473613) (lf 3288473613)) (node (lf 64325524299813) (lf 1004380791624548364) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810643) (lf 6125057699778824273932) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 8560172052492199690288) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 94561087356956) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 1004407181514620964) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 6936723447322287325198) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 10920688686960707141640) (lf 11543101484) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8634004080183119200394) (lf 140751649374288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 8781415881189735350308) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017453136398098436) (lf 1597480) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 131955086458956) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330671253) (lf 7231889363602151653384) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089207) (lf 8560145025396877279270) (lf 2089207) (lf 2089207))) (node (node (lf 96766755176584) (lf 9664462864) (lf 96766755176584) (lf 96766755176584)) (node (lf 16443154581) (lf 1044957718492545036) (lf 16443154581) (lf 16443154581)) (node (lf 6510321749) (lf 747674509326467084) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841393) (lf 9445831941913494585394) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 85837127663780156267462668) (lf 13422362652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216607263) (lf 950357389050527782) (lf 69823216607263) (lf 69823216607263)) (node (lf 15369543845) (lf 6125057704176870785044) (lf 15369543845) (lf 15369543845)) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898341) (lf 1135006070465789998) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806735) (lf 7231754255613330292744) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584161873) (lf 7010609514903689986084) (lf 7584161873) (lf 7584161873))) (node (node (lf 25840603766799) (lf 13691543628) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215841098488869093392) (lf 139654083887216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827033) (lf 7231970428395444469768) (lf 1827033) (lf 1827033)) (node (lf 2105577) (lf 6936768498711723900970) (lf 2105577) (lf 2105577))) (node (node (lf 83418980840616371454885892) (lf 1080947480969150488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819292327) (lf 1071972719321268238) (lf 12819292327) (lf 12819292327)) (node (lf 1040479) (lf 7231916387398939181068) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 9445615775728450175038) (lf 3350935) (lf 3350935))) (node (node (lf 1946361873) (lf 1144027563506122780) (lf 1946361873) (lf 1946361873)) (node (lf 117111747322053) (lf 950362886877184042) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243881) (lf 8560036929110215540756) (lf 62129454243881) (lf 62129454243881)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 116558836432926) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 950367285460631602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 9002857866071852417044) (lf 16040943819) (lf 16040943819))) (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523123217) (lf 666607517010395144) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 9445804912619148918820) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 138551552344160) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 950357387037261832) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 6051171644292049518604) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 9445831937515448074282) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 10603446300) (lf 10268893319) (lf 10268893319)) (node (lf 12819194011) (lf 1153044110086504468) (lf 12819194011) (lf 12819194011)) (node (lf 1876131) (lf 1071933684510752780) (lf 1876131) (lf 1876131)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 1153044112770859068) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574799) (lf 747687703466000420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624500363) (lf 286748) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994343) (lf 139650191573046) (lf 34637904994343) (lf 34637904994343)) (node (lf 1745107) (lf 6567788562548890320904) (lf 1745107) (lf 1745107)) (node (lf 139104664576181) (lf 7231925408891845099558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957257) (lf 1134986279256391696) (lf 5435957257) (lf 5435957257)) (node (lf 11363716799950764670996) (lf 950350790235832332) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827027) (lf 6936714439023520940044) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186097745982) (lf 1153018270220681264) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14563877001) (lf 376860) (lf 14563877001) (lf 14563877001)) (node (lf 1423205656064065580) (lf 1044957720103157796) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 7047258149) (lf 6936768483318561112078) (lf 7047258149) (lf 7047258149)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 100067101294636) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 5436448781) (lf 1099005866588143720) (lf 5436448781) (lf 5436448781)) (node (lf 1080995317913796814) (lf 6936768495413189017636) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743109) (lf 107214597963822) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 13825212494) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002018649834406036) (lf 6936768480020026228744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 9002893904764476096550) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 7527172381168909221904) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 950340894765252622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820749) (lf 9445480640251838119948) (lf 6241820749) (lf 6241820749)) (node (lf 17249067261) (lf 8560172059089269456956) (lf 17249067261) (lf 17249067261))) (node (node (lf 87421577519247) (lf 786460) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 950367284655325222) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 6936714443421567451156) (lf 7449927719) (lf 7449927719)) (lf 3244337))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009387) (lf 13690830894) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644900102929432590) (lf 9445363544462503018504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7583965233) (lf 8781496945983028166692) (lf 7583965233) (lf 7583965233))) (node (node (lf 81604190059559036492267526) (lf 14228414548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11216124826914660876304) (lf 1135019264605683788) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728711) (lf 9002857859474782650376) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 9002803834970951778346) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 1153044109683851278) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826975) (lf 9445525676248111906828) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 1153029265336959044) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 139646433230876) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 116009885892650) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 6494019607249497178132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178813)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 139648580960286) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1099000916571226162) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764498567338) (lf 1098959680724140052) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 900803498022609028) (lf 878285499884830736) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511117) (lf 12080382004) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 6493992579054663139336) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415253) (lf 6936741474914936373286) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175854089) (lf 9371630615761105649680) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 116007604191240) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 6051198665889813790732) (lf 14564270233) (lf 14564270233)) (node (lf 141304224522429) (lf 7231970450385677025328) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671546503) (lf 327708) (lf 10671546503) (lf 10671546503)) (node (lf 855787295240175770) (lf 1004396186398179364) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892515) (lf 9445777877827245113356) (lf 1892515) (lf 1892515)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 17046683688) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296242312) (lf 116011630723140) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826438094895) (lf 9445480653445977653284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42333143965709) (lf 116559171977244) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123601455) (lf 116561655005256) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 747672310303211528) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 9445534697741017825318) (lf 16443547861) (lf 16443547861))) (node (node (lf 97316511015053) (lf 1143993478645399568) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443154611) (lf 950357387305697292) (lf 16443154611) (lf 16443154611)) (node (lf 1728715) (lf 8781388846397831544844) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 9002857882564526833714) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579275) (lf 131948911902748) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 1099000915631702052) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 8560136005003482988558) (lf 7852564549) (lf 7852564549)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 116559775957036) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 1153052361456877678) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 8560081973902582349860) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 131954482479150) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365777) (lf 14227865684) (lf 26941189365777) (lf 26941189365777)) (node (lf 974937) (lf 8560081958509419560968) (lf 974937) (lf 974937)) (node (lf 2105591) (lf 1153012772662542374) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 10200776728) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 950352989393338382) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241755165) (lf 7010528436916257636364) (lf 6241755165) (lf 6241755165)) (node (lf 141304291885296) (lf 1153024867290447932) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 999903581552459918) (lf 918844280247222300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 1071972720931880998) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8560027921910960783380) (lf 15638257831) (lf 15638257831)) (lf 3195187))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 16107044910) (lf 3288703013) (lf 3288703013)) (node (lf 131405532684431) (lf 6493893499862860808200) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074417) (lf 8560145024297365651492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87420906365063) (lf 786499) (lf 87420906365063) (lf 87420906365063)) (node (lf 131953275011216) (lf 9372026969911710318676) (lf 131953275011216) (lf 131953275011216)) (node (lf 2023647) (lf 8560145008904202862600) (lf 2023647) (lf 2023647)) (node (lf 16980599019) (lf 7231970447087142141994) (lf 16980599019) (lf 16980599019))) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482905) (lf 1004393986301149204) (lf 1482905) (lf 1482905)) (node (lf 106390194929471084095537232) (lf 7231970430594467725324) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244301) (lf 1071984262045827152) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 86867861372958) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1153037514493132842) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404873) (lf 6936768486617095995412) (lf 132506789404873) (lf 132506789404873)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p34294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c3388f971a0e17642d686cd0d361c0c32a500d8bb2182a529c3dd07da1ab443dc80b10d621ea4e3cffb10b51db61a287831a161d8c3c58cdd200e34142df89c70b92341c338900b18e2119422c8a53052a33443b68d00a01707fc02582a10431340630881fb014a116468049c78f06342c8038d050b7e0f740ff821b043e0a54150802b009e33443b68c71192e07ec052861108b2130412c83ed0f7e220c402478383fe17343c189c719e20d4c14a821aa00301a411a4ffb910a1f524e3c7831ffe0a5c2e681ff1ff631c43b18053042e013c6828465192e11640e689c69fff17340ff8ffe8f0717340ff87831fff0d3410d47838b9a1e2c0ff87830552012c7fdc34d043d1e0e66886110f161e0c3b681fb06a60a848038c711a0a029422c85bb1a03340412c476d99a21e2c66e8fc505661db40348c868edb33443c58cdd03fe3f1415a82350bca34223b1c76d0ec53f6e00c8188944b11fc284476f8ede218a4c8c8830f651db60fd8cd1063e1db40ff82651ff608623b6c76d144a26446854763863e1e2c66e81ff0ec6099410c804b050a31c2514c6e91a0d1d8e18f90071a0a0f740ff876d1a1616e45148a25132233443b1821f0056012c0278c71192e029422c8fdb1f951d8e3b68d0b144a26446688a290b720c7c8038d050f1633740ff85930b92341c338900918e20a84678832506621c546738c971f3e3e4442c8fff0ec61efc8005009814a1164680825aa00f07fc02985cf043d40162dc83dd007211641f686a70c6128963b68d0b063e1e2c66e81ff1faa086c10c8d050b1e1724006804b009e341c6388465192e11641958a2519ce0da411c4a298eda342c18f81ff0c1a184466889910432003c1314991863e1e2c66e81ff052a0a5c6788c71064a0cc46738c97009e087c2c985c90b9e3e446838d0508ca0da41b38459197e264467e476d863e1e2c66e81ff0b9a086c10f8011002a00ac0258053009e31c46828465192e11643c1876d0c1a183c3088d0919a20a54678832319ce1a5418e85ad07260da42ec8cfd197e341c4c8c243056e28a23c1ccdd0ce219d468386e31a191db62dd845907ba0c7c3c581ff0c5e217443087690eda20243c183ed02d2059c06680a519a20a54678832319ce1a5418e86e90dca0df434789908f6f1da43db484d8b1a1dbc426500387c201ac23f85e3082d3f367e68cd0a00309947ec4fff99a233747e282b106ee33f27fec7b311061f4a7fdc04b18e21e2c1428cdc9fb3184412b478b8f163f623e0c8850f8111ae0ff8ff9043a163c2c8846a9ff3003400782350b32098a184c15306113f261618cd105a20b3c7e44ff79fba1fda7facfdd0ef53fce1ef80530b9e10027f8c3df00a6173c2014fef8a3213627efc76d0f213f7644187be8fbf22143ef446b846a005c131446588d614c4232478b83fe0a6c14e828f19e231c46688fdd1fbe34142e7878b043d3fb622484669fd7006420781870a3e10f23c5cfdf1a0a173c14d8cf1053a31c41478cd11fba1844132831f0696325c3c5833b19cd3fa60668fe790c23f9641d87828f1700d40e683df014a07ec0a9825b0f7e1d8c3bd878b019a05bc22884bf08093f7e14e8c71051e3344052861103f60a6c67882650b76116401c8fdf04b61efc3b1877b10b2033431881cd0e2a325c1aa8d0a9fc71dfc7f0c87f10113f7e14e8c7108b216ec14d8cf1051e33447ee80a50c2207ec13281ff043e173468587150c623f6c42c4fdd814a18440fd82650056014c0278d05192e11640e680cd0ef63f6e3b187bf04b53f660ff8fd51a0a3f64015804b009e31c464b8fdb04360c7c19d834d068a339c6858cf103fa054c34984c1039a05bc7eb878a9fb7013c64b804b18e200ac00783dd03fe16442d785cd1a16116426083ed100a1d8c3df826319a207ec30880a504f2096a7eccfd51a0a07fc10c821d063e0d2c19d834d068a16bc64b8ce71a1633c40a984c103fa1a4c38a86ad10ee3f5e3b187dd06193f560ff80530b9e08727e9c85d1fa321fc3d54fcf8b7a00ec10a4fcd871633c2512ccbf048628927e5c77b100a03340b483ec9f93321c68480b11f8f18641314d018c5e1efc44188588f3b07ec02e82c504550446449879c821f043c00b811099b332a4678832d192d33366668ddf066239d2666c32f06663852641c05b0baa08aa63fc0b70a9531f663f8c7d199a0acc6414c7d857a0ac463e4c7f99b231fc1648cc899ab34047e38c8b059233527e3c2d5059631f2680cccd19060b346804fc5997e33741578cd09f87090c11d8caa99333f0c64c8327195d3f0e195832919193e962b98fa49f8302b414980de9f7f10b42138508968f186432b4b45968a2d1c284461b8c36098a7dec57507b62eba7ddc3a71f731c2c38485ac9f6f3e6c0f18fb5837e00a221fc40d081e08e221cc43f09e210e27d9c3df09a2172c2024fb18c2e18542a54faf907e17ee445882c8bf317ec2c085f89f5b06fc05c4fab905e22043cc4fa98886116a3b8c77110453e9e2b9840b088a120a7d2c40b090d3e8e38387469f431c04395465b888a118232cc65b0b3219621d0c61d0a950e7e1d08549073d3e7e308862c9f3b174c30986429f37066c0de81e29f3307040ee4f979a12199c66e4f95815602bc2a54f938b4a164402782209f23056418e4f8f83ee08427c6c04901c1) (ReplayFast.packedGroup 6 0x16dc3c8821510761eba81ac1a5070140ae206843ca04f0564004902719b233c464b8ca903ee3f3c3d5887f0ff240ac685871503920ee2815c1590012409c66c8ca903ee325c7e787ab10fe1fe467886e51a1a1c4c1db5027801232a40ac8c9700760c4c00c820503ee2c7c5908fcd07160e0c6688cfd203a40ac1998d0b1fb21f0c43f87ab04221ba43758d07204e40ce11f8cbea057002465481f7042a1e9c44187bf1fb140761618231197d1cc60ac80490301190632f867f0d06342468685d70c1e0b443988640a00b00241448ca8845f0b0c12b82550b0e00141174fc58bb616b2501c65f06050f46330901c876b103c014431b814a0332178c3dd09820faa107ccdd001232a4107823b197e0da410282491a0e177c119420f99ba0bc41b48205041e08c41b48205001232a400c8069063a321c18f8339067e33c468583b50f4e1eac441887f0f7e1fe418d8cd10566029c815431b801232a413d839319fa0af4819420f86d2081458f8b210b360c6c34b8695062a08e4685800d00de01b40348509190e083c668838b07260e6c7eb8cfd03c60af40e98a02841f002465485c103ee0acc13380a704aa1f0c43f87ab041e0ccc64b81b503010bc666e8cbf05e23f1415b839319f90bc665f8cdd040a002465481f7163e2c8417888830f4e0ed4678833907a23f34108802b0002000c01f803b006e341464b8c7107be05640c08189036a06b426790050b261a6434b8f950a1200a4207840108ba0e342a55005840a002465481f71f220d641c5822719a21ed43e082549f9b00242de8ca887a3002413f8ca8876b08140048ca903ee0eac13d83b51a160cfc34a85bd041e084466c802b007e3e440ac8d0509a20df40c343b583ee1704197820e85e332fc66e82f1076a0c7c19e8339067e0f4467847ff8146046c06243d1801232a40fb8cdd04f6325c01d820d0f5621fc3fc8d0b0f7e40ca178c7ff0f7e1ecc0048ca903ee0d648028367044e17442c085870bae33f400080051a123f3410882590f52334444286190faa0bc41e8865f0e5e19527e6c0091f9a32a21daccbf19ba08140048ca9076a0c7434a8d0b1f9a002465485c10f7e07dc81a8cd1071633c4197820f0f5621fc3fc9032a06b1efc3d9825704aa161c002822aa067002465481f71fb240b6668838b19e21c541db43b58f7e33740ac902d001232a41da8fcd84f6099c7e643b5801232a464b803b03ee095c668838b19e2336410687ab10fe1fe40e483b4a05b00246548159192e00ec3df87b3197e33740fb85830b0e08ac002902b19a20e2c6788cd904f6084c3d487ab110a21fc3ea87f905e218841db502b83ee099c12a5005801232a40fb835906d232fc11d8228846f1e9c0048ca9006e07dc11b902a945328a46854237846e32fc42c88050f4e00246548037163e2c8418f86110b7a3e3c11f8d07205a342c1948333200a339c64b8d0507be171c02886e10dde3434388863108a210047df836b206306b41c0502d997e002465487a7006e16f47c79023847e28a2680c5170a1108de3d38009195200dc58f8b210402340468385df2046339c816831f0dd2342c1998c9706d208dc7c8806d00de1a5c3798508a05f3efc305502d801232a40fb902b8b7a0852811cd011a0e1e9c0048ca9006e07dc81582150b82408a815cd011a0e0024654832920471ba46854d01840221643d3877b014a0024654803703ee16dc7c782150492337468086610cbe34242f28303046604541b480c919ce114422c90231a093406308831f040200246548b1f164218bc3168d0108a234148118ce706d20e0429090271a160ccc3888c971a1a3e440d686df0b361424814c06f046d409e1b482010d2a1b7418e801902b608dc812c5e90a11408e0048ca9064e0ca464b8d0b1f6701447d94fd7863e08040048ca919e23364190832f19ce342c1b486951f21214e43f885291cb07140e180288efb22143be48778e2a18c23eec7c30f6e1e723b0c76100150bbe08d82ee8f1b31c41ef8d0508ca1164472478b83860e8a3b2c76500151e0e34a8d0a8edb19ac2fa476b90fe21723b1c04b03fe1d8a3b4c3dd0b7e13041f64763868a0882004c0090f163374142828318e233c4357c345201500263c18d0b0eda33c4357802b0096014c0278c711a0a325c38a80088e5b220c3ee4009839a1d8c3c58cdd077613043fc87fb0ed21dac3c6878102de002480a46af8f06342c3b68cf10e2a16e43968c970ec61e2c66e81ff10ee16243498ce70676401c10f8d050b92130468386710c5a21743b488790d5d21de3c18d0b0eda33c438a85b90e5a325c3b1878b19ba07fc43b8ce70676401c10c821f1a0a1724260803d14a6341c35684590ce221e46388769052e21747cf8cd090ef1cb464b876303fa0c1c0a98fd710ed40862a284669f2f1ab40b7887d9fbe21f243bc7831a161db467887150b721cb464b876310b221dc35684bf098234141ef85cf080a11447cb501f8fc221fc3e1501d8c1e174c80dc62d2033163442c888310911cb63b68cf10f06342c3b1878b03fe0d2c10f85c91a0e1c54396868f0eba2a8a396c78b19ba19c480c47258e4a14cc396501986961d8c550501783960ed280ac12f0189404e0358508a0230f7c202500f80de14227cbc3df0f06342c3b68cf10e2a16e43c58cdd03fe2c7c31886330c1a)) (q (ReplayFast.packedGroup 6 0x1fdc1dc44d78a36135a832c89920c721cc41050618aee0f5c7cc417d82fa135a82fc511095615fa82ec1031f4d416e25d854aa0b3177c30550579f2a00a2827c7350926413a82ac6030b5a1bfc39150538b92086a828c56509ad1e9640187a4a09f40142bf504d865e39b2825c8810fdd412636886cd0b5921e643f8878a08f193424050458e0a1c0c2d6504389761c0c34d4fef896e3fba820c2cd1e4940fe2ba870707ae1d2a81ec103090540de25b856309ad40b625b84d689a70fbc2694845896e134a04fc8471089027604e800d013d33663018cd88d6b1ad436085aca0471d6c36785750d621ae437d9022a0530c3c1cf5025861e0e8a811c743203b191432485aca02706fc07d81da8feb200c3fa5005907a3fee44988909fd71c047ebc5670e513f362b786cb079a1cd27e4c40b087922264458888911b223441784c6902320b44458810905f22044174fc787a606847cc4793905a222c3c94d058bb21d0a66cc6cf0aea17f42d687050c8a1d0a65fc6b10d7216b23d1c8470f451e5e445879696431be438b4a6f832a3e62108c03f042129562b183ef09a929360568fc694530d1410c48638c321952406c7070ff71b6c3a247bf8b6617d22f4c2010bd240a2107c2010f7e0dd428485e9041d1efe10082330f671b4481247ab8b4a166403182348f1b01240734783815a037a348c0491f2a037a320c72d0f4d133e09f80de81d33fec3d440e581ca003c07444058a3a14221cec15903010e5630982cd014e09621c7c5df20010c5e43587fa846f07cc4af422d814e0b1412c4229840a0ddc119420f80de08d20b7c0b104c5001e11b8cf1072a0da465f836719fa0c5c18c830f06b2083c102800919520e3c144839d19a2002466c8c9719e210143d387ab110621fc3d987f9000e342c0b78fc9149905be1498c710e2a07341dc4007992e002465481f70dd2341c11f85d5045208b47e48057000e0a4c12e8c710f1a00a40e680550772172c386816e880b00246548c97007633640fb8404873b00246548c970076336467881f704de0e7444187a7080b08547eb85c114510e763d987bf045d0e3e11b8cf1072a0da465f836719fa0c5c1878359001232a40fb82890d221e9c44187b30f7e0e3c1178c7119a20e7420284cf1a0a119422c8a5a899f1e44678800919520a2426884cf1a161cac197871514a910160048ca9040a0e54187836b06ce0c5c1b48cbf046e1a443d388830f660e3c638803703ee0d6467882890f7e33f41178cd10f5e20ec40685bd06da2c7c590825d0f060b3c6438405097e18c468283df00a213348098028880b002465481f7072a0d6411b8cf105121a443d388830f7e0da465f836719fa1ecc1178cd104ba0814107830f062e0e3c63887ab10fe1dfc42e88650396190422884591a0a0f7c028840507fe00a42e38fea8c830024654803703ee03340678005022a218c116823f060619046834863801232a42de8587140618ba3c1c009195207dc1ca8359046e33c414486910f4e220c3df8369197e0d9c67e87b3045e33441ce830f062e0e3c63887af107620343c187911a0a119422c8a768f2301440c44783801232a401b85bd19e212fc3188d0509a2133c685872b065e1c545374691846e33c40048ca9051216f41ca8317061e07dc1c78c71006e08547eb832f145118c61ee845907d90e3e024837d030108de1ca8369197e0d9c67e8317061e083c0048ca903ee2c7c5908fcd07160e3c66882c30d2218447ec87c30f9221fc40087ab10c608dc638829f0c621e0c02483c501ce06242b28f948f07002465481f7192e00ec7e783330422408c6854631853e1144318870d078908de0048ca903ee33f465f82c3046e3f62354c45101911a461c58cd1001209cc6544395801232a43c88009195208140fb839518e21a44678838b0706334467e8611014a407412d82378f7e220c11b4691801232a41ca8c71006e401481d8d0b0b8207dc3c18715042a1eac43f87f9206d0e560048ca9200a40ec68585c1041e07dc1ca829f052633c466887830e2a184434882150f4e1eac441887f0f7e21743fc825b0c620ee405080a708a2321c09f80e10092072464b4691841e0e541498cd10c22401481d8d0b053e33c438a8783001232a42e0820503ee000c01d825b192e1f0c19e8f9110fe1a443544395a00a40ec6858205001232a458f8b21072a00ac01f803b1a0a325c1ef833d1f22164c34c902d19e21e0c38a8a550e56159c2b28404a05b0cf41c683c5031215941cdc54b1f2a40b21cad0052076342c102800919522c7c590839507360c7c3c18333063a33c464b8699009206240c083c5036a15942a58f9509a640b622e80e68737002465490052076342c2e081f7042a1eac43f87f9205a1eac43f885d0f4e220c3df80091952401481d8d0b0b82083c10281f70c223f6412d901d014e33f46438383027e33c418087150cbe3e7a1cac0091952401481d8d0b0b8208140fb838d07360e546788cd119fa1e0c308901d042a095c7ee87a6a077081419f86950639407616482c3203a321c0348cbea07320ec406503783960ee23c1c205001232a418f832f0f060c72354c8790d51409e4c887a69faf002465485b703ee08541088fd7206540160048ca9204e1e468028cf1071609cc668416f801232a401d81f70d921ba425f8d0702de) (q (ReplayFast.packedGroup 6 0x95212dc1fb04b5095e0fd825687d30f741f443eb87ba0faa1f6c3dd07d908560fb821488e715b423944c7896a131a261c4b50985132625a84c88ae315ac2bf456f8ade1cd20eac57103a91cde2b787368e6715bc399473b8ade1cea23cc56d08f111de2b6847688e315b423844758ada11d2109c1f7042508360fb820c8fd3200c3f444eb908e13aa005c87f00151dd643f87748ecb22143b24807910a201a3d4c8850f512126442885a903321cc40c47bd90e61ef23ddc8810f75205e445881690032004436483b9002215a407c801101d20a641d88288f0f20ec3c3477790761dda3c7c86b0f1d1636441858c8ec3220c3b04839910621922c6c8490b191d9e425858c89d720e4275400b8ece002a800c56b20bd3e8e19f869502b60dac18e44d38a2e158c2694f9b832a077239cc56f0e71234e2ba88d29127147c4494769807a1da21cac1fb072905be101816e9f3308048004a4d8406293221fc201087d186e101861a9f2315d47d1422183fe088210fc1ff043d0ff61ef83fc88070f7c201469b89761a6a0aec4bd02b9086e0ff821a843b07fc10e421983fe086211cc201047108d61008234846708041194231840208c226dc4b709b5135625b84d489b312dc26c444f87c6113a1ffc3df07fd339e0558f8c88030f7c20044838ae6120a20bc3e1082d098e1018262890b15cc24244818ae61202243c573090d12262b984888e9715d43a547438aea1d0a3a3c5750e8d32a60048ca8800f001c673431d840a0c72682c2051f2107862bb81e083b715dc0ed41dd8aee07723a2c5750e891d262ba874894df0f4c8394a678df6423a532c6d520850e3e100838e88d70a3c2354a618aee3e6a52ec1930371078e2bb81e294b310342844a579f8e0e02528c019030d293e2228466940314743ae89738c121bd249dca5f0051077e2bb81de91ab010404b48d38db23412404c57308161422271ca611012146446988d503e207cc0f48973127628042bb819514be138c52c889302ea05ec01480ff0382076a271c4e314ca07c44b9837f14a20ec41be8a57078a07a450081950aee07cc49d88090a3212dc2b08a23149e083c1128a5d14de15f47624a5d8a221d3452e4a5f8aee404a446c4c1181920b6353888c9013413c52f84e314ca20b4530476b8ed62022416c50b0ad6147425a856103e207cc0f48973127628042bb819511260df40af8a5706fe294435384c7105a222c44a908b1f32299c1e386f90ea24232827d04f14bd223625a856107622232447c833111d413e53081f1209d425e2e4860aa09f25cc5308a5909c6299484b850d0ac207cc0f4893b14ba2802446c71702d22232537cc35149e288c1be820f14ae08947664a5d832a15dc2b5908b14de07047e38a67078e076c52b86f902061b2c8278a5ca12f29943a88a6703d2422c50048119022108a84ac0fb01fe00a2829c1ff20a5424e37f86fd0b59204e44088128f37200c3cd4893832a02540dc4891912615bc44887348fc321fc3f0508d8d961cd281ec577081640f20bec51b02f91fee2bb83d90ff541fe06c8028898b12d42624425881210923e6c8730f9a0b5a6f8c5191be105f6363817c89af12dc2b284d6a0ef0714224854a901b15d440644e394c207a427150478816411a661c505037120ce4238832995b343c656823f1985206e449881aa0db1c041df9024a0a3010406f4ee787964202271c4e314011fce37a904319b1138e27187f29be312dc8284a6389c2137c1b244d3896e134a52ac4b714a9138e530908d09c5296e1f8846489c73f1c271487190e621c2271ca6109c6421c83b4a298da217f437a457b8a121bd4304841689c70efc0e090771446295c5278225078e299c36581950af6138c2b5857703e6076c49d80eb020641fc52e44e3878e138a410c5670e45138e533875314c6065452b88d30aee07cc0ed893b020603fc11884e28af714840ca8a2314ae293c1128a6711a623542bb82e305c2298c49d875d03b6040c07f8a5d046218fc2718be71dd215ec36886e10cba3b942c88249043638fa2bdc75d0a12178c32e84171f62182439086f489c7293c5338a5d0c7e03ac2908a23044a294436585550ad6234c1d5857d0af61fbc1b2836109c6139c23b881b1042224c43987951056226439d852b20da296c773832b065237c471d804f1451296e528906d0eba235484984f90da219747d885670aca296c52f8169098a11640e750938dea18242fe841717b21422836c69d0d7641b452f47f38fe62804848c70107ae423e2ba87570d9e1d12846d07721170f5c2ba8a6e8fe71fcc53350518d764142844c75d0d15421e2bb8a6ea10b15dc7cc508388ae352a0bec4b70aca05f23f9ca2314c228040e085770e0207c40f98fc712e624ec52b819514de076c1e380eb0206293c52e82250fe612642468a6314b6208e3ae8fd68fe718fc365856f0fde0d841b2830709ce0e9c23b8253104a0b643e8c8030fa11fbe2b787f30fde211c4408823112e11d4293873aa10308941b2507f8c7e1ce483ec2d720f7226483cc8730f9941de0f88972a0eb12dc0be417782fe05dc01450738aee06840e081e2a0e311142a5506f8a6614d41d1506d82d2131a7e3c5771f8d20361ea880ca0d7023c0448028a0d31be47e647eb91261faa833c409106f224c41b84ea8fef1b5436c85ac8773) (ReplayFast.packedGroup 6 0xd7a7f1c51d0a42026a063c03907d23f8c06351d380623e3a8e8c06f00d2120a8e7cfd30c5d473601b8f8e9ffb0ae41798ffd045516062c085870c5d472e0408779901e1de28e4c0a5055e09628e3c63f0e6d4716204849308e5470e31d849908e9470634a831ca2d7010409e916aa33701840d5919aa37f14642b286bb108946f6325841109010fe62b1844507f211828ddc4310b8e011c20151b98a22124c2b851b78a2246d62a9857087a316c41e851b385f21a228d8c97909a625ea8d7c4990c6e46b439984df09ca15c486a8470a35b226444d9063013e11c426e8570a357146c047817b037146a628884ab1121469e6b6828b1cad469602385c7086210028d1c2970096039a421c871108546862b28567202138b62e58724996b32d41248243049a326a65ace2d049608fc65a4e2d9c5a327a8cfc01101c146766bc8d051a5533a6674824b047e32da674cebb047a33a28cdc043013546368c68d5d04e634da8c6c279231946661618256a32f003c00f8182a32b08fc1218e56a327006c00e87f6a323173410d518f9ce6360413e8f20a31b0a2c722518b809608628c4c8350fd20cda8c3ce5104da39828c2c3291c51460e73182851a8538b61228e2c9c87390c13982791a69390e721828b1ab545fe8bf826d04e639528c0c01f031145fe776827f1c8545f67ca909d01bd45ee0248188a2f3157c06181cea1c31794870516f8a0a066c0cf916f090545de2a88570a2eb15442528570a2e7154424f8570a2e3041c8b7c105005145b6026916b815203828b4c69d09a5459e02784daa2cb013c02984d4a2c716742d18656a24344841d151618a6614d41d2515f8f6608e2530ca6122ba078c43585470826120a8aec505033e120c8adc44d0051295628b8a54a2b3098c30c868aa13b012402684d4a12b18fc2048443213a1cea7dad147212a077e8a381e103be067c7da51578fee1d228aac0a90219454e41d87b09f53071c7d451518a8a11828a7c1c103bd453627a85050875452e20981010905452613f8e46a28f06f40cd81dca20b44141f45009837a40228a2c5f701021ddc42a5143837a152a8a0c04101c144fe2469119888611d284dc443213542360cf908c95f714ac0e74a8f95f618ec54750678ada419a7a4c0f52232075213acf851e920ca4747426f9fa21dfa133c27504ce09bc77782871ab1099e133827d04f63572137c26f04e235b213ad13f1cae34cc13a8e40a27f44fc69882811c8944fe13582691a6d29460068a50a27b1734110513b80a24042802c739200a15c289cc557098d44de2ee85db0a1144d62a784c6a267424c896c5c50e4941368969133209a3d02899c325065239ea896ce99225a3da2448c8910ae144c638a8c62a25f0f9c262488f911e2c8260fc3a30c360e7a60ac00f04c52efe05382b304a92e9e5d38c3317560ca460a4ba7977e307c1978ba6977f0c941908bbea25b0c847a7512b84be16b23fac7f5113944a63e087d4a24f1dbc3174891912220f20c5c56708c106160c580110309449628e86090869448e0588028a24302c430d511f8df220b288ec58d1009446e30c8262a23342fc23b5117815a098a88ac06311a9444e0239010a2230f8c2a5510f8c9a1202886c5d9208941b60e0906ca217012c11051098ece40e41f451078e0e0e8a882c80f0f61440e328864f0b5944060df810503b5434631b86f91ff6434439b80eb078e078287fc4170a1143f62e583fca1f702a406f50f98e0e1d2a87bc503087943d62058480a1e7065c0dc50f18d9a1a6a877c4f30a0e06e2876c04d07fd43ae2a38466a1d30134873c5cb080543962048fcaa11f153c285849f07ce423a871c101005143860348238a1bf1c041df872aa1bb1d5c37d90db8d9e1d0a18cc3190d3543663659072a1af173c80850d5a0c6210a869c609087a10e42818fb3140143467fd881b0df218dc39984e508ed433e1ec81dca19b418c44c8738a197013420050c98ab2059c35384c6a18f151423450c587ae4302861c019030143063838744a17f418c3d050bd8df21cca85dc0470082119285cc52908b542de02480dea16b111c2d650b38a4e1cca858c44b0c8e1202857c60f0b6217dc317884910a142b600f8180a1570f94232447d9f6211f422750a98816120a393ca2921261c9a853c44908c542962048472a147011c1ff50a1888e152a0d1c0a901cd06760d1819ca13f0fbc232509da0ca11c284dc0eb08e9426623b90650e6d423e26285fb107e15c2408c55707ce204426248758ee221d2846c19b005141ce37c856ea0bf07040ed5055817200a2827c5cb0801410e2228480a02718ec23b40e99f1e03a417b5009833605727fcc5e504713f667d886569f9f014c2e782209f97110c2384fc380a210027dec44509053ede31c83cb0e713b9e2e383fc99b3002c3bf4c838f5e3f9406749b1881610d2271c4e31361294e02f80650905222e021804709a92216032850891070fe4422419d833a00a2440c5fd20a921fe1ee8fca90e716ec804486d8b7e294a117c1f9045d21ae2bb8fb690cb1b2c773485b8eb6336242bc5771f7908462e18210845b07e411646318b7618c2425c2411f850c260fe8308908f0914641480383f63f6239ac2031ff115fe0fb8fce844f07e4113430b83fa0c2a186c1fd061908ae0fc822a84b307ec12c425583f6)))) (q (q (ReplayFast.packedGroup 6 0x8d2510c5730aee03bc0798a20966b2d545a182891669309634d85ac97d7187c2d64ba3974609cc5f54c1180ba3ff2423c1f9108d1906320830c98170c3c1ed4c0982864452602c50109de06e2601c59904c52fce29e853b0aea15dc8f583a297cb454c2fa4be18026039a5eec59104392f562e48bcd809608725ddc36f176f177c1194b9b8d260c325c8c24916ff09f45114b758b922dc23bec77d01912dc6022821c96ab0a2c5aa4b6796ce1eba5b6c45713652d9e3bb807c96bb02045adc7770f5d2d561468baa96a313044f94a6988b229a2597c997164b07b44eb48cb919607a445e4a95952a2c5658a89d703d6257a58ac1e503d22602588c5df04712c360f48aea952b15dc545ca19132e07c44b34a89942e0f9c50847f995161fe2503c1c70ffd27fe031823882330ef408c495d936e24fe53e885783d228123fcc57715d228740f489da82331fe408c85750aee0cec1ed853d0a760e8a3fcc119162214ec296834d06f21cac574833f93b607c44c2411986f6257408c82db127e2f4c58882650aea15dc42b823b07b60c7c29e853b07460edc19f833d0ff22f945bf8fd10b8200ec10a485792ba046449f8b9b0aea15dc1ed8b2510ad24fe49f82330462177c03189ff176e093458649ff8492091c90b493f86de409208cc95d0a7a14ec2ba857702320dec1ed8c0516ea0e8c19d8bdd181647fc9144119962225742b9853b0aea15dc29681190cb219fc34082f90e52488481285770ae6043c29e853b14e627fc49f83a316da2d7419d823f16b527fe61e8c390afa2ba249fd22d140d04662b9857715120be4087811916e227fc61d922d204a489c49f49ff82322a2454a868318aa25742ba857707b627fc1b7828f17c208fc5dd4a958aee15cc54482f9021e04645b88b11133a2a544ff829316a248344ed4a95a45630ea549caf10c7e2b6a08cc57715120be4588857515260a4c910852d0a7a15dc2b9810f0a7604641d19025067e1cac503837f05aa2cbc5b5813123c504662b984fd09fe14042778b6718722d14237811912952a4e29e853b16a92a268fa853b0a5a1ca458a8b110ae615d45c88a95152618dc5444b918aea2bc431c8aec962b15d42bb9221185e2c4429e853b0a5a0e8c1d2833f067a0a4c5c8872b16a207344ed4a738bca08ca503c5750aee2a5450383cd14e52c4658a8b1096ab488c1d24b1196aa2f545b28c0324462c425b0c06904612c464ae853d0a760e8c1d2825d067613a48f98b108d1b17943464b25856e48a258ad22316ea2c545b0895d09d202c48f98b1123b62c94372921a964b090412186ef16492c565b0922316aa25745f98b7509d202c45e691f3162a09143778c0897e72d546084b11962208ec1208b0c96232c441238b9a96c32d545ea922316c22d9c5ba9229056e48048ef8b5c96eb14f429d83a496ab2f542b9857716aa0be40878b650e2a1c4c5ba86e516ed2d565ea8bf30ae615d432c870d0ebe0c0c5458b7718be30dc09f8b550396309431f863913d930962b9857513de18ec4fd4a8b8e1a3094545857524393096386874f15152fce38685750ebe0c0c9128b77186e04fc5aa81cb136d2f565f99223245e2f543868575184a0be43af9225187930962b98577140a29e4078893c97e7488c9178c2517aa15cc2ba923317e60b3461d86590d02479a919cc2504ca0c7c27e84ff0a0213bc1478293175e2d142de8713006e30f410a91f50d021ec432f8c3918761dbc22b92318c1e18ba917d223245748ac916c577245a0f3c1e59025141948b62ba8577143e15cc2ba80f515b948ae91192298aea15dc8128a83244f28141e68a7097ab488c29e853b074a488c07592272402477c9148bd5057a2f32914c2cf05723012913c37f14fa26dc0f88974a44b15d490f50258a7a14ec81252238aea15dc910c37b07b5487e53e875115052f4e5d58c0304762f4a90ec75515d5486e38a8be4a40f177c903521980c608d290bc2330462177c0318b24a42b018c1185213a2520bd2908c0632263177c11a4c33a26230cc3888c36a3b7476c61b8711069a30ca8edc34d22631c4c8984c118e2630425eec2a523b6477c9089213173609245ee5213848608ec5db52119746302411f8bcc933b14ec2968728932715cc2bb8993133a03d44d1520f825e0bda906c1cb185d482e81391e8a403482c8ffd1ff057e48028ffd1ff1809482e5b88c3b057a302a904c511157d031613780c4a40f08d400e85aca40b07a44fe5203838e0312900c2d505a22d842748bcca3ff0b0415d8b6709d22f528fec5e5046947ee16480a704b147e60f98a18a3ef10842fb51f58a7615d4296875f0d7a1caa8f9c5730aee017c08951f18c2609628f7c66b23db174c2fb51eb86de0f6a8f4c05d05a6290a8f3c713187927fe2ba857713fe0f6a8f2c06300512a2e2ba8aef15da1d445734a438bae08aa504caeb03d2277249fc5730aea15dc5048a8b01e224fa520ca451486123452051e3923224bc0f28924a3c307a451c51df8ae615d48eec6190bca19728edc5730aea18642ec865c93ff14f429d830f074d25962fb883b0f7125761bf896513fe25744d349658aee25944c949ff83ca476a4b2c57713fe07c44b251db83d225b24aec1eb12b9476638a89aaa3af27f40f4899ea3ab17947cc44e98ae615dc1b0c0b100d2044a1afc36109d2) (ReplayFast.packedGroup 6 0x16c422c9327883e0fa2401c2771005019e033806b0a1206d428c8a50a5e304549788ac1095e2b9a30ec61d04c54c96540875514fd4c8e559875515694c8655b875315654c7e303860120894c763048684a6372b8c3a88ae4a6332b143a88ac691071afc28c8882a473123c91c51358a1644d218cc6d70631155e2868556917f04f445f512f8a3e44ba910c1bd244115ee514857aa2fb12dc8be50d18e9e434298bc5650e4522063ae888090ff00e443f51a98ea646a284ac48b212945760cd915ca1a71474869487383f621ca98ac6bb09a54c4e1a093118d2a1b223e6c9550ea625423d0c7cd0f414c3e300840d08694c361428d36a6171c044115309897a12ec18e53078eb62032550caa50ea62a82982d30515e21d5457753058ea61d4457653038ea22612980c411090549262229248a5bf289c07a8a34a58b4b7c9628ac2a5bf12ac96f52ff8a3240da97bc60908711a8e28592f68d3f1a7c3518766a5fb18142ff85aca5f7112405c52f9841239ba888c4b922214bde34e9134a5e34bc44a384b115854bd62f18656a5e7394c13c8d42a5e312b42558950a5df154c590480b8f1e202a976c63b1e694bae2228484a4fb12dc2b98445237a49f2838c57320e113561fd84d4a5d310442f552e78a0601c2972c80710a14b8e22290f4a4fb0fe493e505b8b5a3ee482d52e18ace119a962c4ab2589341e6838e89047a3b6243ac2e310e94b7e24c8abca5bb07a445c505789f6065c82b52db8822142296cc3ad22f14b5e1d583c122f2138a866c637219a3f2a96ac051086d494e2a89252a483129492052d394ca4072968c63713a54b3e37d87591fad4b360b284c6a59740b426d85171fe51b5636a8744a59311148a552c78956129455d52c589262b62961c04f031131560288c5487731cb41dc485f862e217a960c8010f71413e26a904f20594afe2b380db149d4af60278218838705cc0e152bb8a3e05ec02a52b9908619ea102c20504060e7a95bce2d20214ad656f81e913a94ace17c82aca56307a456052af8ae611141fc91bd1f72152c956d14b11c9499e05d9266a55707a44e852a994ba00a2840c1910792420243ac0f50c7621d2953c04903054a9617c84e2a5470f3c53a52a183d2273a94fc19103a94a7624f8abea0271024809529b87f6118a94cc3ef08c548ce02f80288387070c9194bdd809602b414b8bdd04c54a5e06492959fce18ba445c5b704291616186858504290426034810880ab0fdc445909d22ca0152872c48b21c94a4e06d8464a5230fbc28b83b5011610da947c3ef08714a3606d814ea517401c153528991ca152a943c0a9029d21d633d887508ed4a160ac83a8a5070574014526785f2499a7a1c40b24451b167a18e1b064e3a0235bc6c50d6e16b2940cff3054949fe30e844ea4fb3ee42a5527b9eaa11646c0527986d614221dac3e1076949de3bb808098170e9c60583a4a4eb123c07a9238a17f123c07a81d5217e48e2939d063106149c6025924aa4df08e420885e5091149b60549268a4d7064c014526980be0422933c095029d2e5e5e38b97064e308a86bc05321ad499671683fca4c70d2c930c04f043d497e118823300da1eca92ec1ff04060a8a19ec159067a0c7292dc05f012d49662e6829d1799038e14980e2a4af172c0269010a4ab1b6c3a444ef89de152a929c443091a18fc928d1ad0e71438e246917681c702b407140fd81fa438a927c25d074949368038438a497173410f524988261222923c6fb0e5149162b9840b1a01205e40b845aa48710342f54f139ebe09dc7895241891a2b6291fc6f91121476e20591daa47b018c04c523b911606e291cc63b223148de1f084b90a1148d606880d70051297628d817514b948ce189815ca45f13b427d81b8a30f461c13f82731ded48b66ba84c11a493bce14282791de505760c9815ca4573c7c1448e5aa453086c2e68722a44f340c7b9824b1d01489678f8f27098237fa661c4f11985488e21e84371183171c80848bf80be010404c4087917e23040144085810a000404350658e72419488c512f832e02340dc45578aae44ba903c201240d46be3a991ae9023143440851c984d647227dbc6cb1f6d48860cd81daa04b153c8124c558b9631528d1c0ad2345456e0228218a19f0684867506d87a641b2864c50f2191411e2ba9046842307dc1084631807218c23a3c31514c91b6624384850826456a36ac6d90daa411480e87469a0312dc680447189261024238447d8a9602cc23e4ead838215dc38085670a9538ee22191c4996b1af43924cad996a32b4122824b1c7506ae0d585089a1f3ccc3338f7e998315243944cb59a1e3b8411e8e90909732d4756884b1c72091c660521d864233a290dc1e91141485e00a802323fe039a906c20705124632900c3970a9547fe1ef83e3031547ce1ef83e1012a147c21b510f87c60f848874ead996a337c72f823d1d5944961ef83e12249479e8f3875323e616b28fac51909a947ce48791f30aea12e436783e10a4214240ca88caa3e722c40f888bca3cf24042d651e391e20f9c47c51db81fa113424151158eb6436a812c50b0ae13ff631a85ed0d0d31562688402987b02c488d4c3b802e037a61cca3f13fa0f3451744a3929e2b342518ac0952b0dfc54a4c2f95ce286c0f489d896ab003400781129687177c2e4821d001a)) (q (ReplayFast.packedGroup 6 0x159c8385419893218dc9c754178796494aa0ac1db0a8e40f2a09c43d08720fcc1da54118a8e1182a07c0eb14dd50363658738a683409c8e950958d960f2c84a513da2ca44f2807d00f2681450e25e914287430e841d446958ace196a1a1c6950685502e299861ea8130d4c8c85407831e21927c6c0a91f193c2e0198f0aa21b14342634f918d9e3e448868744a80b3aa46db82c51ddd500e2ba8a7324be50062a090daa7ff0dbc53953fd80a20ffa93ec56324f91c9e8df86bb0aca38b43934793a3221c920d4c79303514fae31f93e090174fac551439b809a0e6a400c5c721951e2633285d708de03e432188010f1105b626085bb02a605b4315880aa7f7146c4224847848a211a4b2c13f05f5211e2ea841f006616ec98688470c522592178c03d05e14fe603081af012d2e6e0a98b9a899f02a426753f78dea1b4c366831c931f1164260898e9f2f130401e81530d260cac7cb53f59fca03229f9c3f520914f869f08556a2cf014c8b353f1a11a14229f7c409092e11da9f6c81d103e17ec8258a63098d426631f9098a71f4e3c81247f38d9e1fca9f5c75115494fa636590b2a7cf1f444124c0d98021c54606535380be01049a95273888649ca859d1b90c7e20f440d8ffb216611c29f2c56722114f8e2b286bb0e454f86415881b21c9430636790c0a7bf07042a552cd8ab64b329eec6cf21894f6e36192fea7b3005c07053d78c7e1cea9eac54903b54f4e2b2854aa7a3185c22753978b1e176436486f4a533147440452918aa212349cb4177a79e151c29a8a552532429c0ab933901a64a440bb53cf8a8e14d41f980d908c54f3628e843c86ab17341aa839f22c20d0434a900723e94c9e2e683549e1716d4993479d83821c1c1eb83a48b0f26447ee879d0b0e08b26e4cf031d8e0b146df4dc79b8e38dc1228d069b8f081c1258d06990f321c6e44dc59b9a371c20f8c8a990f321c20f8dc499a33c2c20f8cd0a797107c74153c98eba44229e3d3910d094f167b38f07058e3b329e1c94f0ea225529e0c2e126a14efe171863b05ad099e13382a309c54ef605580e0a777006c010810ca77306540ed40b381660432063c41f018d4ede0cb8884a76b08e40d787b2a76709e472052f58a123ec497a50578326415a2edc5db226e3efc9d8c5190805101630586d308094ebe9d786650cc23d6a9d7cf5d0cde3d829d6c13f03b54eae9d5827f04e63bba9d5ce5704da39129d4c67f27214e9e0df81daa49f00a4472924ea49b1824926884aa74b022404a81af21fd4e860d893a0a7470a6c8ad53a18086050492d420fa4be0dcc107539f8b7a0a2c8e6539d8576190a9cdc81b1ff63f2c2728732a733010c0c44f4988123d229cbc63f088646b48e3533d8eba4cf29cad0a10b594e4e0378234a723216c3819114a71f11d441e538d9cf609cc78351098e020f0439447dd87ba4422320c7dd0459160e2c185890c8208529c5c73f0cb12fae25c84bb0a7e15045f5474fa60a2b9c575874f15d14e262e38402a70f18448fd487b88a610741f446ab89820bc443d86aa8967199423784b2a70b13d41b98e6a8b0b1f0c7e887e10b094e0e144857ea417200432151f985360d1410d4fd3814a3cfe308825a9cd717a411c806d0a1139967e982148427482c1094e0fa0be0f6a592c0df0156076a497c92f1c1e2c944924e0f83ce07a44a7492f932e47e44974e0b802e003c04c4de19bc23cfc705832f0642383a70bc1c7039234da6f0cde11c2e39e41958e649c2f0c8c1988e6a9bc337546eb83251bc1382e79f8e0b0652385a79fc333065a0c9c79f5381802e003c04b518da31a0a3413b8d30a6ff199c918537d8afa253a9bdc6652461384e9bd803b007e384a9bdcdd7007a39c29bcc14300823f02219c1b7086602729bbc5c1066600ec1094b5b80662d6c04053758f721f24115800504b14dce2a481e2a6e3147c1da8029011a10da939c55724e611ca930c10324c14dbe02f9154a6db065c07f81daa14f025428f856307de295495d843702ea0ed406990a6a6d726040f9891890fb25040f98a9e82db054c260869302da21f4356480b82da202c1f6416b82a605aa9b4c23d048e3aca9b3ca0b128207b454f5365a6ca4d9c6f183231cd94d9e19683211c214d9673d8e19064e3d029b1ccf9083e3d621a1c3431a0944be0068019031244ba866c48f21994d8605882a896b72d6c1084af78abe158457b47798b6a107c042877907d14d7e15482189a073cac7688243048208ec7b98d031d024d76022935b8b92087a9acc4bd096e062291dc51b02f648ea9abc0d9029d49860ca8a5f03b605340de906a86ab0d5493053558b621754210866f0bed4c362da884707d2201c3da51a7a61a469a83ac51b20e9015628b8054a6a704f40548097005249a40de815c98434c24610447590363fec23a5351844a0b5a9a7c64d0df644529a6c017046947d68fa86c8a6970d349255349849247329a3c05d057208aa9a2c1cd13654c36144828b04fe35b28d3d30d1a660a348d3530d85064c329a1c4c106662a9a9a0c7b321fd4cfe3658364a67b0f0c65a533b8aca1bec391533982ae060299bc4b709761b2299ac19520bd11d623b847509ca42ca999c50503b54cc63838742a65f184c1658256a65b271454f81e914154cae008800d063a166c11c487f8b76116443f5329805a) (q (ReplayFast.packedGroup 6 0x2fd42288ee6a6ef0de4897536b810a0c0c5f445f996262fe4a208bf917ee17e4589803104964d9c3d8883b0b6e04845af866f26aa17dc5e485d11f3117e6589803104964d9c3d8883b0f5e1ddc2db8bf70842020402c805b16be2f247cc91d50ba22fec33485f6810b2c4c5fb8031048e4d9c3d8883b010a17e45fc408596262fdc018824726ce1ebc3bb903905b62ffc10384b7097a13dc27682a710f62fd42e3804d010a100c91181a501b6060c9b545f9848e19e421085f8a6cf2ffc1328f8f0b8216dc5fe86e917f13026589824b288529ae260845914d50d1e25b84bd068e4e625ffc4e317fe511c3778bf917ee19bca2594490a8613ec144828b17de2ce4a229377047e092c5e48b1312ca050c60481db06fe4d9a9bbc5c117ca4ddaa25c5d317f61a0417e5377a6ee4e7c5c08b3927370d1c9cd4bffa892511c5ff944b289a1c445fb8673289f15f4580544d8d3a13b427c8bff0dea28a430187110cfe241c5f5544ba8921a742a0852f0e4549b620f926ca8932ff4271828917de511c1458b3906924e6c2a184fb28924dac497804121f6076a9b5cb13170213ec27681b9034e4dac4af54498a8613ec27693ad028606e42ce544797d209fc2715445863e0ccc9cd8b80a8871bbc5fc544188422fdaa1fc4c117f9021625b804d271210645fb813901094e6e024935887ff14fc25b852f08ce0ffa9c2c1db125d48ce02084b9097a02a49195383851209dc5ce44ef89da13ba413c121104d1e2608e8788a583158c233482788a6209a321c5d723d24b043215361a6c2356413b8d6ca6c30a3413c8eee9a630a14136827f1a614d262c785910ca93e267758f89048a34526c9d3491b26115c7bb447b8ae613dc23d854aa693114c22c8d9884af184c1638256a63b1b4c36783daa4030e64900530d805a04b4040478980ba1e22413c87b083a3f8441384b28f130b4c0518788a5df36141458e769f8b1b5c7e252cd82b2060a0f7c981129e07bc4eb522da45a35ba959c42908c1441e0e09106a4ff440c86e4a07806a281a936c03326191de601987789f2f02a49b04939807e24e2393c75d0e4d16fe2df8f9690f716ec43d525384fa4d22928c75d263921ce13c887287db170c1f6523784da2efa5cdc32b1735486e09e926ca41b143c9665163865a4e0a178c5bf05e12bde2aa8af6a24b01149a5510f853a2f52882c0b724fd187605b861c9107158c44150e3a21e009a80ac2df09c53f2e7cc859902dd15ee013857a90e718444394eab81b64aca71dc75125dd0fb601f83ec908719ec4219024962b06548d58fb49517010487d43198e120c624adc611014a20147ee825a9273170c8828210926f018c8fe4905809e0d2c10c48f98b7a3e3a137c8f504de4e7a47ac03708ae047406448f191e207d40f789f491e3256c0f8892a91db22ac2b4927f1159237e1fb83f30ad12376193832b1d3113562b184d491af235c46e8e5d04863a2246ec23f04763cca46bced91d56092471b46ab8b7e1aaa456c5770a9613ec0ee48ab8406003c01180b103bd20b62de91d2902b147c04981b88b5724e449a8751126d169e0e390148b3b2c54545456d8a1620b22a8c5652221149681f850720c1009e48088cb004e458c48740878a0e4e12013c72f004e021c46588f111ea14942a8863f11b515462d385ab0b2a168c2ce91e707be50f448291bf224a22f447690e510362052292c48d0aa2110c47c88d70d96494436588f9115a12342a8856d0c6e22ac289818f0ae2224441e8525106e102446f48ab915a2374288848d0aa215c441e881b1c7603ac99a88aa91bb22ac8f988dc91af22b47e388d691f30f1c456848d0aa2453c84388ab01d6144c2b8883d103611d471d863711bf237c46e48ad891a154431f88a30df23f2c92990b3078e0f2c8a780eb08ea4e3c41e88f921c614742899237210e22b27e5c48d0aa2137c272857121aa3f2a8d7c0eb26693ab60758474884b01cc2f6842491d31b3c3ad93309147154422191ad27361ccc41e84df0ae1021e04388a8913f154422186f9235d009e0438027113e486c451489f804e008c00e920d113d237e89288de918f17c42124027919623d41f184b91d5a458ca1e8fc711d222f448788db0d96009c85981f1118e22c28b1c6cf26e6458c81f543d92161d4448753738d9e1d6c862520d821a4cd28f1c1f31299463611282dd1d353ea68ba90d521c93d26783826d1e51245e31d8f4892270f643fd81a126e52286249938e913f227c0f888a0922348348c648c391522404043c1f31179009e01388c30ac2156c04348f987be24448df8912804f154c01348159202124c47c854f102a20ac8ff88f911e2478c7d48556922b152439148c7a3e623b2013c5550a9e009a043c3df122e46fc48a402787be00540138023003a021c8df88c6a2231c04888543b8a321b0c26c51118aee070488852378da615dc0d09236a873150429d8508a86f14b42979136a86b02440a74cc18a6a3302a19cadd0c762a0a586cb0d143d50c60f98954a26744cc394542f85365022a16c565108917162e284048f13183c3c44351809e0d4410c542b8b66107c17853138b9a4c4aa14c28f16e1509e9a586f4a84b048c64054238d4e44d2393c72707be46fa393c5190e4d21360fc85d71099508665182411c61507e022809aa83b072c0e48d2aa837) (ReplayFast.packedGroup 6 0x29a21ddc085173a1abc0b5c085173a1efc1a58085173a1efc5f7852f0a820d343958bfd06762fb45c081c902e22fa45f7816b010a2e74141871509c616e43df831f096e16fc1dd8bf50ffa435c3b7845101b618cc49582ed135505ae0b88be917de2ce414087bf010a2e740b582a3842e138a0b5c4b7097a05ac0c18bef16722e040e6852f0f7e02145ce853f096e0d345fe82a3098227520b5c17117d22fbc59c82810f7e0c7c0428b9d09f613b40d2892d170200d40e6833b17da05ac3c787810ffe2d7c0dc803502e22fa40428b9d03fe12e425e805f005202842d3492d8f7e02141a58b9c8f7f150c2a084bb097a0e941d38367063917e620c8ff082e302145ce81710536150c2a084bb097a17e419d831d0cf30d9c1d245f9810a2e740b8829b17de0a7459c853f096e14bc5f685f906960d345c08bfd039a1c542df82a28bf302145ce817105362fbc5f685f9053a2ce429f852f200e2fd42348459153117e60428b9d06460c945c0932717f905c60428b9d1ffe2ff40b88085120a2e720b8c085173a150c2a0817117f2172482991f905e105c65c08085173a3f545fa84c102e213ec27681b909ee13b40b885ed08762c4c5fa841f096e069c4c44171810a2e742a1854102e2456c2cbc34505e30cec1d34171810a2e740b88b81008a4d2c5fe85410a7e12dc297829d05362ce45f7872b0e2a07344f984c105472fd40c3c46721ad05c602284b7097a0d2c0d88186810b05c45c08b5b010905c61518bf90b6e02145ff82070a8612e425e84fb007605c45af81db05e22fa41538249024601049b387a70f62264441d8213179208040318029246a382c496841903a647bc5f893ff17f50bc62a184fb02e2076c042853f097212f4178830302862ce405c81c70b3a22e483542f180760a8c5fc85b70cbe0bc45e4823f0baa2f949b342f1810a48541b785430a820da41d442138baa4d1a0b8c17117ea0a8c5fc80850a7e13dc29784ed17ee10d420d821300822ce423181c708aa277a109c20717fe02142cb805f013105c61038bff010a05c45fe859700760a8c5fc85b704ca12dc02385cb20222fdc2288213042a0c7c196933707822fba109c085008e1ebc3d88fe51076084c10089571791084e04282130cf105c60428bff040e05c41788597828204f415342f182e22ffc132803b05462fe42db8333042a1ebc81c8b5f0bf2165c5fa82f108362fda2cbc08517fe150c29f84b9097a011c2cb8bc90402018c91a90548bf305c408a8bff04ca00ec1518bf90b6e0ccc10a87af1fca02140a18b390146480a0b8cbff04ca00ec1518bf90b6e0ccc10a87b110761e9c4c8817117ea27942fc87bf179119e60428bff04ca12e425e805f246600a459c80a10191165e1518bf90baa08fc04280470f6220ec3d3899117fe081c25b8be9268e2d7c2cb8403083224cc33c8bf68b2f165c91982a68f7f0a8c5fc85d5047e255c5af934717d20c0c32f87be92af021402382a317f2017c04c8419126619bc5fb45f9810a08045fb8957024a17e24abc4b9097a0214023820100c600a40508bff04ca0a8c5fc85b7042a1ebc7f284b701922ce406a90110b1e255a4f2c085008e0a8c5fc84b708a2428c80884190b1e165c5fb866f08ae2ce49198b5f024a24cc5e48957810a018c11c809706f22502499c5b7047e17542fb417197fe099401d82a317f216dc19982150f5e40e43d6878f010a13043b482f10832114425b817112990a8e0428bff04ca12dc8dd8bf5007e170c151893317021ba45fe84c1129a0ccc10a87af20723f7c3b482f108a210640b8c09d1c1606940b880bf22822ce2499c2a3010a12dc8dd8bf50b8600fc5ff8265097a06c40218187013a0c7c20c821517ee1ebc81c845307d10a8e04284b723762fd42e1803f17fe0994103811512ae2ce45ad8b8112662fbc151832d028208545af8bf70f5e028c22a93f492672fdc042895716b62e0459c84b723762fd40e3853f0a5e1154231893313ca0d24a1f4b5b896e12f40d880430305255e0428bff0286036c4ab8bf693e313043b482f1093e27c24abc085096e46ec5fa85c3007e2ffc1328207054a114c1a38b8112660c7c1a4821517fa1ebc81c87689267021425b91bb17ea1ba49a18bfc8bf32d7c109d23302622ce2042c53f09ee14bc2768b130bf22fdc9dd8b5f0242084c04285c708c22fd421b8453083a255a042c5f9162624cc11e8bc90bbe0804109808517d24dac33f8bea9267084c5fb8b1327762d7c090805909ee14fc241803126ce24cc49a87af092649da109cbf716264eec5af812100b200c4109841916b62d749b34b5b8bf213b427b8213086e171c5ff808517d20be429f93bb09062c4c2a084bb09f208f46048bc91776481c3a286590c3d084e5ff808517d20be45fb8b1327762d7c090805909ee14fc24185f9006209942a084f90dde084c5fa841d16b608f45e48bbb0e8a19644138bfa842717e43748bfd0b824eec5af8b13006212dc2e3938920b2182c0288bc90bb22e0411e8bfb0666084a9ddcbf70bf202145f48b1300620e3c5e4823d00b64d9c3d787772776045409f807d0102069c20c841d17022fd402883fea7772c4c2fc808517d20e3c5e4823d00624d9c3d8876f0f5e40e45fb8bff04ca150429f84bb097212dc27b83030cfe2fec240861f0b7a21ec9bd93bb25fa))))) (q (q (q (ReplayFast.packedGroup 6 0x46c16083470fb2199c17a43478236028c01a8fe5068e2ec41dc828501910ee622a8bb2868f1e1c160811b014612dc8dd8b0b00b203e42378bb284d707f4135837b242909ae1358249048e2c8a135cb0b049a2ed20fec3b924320f441358085069a07f458c8b29052a0a147ea8347163907f61e8834d05de09341a28035017630c4615833b071e18cc6098b63184e07f40a980a300b20f742608761100a18c21e8c26b010a0ee4177821707a20d340e683ab04061504297872b269a12e45938b290e2a3e644e082c1160d12e625c84bd008a47921e8c24d069a0734140803501760f4462b833b071e18cc60e8b73188a07f40a980a300b21ffc1ee8cd887a314bc2a083ab0e56073405d83d1071e18cc0e684b70676162460b871516a116260958073039a00d416d80bb096e07f40a98589098205144a6458985022da438a80a300b21ffc4628cd887a30b6c62986670e2a1a244fc43b985de085c2e885df07720934629833b069a0d1460d8c57185607f43498281039a30ac62b85410a5e1cac333860f0e2a16e431688c520310ee62ef82ef042e150429783b9164e2c8c2df83ab0502073419d834d162e2ca40fe86930e561c5446283d0877309ac042858f008a087425c84bd0406018c12e802885df085c135808504060c7c2a084b9097a14bc5c782ef040e0ee42ef8b8d049a1e04584834d068a2e14022806317262e1c0fe869300520a04058872b16ae1c5416088e107a10ee618f826b010a0bbc10184bb09724864584824d171a0d142e48b870b5a0a04185c25f09c50bbe25b85b316f209f41248247171a2c241c791bb16ae2e24051811b0b8608543d78fe50616032210bc21707722de4177823b048e2df449b8b0885df09ac04282170b660ee45bc827d0b4e2d5c18f820d0f5a1ea418b87d505de2df42c483bd202e2e1a1dcc3b90b4f085c135808505b6169c61e4585847616121dcc3b9042e0a0416d80bb0bf1084e12182128bf30eac2e0c2ad09c50bbe15c82ee87730ee410b82db0b4f02ec1de82ac8773085c1358085077216245cc827d09c516262f2934d22350ee610b85b304d6021405d853f096e14bc1dc823b0482090c5d48bb516160d248dd8bbd050a16221dcc61904060ee42d38b7f1751169e05d853f097612e425b852f06922dfc5de8bb50bb216b414285c70b1311a45358bb087730c7c2ea83b906720d242c48b9116b116262c485d5268e1ed43d487df24a6169c5d243b997522d8c13e820d204e4d1a10bc26b010a186410185c106760d341a2878f27fe0ee46098c31170e30ac5e881fd02a600d412185d5042e2d8c05182b900ba4d1c3da88cd0ec9085e01a82030c32170461584b9096e12f40588c3d042e00a45cd805700be1f8c2df90390eee04aca1580810bf2309a1dcc52f068a0d341358085040618642e085410f7e0ee45c68b9304861cac38a81cb13550ee61a2834d0676073410186190b8202ec18f85410a7e14bc39583b918ae090c2338c4d08ae26821dcc1cd0772306c12191d887730a041dc47bf85021e3c9ff834d06760c7c5f18b7d179e0ee60e68b9b0e2a0ee23c7c3450676150c2a083a28b8312ec25c85d90b9216b2185c459171109ae1358339061516ce01b803516f116262db85b317790eee2d8862e86171624135c30b04d6094c16d8b850776304c0e68c19017614fc29782a908ce2db21ddc03504d602941dd831f068a0d245d28c1d0b8208523c0c33b16f11d8e1b78b608b13094c16d80bb0676099a185c30b0a860eac2a08253060e0e9a1ddc3bb0f5d16161218bb4861709ac0528585061616241a2834d170e2f4461882af1736407c12a458997322ea45bc82af069209545de87c30b071f845cd430b84d6029418f8207006e160c0a9830a8b0b162413580a5063e0c2c01a81530b0616145d487c306921f842d3cb9b177916165df8b5923aa05ac5dc45838b06161412d430b84d6029418f8b8716f20d2401b8b930b8208543d38fdd061605ac5c745898b120d145c3458984d6029401a85a702a600d413580a5063e0c342c4825b07761f1a2dfc34516310c2e7ee872d04b609545df8589055e0c2c186835902a62d5c8708b7c8b4f1f8c1ddcfe50b4d0d4e5e88be306a62e621a3c0bb0a5e0f9429f8469096e29ac58442a19fea03220b5c2b523e102160428b9d02d616fc150834526b90a860428b9d0b7e05ac0b88be90a7e12ec25b84bd0a5e2fe41508bf507762ce48928bfd068e0d145c084c108d211645248aa704860cac5e48bed06d20c72150c085173a05ac2e7878105421d8a3bcc53f0a5e119a2dfc16b02e22fa40428b9d16260d142df81a50f1e2fe412683bb167204ac3bc900717e91de622c87788f1f02145ce816b068a2c4c0b88be90a7e12dc29785c90dd24d6c5fe900b200e498c0068b3917ea11a45c0845909822924553824106562f245f68369162116fe0428b9d02d60d14589817117d214fc25b852f0b7e1724374935b17fa402c829900724c600ac59c826517ea11a45c0812b08b213044c78769154e203c0b18785019d16fe589817117d22fe412683bb167216fc13285b10ce21e045fa841f2652116481c886110aa16042fb4781810a2e74319c53f096e14bc0c345bf97f20eec0428b9d02d60d1458984f709da3f3c5fa843b083e2fd459c817117d214fc2978469050a) (ReplayFast.packedGroup 6 0x255e81188cc9267459410c41c584c618740e2854a84df0a2c137415782ae0efc0c4492d925a391c13c8d38925b0a2c1398d5e92573e543c648cd8a3a1b3c3ad89728e973eac2ab445587ae441a1a0c34124950ff6330923084e316ec01c83e8841b19848574187816204320b8c04707fd020e3a586810e8900ae284853f096e14bc09f817108aa00ac04181871665020e10688cd027e050458180511662069c13883fd071e020c11e8b3687fb2c0c5a5843d169a19bc210898c810700c425b838f0b8e2cdc1fe805b0832020c3b987a9105a25bc314896a919b04fc0a0853f0a5e119c4b0420d827e05045818031034a06e402883ff083210f41c78b3700b608f404187730f520bf425b84bd04ca083418f818880571424138802a8ef30dfc0c44271827e1de2064c5b704963e3a015c4550a1204fc0a0896100a206e40158141019209c40d381c712bd09c622b8b8a8193115c58f402b8a1204fc22a814112c201440dc84b721ae05c401589d1125624b41388084805704fc0a0896100a206e40158115019223343bf80cf125b150c2ce81c7039607741c28b869257071c5bc48cd819204fc0a0896100a206e401584b721ae04547e8877512ae24cc1fe858f0b8e3e64495892d119924ce25b90d7083210f41c7892b00b624b4499495796162c248b181c716320a444d940c9827e05044b0802b022a021405280c90ef63f744ab4961896e488c1ff49579fa60212499cb79034e01fa466cbb3087a2ed421088cc925b016c11e80811f1e10642d783fc8c27184c163825892572c3c5be81a7038e2582470c57d15e911560a0850908aa2c7c61f817111c204fc29f852f08c610dc4958abb083e31245678141163e0e3c5ec8c3f007204fc29f852f08c610dc49989571896198c377892c92af016c08a85d9212e2ecc11e828b273e1ebc7f28777019e01f60f8807c92670e3c5ec8141163e24cc2ec9097176608f452549338a7e12046258af30c762a12495c50902e209f447048eda542284222ac50902e2238409f853f0a5e118c0a08437119a115413e8141163a1084620813f0a7e14bc2318acf0ce61bbc6234455828204fc29f852f08c6115420e841b16462b3c0a086730dde2caa470c13f0a7e14bc2318141086e2d2c5818b49083a233655d8ac1094a2b0a0b8c5090a5e04fc0a0853f119a10dc231817116962c0c5a48453125505c6a1c8509119a050421b813f0a7e14bc23182f911c21d3427181710afa09f456641718a5e05042a1853f096e0a3413c828b185205c45d98351281230f40dc872309020e14476859c91c309f4496868311c230fc58f8c49083e2aea470c8e1163a31042108aba925b09f46238b2b189e24ae20e8aba91c32aec20e841b1645233628482f91faa04fc95288e1010a09e446648e1896e04fc29f852f08ce0be40a0816f0b220ff4304843c919b2ccc13984e2918b15d42b98658901f1ac434d47ff9b3219bc6cf47e3827e45523efd32514f91f66101839318491efe2b190708f6b146428447ad88061e3e2b18a4e8f0319fc181476d8a3a10da3b3c67f027e0c0a3b2c7290ace03823b0c26d023e0acc91b912905e51c168b58cf88e070a949d584e28cd733dc3888cf88c631c0c382901d22ad17e606d84668ba307a450642ef85de32e22dfc62515cd058e0b4816312fd16ce00790ac8b4f06549b6893a84cf4d7c133416782ce27522c4c1e91439161600880988aff0df42ce42ef85de3b1a25cd06b03710f46027935a87870b141668ec887733aa41698f2486a7335c1a4c2451e450bbe1258e3084d72f9c5e1823d1655085e2de8e650c5d07f618f81fd04d616cc14282ef041a1ea43ea920f042e199c33b8c4a868f04ac06743458d1628ea177c26b042e0bbc5da828503fa2ee433585d30b62183c3b68851109218bc22b8bb285df09ac5bc81c705b609ac142821705de16cc0fe8bb90c1e199c1a28bc309c60f0c1a48bbd0e2226aa1a2c6e3177a2ecc2dc813308ae4a5406742ef81761702135c345017614bc29f863308d207f41358b87184e11640e389a084d702ec319826b04fb115c22c8c3e84d702ec297853f0c6611a40fe81cb134107f614281fd048208ec10b82db017614fc25b852f04fa2de42c28bb9161646ec2348bb10b761164135885d1fc21da45de8349055a4d145d4427d84fa0a140fe821706760d3405d852f0a7e18cc234854107561cac0fc82ef171e2e245c28b930bae183c1ee85bb04d61a4c80c42ef839a0bbc62d8c45057611644dc42ef83f21c542dc88c513ce11646218c170bae199c3078693203509f60fe81f9042e02ec1a28b87185a0cec1a6860f0bae18cc6098c31184e1a4c2dc84c107ba1d9c81c863083fb07f413e82ef05020d145e842ef84fa02ec29f84b70a5e061c0fe827d040e2df401a821717be2f5c2dd845904d621744308fe11fca1da41a981cd025e033a13ec1fd096e2e6413e8249048e2f6c58791bb17ae0bbc22a8bd885df0c7c5cc8b7d006a170c10a87af20721da43748be284d7199c30784590c5d07f610b831f096e0bbc01a81fd04d60e3c1428347048e0ee48dd857f07a21ebc5b78c431fca028c08d845901910f4625b91bb063e16f42bf86670c1e1ebc3d88fe50ede18bc22c8a0716d10ee618f8b27160e046c160857f0cce1ea43ea82f4868f0a141c78bb916b2)) (q (ReplayFast.packedGroup 6 0x23d614588f4810f13ec0434b8d848a4d524c4c7071ab10a6614c8b8c819300c4064427188b209c2384c7091311203e366880e951704f4545487b806621ea8f7c5b724a544f628d913ca3cb1924322864d004e16b28f1d0dd0c8a19249a78027197d176e2c785daa3c32d549e347f38eb61fca82bc50120ad23d605188f49f5314447d44dc780e6371a106c5d30419385670a81c71b0547661da843c89ab05fc26a4c258c7e3092852d0090911112e323825f089529562248a5507de05d49b844b988864292244c19514be12e21f0c3e107c612228cfc6bb0aca1d748c0c7010e45458e081905f1792457280ec75b0d9e4524359901d11d125ae97f896aa2af1aec3ab933aa293146435f86030de9429624590a4a28b182480f513d82f61352894c40b0ed9441e31f8cac9f5707042bb8faa99b318fc66c51018c9a44527d5c6d31f55437e035847f030d430e3d990b5896e220c2b18fb9272942be92293f31361428636890491f724282856c5e30a11428e838870b1f72412496d43f787ee136283fd03706963aaa54ec19514be15dc0e087011e864db42a58a9d089d41562b286bb21bd41060ba815c9223244427150278e024f8a3fdc7070ff60e02811c609251d3eb606d80fb089209747d646a38bf61a8c4104a018c122804281901f812a4f3280dc2f91d564a4c34486091fe14066204848b24e5228631f88a0a02f18244d8500b9eb639cc11f8ec49fbf18243474fdb8c123ef628e89b09f5729bc05985089e87040c99a42d7844a219416b818d01d6417a795c46508ce0fc485a4f1b8a121ecc9c94ef78b8e182a4b0c0950dde2582778c2251dd13bbe1e087249d6719347d248118812122c4084ea58db61c1c1ea80829ccb098c007821c9abb357481f4e599b6e410477743b9877236da720c5310c3d37e68628d5d87ae141c0f04d5987ae07041d44d318082382c0704cd981e64f0262dc2a502ce0aa262bc019032643fa5f6c2a524e20aa21ecc3d917d9314e3ad86cf218a1672626c6731e4130ae82290da985330a43378c2a9897150c0ed4c498a6a076a623c6f50bda0942621c10325d531060818fbc8cf717c433d447b892a11ea23ec56908f930fe2108b6e88e318ec2384c2da202041c0144c2581e64fba60ec0ff00e1306e1eb914e98334f3c472444b8896187a604c51f012a3d0a57fc0431fb6026257cd28702992a3e206865c951b00349ec4a87951e2a3457c8639150d2a3e5478afe951b18fc31b8a8c96471b2ca0b43a38a8a151c1d146d58d2a38b459146318c621b525ffc533218d2ff63ae868e97f3017c9244bf183d2285a54ec5a50051298e8498fd688f311e44ea498f8ea63eda23ccacb17e207a423c8fc7142d1f2e1e0898e88f30dfc3e584790aaa2abc53d8a17153a2fe48458a6290ff3f7443f4a6395c22b8c5f78ae50796436444a8897113622243dd904b013e2c8451b822505c6298c1af8571065219bc1284479955e29ec50b91e326e62b940ca847909c642145fdcbfb05f24a4c06d838525151f2e5578a7b142e42445728bfd09c6478c23cc6cb07964cd451b80eb0206089416e8ad50c7e0b5c3e787cb20f21dc4825889910ca1cec273852708f12ff61e093e50dca263a5fdd293200e3aaa089c06b02252fe61d88ae28913122401344758c7e11d25fbc75d25c21a3c410844713c92fd6069907e97e325fc0f889d497df2b8c3aa8ae097db1d6c8604beb812a25825f4cbe91cea0a3469e4be985120a2c6c148c7a20a480228ad0c3013511ee28a807b118d02ce03584f70a9611ec05946998aee0c74984869927bd059e025935a82c7058c0b3895e97c3349c13c8df897bf33e473d824b1ec92f6e6c482791e0d2f6665f872497af0124021814697930534020814a977f261c9818980977b4c6c56f4bb9947e1d4451c4bb3a29611145b94b9d82061214243854726652e6658e917a972314d41d34b8f836e4e925c6c0ad0f192e2e1998f1a97032de45d2832b17792dfe20f8b6e96fb00c45b74b73801a005c0734b6f80b617548a24b6d89e213cc2f54b699e0a0b046d94b5f8e020e9a592c3e316492d76298853501712d6e5db8b571df23acc1618f2a96af2d5c76882b11d492d5e15782b71e112d561f083e30902009a5a8d3ab16a20a0c13b8e4096a30a249d54b4b8dd21c923c5c3130f152ce61f083e31672009a58bc0ad162d2ce62408c3d0c3a120a595c34d0f252ca65aa8144964f1a2c2ec868e964b0f842418026804300845f04b238a8a46f48494b1fa6c20a0c142826d1ab92c7600f801101cd29265248dd2962f01040734b1385723a7a588c4b727a52c3e02281448367394c1368e62835706cc9ac81aa96130064006818893f3146c57949c1938227e2583c04115162c92525cd3114952bd622291bc95e715947e7913d28592a9e2b284da950b37dc1428d2294d73bdc1428d6694d309e41368d249497292c14593b2949734cc1398d5893f327e472c4a4984da26ca503c01f0022037a4fcc2731de127ce007918093cb17f465f49c184da45224dcc5cd221526ce6fb827f1ba12346026938891670b6c13f9182914b22cc46881f3114926ae00f919e931f1c044c6c5670e551d16367874493130c5434d49738ac61464422496f93fa47844cf496b880213624b0c51f1f91118e2a3853501b2040c2318047028d) (q (ReplayFast.packedGroup 6 0x145c040805700b2016c6e18ecd071e3f243f140e3822a129c25880e3207349dc31745c59cf616f467c8031186a30dc20e845310f624e481c8bdf047a21843d78ecd26f608542ef8f67010e19fc5db823506d201bc2e2904ca54704b47af4fe9814a184470c862f006a3fa2950c1311ebd472605291c904b23b3415985df1f32370a94ac129019d4a3e2ec9096a4ef18447834fe7819e3f9c9bd40c78b62116406351799ebe1a3c2299178a2fb108420e8f6522f320047ac49ed88de27b2883c23f1ec939ae3708e6aa1f728449518ac6a1472ac453e8225147141f651c8ae705c629f2832cacd15be0f9c5605035929e2b9c1768a38a01f2bac1e68ab0981f08f4511498b80ea262a57dc04124b52bce96889dc948b090449049fb936e0b94171892093874b444e147058266049c09c870493df090c11d82411eca49dc73d498b80ee2912078c91b00f2262a077c0ef01e226ea4e1c9fb138618ec4f74a89926e3b322dfc5bf15d1292668589189367284c3128a1c8e0b370c3828d888b7f16fc5664933949209cc4d948fb9512284a443d3ad0b3920be37292fe8f33375c1458d268c47090471f42218442069431186a19f8e1672311d0350441093e1e590d884432bac1278981153e088456686a10c4628640dd888715be05a48bc87950f3204447fd882f0aae2b041be8ab103220f3436581d50e7203ac31a8fa515ae03d453e4887959a18ac574919f110d188e51c837d15621b2c8438f430c464cd2350c92f049e099411080e5159a26043508aea910f18a457346a1832a253c0618265210e3f1c82f83c714fa2ac416f86cb0d422b5c0838a3905f608c4399c2251a8d0c060ba8df08443093c575898104420c0450c870106fa2ac41e6873320ca2b9a399ca9f04ca1d744109191147208241ed8e8086c711149569070860308844c08aeb049e06541b1830106fa2ac451c86cb210e417c7a18623878e29f40758ad705ba089431f856fa0fa1ce2180ca9f15be05a4399894f017a156c2bb856704ca1c048438fc7078e29f455882df0d9615bc3118301181e35dc3488e088adf20ac41a8ffb0f362bec2b747338eba2b9c0ca90871f8e417c1e38a7d156203ac31c8fb7113241e447d462390421a74263850d1582182426fc2fb0d1d0d8e4c081950442240447e913d06c6297c6f88175005207049b64363930244f412782650a360884579819521f64c54813894f017a1d749788d8104ca0c041b14221953e26045758ae909be28641108adf0c46221c7fd90690c79088626f824f04ca0f144c08aeb227a0994441822114322a7c53e83cf06fa0f6c97c8a3889bf2bac57486f9153e24cc56f911f0c46137c286888715823fec399863525c62b5c31f8a7c926726040ca8577049e09941e28a9f120223f457584b70a36158c8be90a7110628e449982091cf61bbc37286df0382428c82f90370a12403c53e8ad7200606c4883517d930244f428d8195049e09941e28a9f129e02f4441822121f64a3c69b50fb8aee45f487d93d4a51f082451c528d82b245ea945c37d12894a1e0b48ae2a27744ec313862915a144ee576862b159d430e1be8a0c902f02f4061894886c7421c1c28a4a849f093c0f2824f09c626041be83632276205c57390c315d544ee1b18aeb233e0df457390c39562419651c8a7d0b1b1b2c7db87f521010d8e5758a9f15d218f42b0890111fa06ec0e88191079a1b2c834892f112a225c44d87971112412c3d1858d03aa1a7435380eb15be0d8c0e780bb20ca2b9c3128acd0ac64bfc0ba8467028e1124835506581760be40a5436386560d8a827c2f901b6052a127c24f034a295c50c4d0b9a1624c403d89469a1701dc03a8a30985b32a46858329000d309661286390c6e29e2612cad90c7e29fa588c8972096219247fc4b721851eee44b904b280e28e2127c24f1302138c50c863d032a2bac53e83cb0f76205c57386391f6e226483c905f01d623ee51c884f85c64d4240bca9f15be05a41e0875d26161c9470c8acd0d7244ec7ac84531ebd1eee53e81c10e0215dc48084b7233e15946f891bf0d762c44573817502f60f943e584411f6e2a745668895129e157c05f84a9102d1a966168175209d1a8631f849101e64192127c24f09c518f61be8ab08c471a9c2c6c5611641093e127837d1301093e5748a7d153e23f450c8981156224045758561079615dc0ca90d9112a07044448b210d3a1a9c56f8521096e417c127875f15ce1894566856309a64bfc44190a32142142403386f50bba105a127ca9f032a417c84285610796436444a888916421a9c56f86a10d4a1a7437c889920f2418c44b904b0f76070448088fd0cbe30945668623049e253c7a1936d01f62b5c9019095012a2b02127c19520be03ac1e588fb11fe28e4170822527820d7c31e83290b1a093c128884f00f217ca612c1c1184a2fec4a74c25920223f493e84d315ae30945605277a6ba33e2939cfd508c9494e0a181b8a48b3c741938e62a467009c0818b24862305cc1889008a463335c08b8db6a41f04fc6e1416d807a05b2901d1ab255145f6072856322f947c617c928c9eef156c2af8aca9b333ddc8768d9899cf339c0ed50aba156108a451c48d114547863ad91e09fdb175c9ce46ab807a1aaa36ccb550db135660698fec87fb16c41fe48278066209a137c0a304dd) (ReplayFast.packedGroup 6 0xdc10682139e0e0294066877b1fba0e5412a8dc3071e4f12106c0e300023d9c0408cf9021636249088ecd030e370c3c48f5e830f050402f818725c642ec04c410b9cf616f422893791e0e042c2de88bf083210c47af8f5926f600fc3b583e8810339ec2de8f6701023624109820d1d99084e01880e308a208f48e987af1fca4a52106ce7b006216f40718451071e370c08b8fe71ebd02062de8f6701c60204783820d1d9a4f1402d823d0bae4d04115420d8b7a11441c7810b9b860e543e4876f26f63d7a040c001052602046078ecc81030004149838f1b862edc1b78f5305aa26ba01ec5d9243100060408f2901c611442198f650ce23d7c34780011b120a14099803d1ece24dc7668243135100f62d883fd1fce21840018fe5019500067af84331eca16c47948671000202040718451007a24dc76682430baa042c1328f49187a370c10987b9107617dc20d842a82171ea43c28dc31e0e0a5c61e403d88661a3c7af8f291eca19c40408f670c1e00f41328f4902163b3412182bb0c862a2c6e1410b9ece3d7c0718fcb068d00f67b3860f16aa10cc3478f5f1e523d943388081000201140ff80e308a20eec1fe80a9027a017c42c876f005220e43ed803d1d9a090c15d8fed041a125c179403d80be3d9c0228451186a30dc04c925b08324b8c28f8193007a042c8af8f590622401a01ec5b107fa21747f081b1007910ce000808101c617249ae843308ca1d848dd4433810200045ba82650b923ca4071845101b60a5c78386111ebe19dc892926308663da481b8e190b7246ec3178f5910ba3f844f840019e52038c2288e7b04fe3d7c0008f650b8a36240998037190647ba2e2ce7b1e5200047b282490d1e3d7c33b827f0102038c22885c51d9a1ea46e1813d0e091e1630882af224e4dd2382c13b1251171673d8f2900021a3c7af86770102038c85d827f00c61c142e285e50c3208e440686548e0b02040318f291eca09247af867704fe038c2288f670776083409e866988320262000cf291ebe19dc73d827f0b7a02040718451000236241568465026600dc8dd80cf1fce158c3c28f6708ce1dbc224862f0c22446c78340019e523d7c33b808101c642ec73d827f0b7a11443348ecd047600047b387a91b861c147838611055e18bc42c885d1fba3f4412a800311f11c163828c3c8f5319dc09382b918220bcc4e385808e0b038c06d8619015a080c794823b010230d461b805f21be486c9fc8433116a26a445f925b0a1200a497e81b10d2e4022000c23b04fe16f49bd82bb10b221744c88fd11486000447c4669a42202022e2c2a513690eee7b38f5f01c60d1e6e192eb13d902061a38cf91e52038c22885c51b1200b4142812b019e1dfc3c288530ede3d7c232867700a6160433480811eca16c412691f681033624142802d01c6114409580cf0f0a1dbc3bd877f0eea3f741dd8f0700a6173c61a8c370e0a3b3402d8241010210647f8935b0ec3498c9ed470583fe173c1ef86190bb216b40298bb7269a401c0ce8fc51e361b9c38446699ebe3d9c9bd85b926963da21ddc2850c2247247b28671077517161a38f290b8a09947a48a4d1ece3f547ac85bb19f2038c2288bd51eca0934216d3631e164b9421645c59e523d7c33b85c5136a1a3c5ea83468b8b3ca467c8f5f027219dc1a380e301b60a5c4948f070d161f5467c8f2923aa2914766434799f23ca473d82470062038c228827f11f21ebc7f285c5068e36222e2c0e308a23ca473d85bd04fe33e4018824711f21ec43b7937f1ece3d7c33b81390c5e18447838a4d01b62482062c031018a0322215cfd51eb1038e7af80e31b12115c4e840f984ca0872071c9d701f210ac09f81431ebe370c67c80e3053a443c7b284211faa3d6421c845313bd038e67c8e7b01c609941398f07015a446c0738f67009a209c7ac442b81f2275c0728293053a3c1c73d85c522d601040708d31015e3d7c382842b1eca08fc544866888573d7c4eb91a508563d64241845313c6126c49347059242129c4d045c581ca0a7413280e31ebd03e679480f922d6370c2e281151ebe19dc3828e7b23463c1c7a487c08e0b3ca4382824904763d949088ecc8e0b3ca47af86770e0a1a3c4d44705a34a3d6422989a08b8b03e48b58dc300823ca407080ad1e0e0acc7af8705124503e67948cf90b8a468c7838f49009603e47af8677022a1d841208ecd0f521f566e187c1a46e0acc90947a9a3aa1ea23b0cf2919f217148d18f071e92012c07c8f5f0cee04543b08dc30f524754766805b055e340417984190fae1f4c3ba8fdd0102000c12a47a99e523d7c33b8f670d160ad44df40f993ae038405080a91b86047c02c92370566249c3e3878701f212347af45c599f23ca473d824704fe20b43d487d50b8919a62db8f5f1b86005c61a8c371ece1214334846f059a3e74434886710a61f041ca8e0b047e082404c93811d9a147c0d7915f024a0de44a14e0b8ba617dc20c8e0a8c8711bc321403d87d200f470c493988a624e2680cff322fa3d6401991cb10f517167948f5f0cee04e417b442d8cc247b2071ce7b19f230dc2e28f59009a038c5ef823d100210b42138ecd2446177c04386e11a01038e02685bd19f200c441687af0f621ddc3b7883b01c6432c2c785c71eca10845c680811d9a015c11a50cb809a33e486590110832)))) (q (q (ReplayFast.packedGroup 6 0x198c4ec477b932a03bc491476ba00e159c392872924e2431a3b4c04b019f014c23440cb8196000c067476794a23f8a04ec37f01391d9698c8ac08e5b2b44569875115991c167658ec3098237a208fcc6d08b233ba08dc11f18da046c640464385522c7c271411f823e04ac68c46138132027429093b68bef0dec1fe45c593ae276c3a889dc8b87090c65c45c1849a090476340778b82262c03b8751148d17064b6875112e1161e6188c2709822e1a219c71119ed10b690f8a80885704d4a1243fd8bbe1bcc73543bb96d20ad41598dc085ff000433a82fe86371f6c17a42ff8d162762179c2f31946093473a42f38492091c6794211a842091c11d8cb8841b15f457341f9883624e20a8c5bd239e20b2074d1a70b8103360668e3081c7424c3b240cd84fe3aa2063c11f01d10206020814327f100fe20c860a8003020400080e308a200fc7b285b10076362406680c719f23d7c232866f0b9e3f54a14926304ca3fa478340c7818e03340718001010200fc7b2803b1b12114401682451d9a475423593ff1b863c1c7a9827907763fd49c340c7819a038c0008081007e3d9401d85b108a2031c67c8937008a3b342ea8f5f08ca19bc2e78fd52852099478386110c8218bc6e1885d0282017c4298099083217da063c0e30002020401f8f65007636242d8802d018e3b347af866f025a30fa063c0e30002020401f8f650076362406691d514e611ac6e18f07014e045c0638f5906f6401a066c03f1eca020473d80cd17be08fc54440cd81c60004040803f1eca00ec6c48037051611449cf87af1fca4a84067403b8b6211441158f0703f6184401d8e7b00960a7492c82191faa3da47ac83dd014633e449b8ecd0baa0832051cfd51eb23c2c402890506761cb470c8b9b1e8100ee1158f070c22114413980a319f224dc766823f126e3b342ea822b1e0e09cc30885b10c82370c7af866f0c5e21747e888f900764e8470c40a38b62114406487b10ede18bc3378f5e807f020400080e30cfe17640fc8ecd02a2362401f909707fa000404085c907da3c1c13c80a501c6114401683bb0ef63f7479f403f8422038c000808103f23b340a88d890cfe114473d828b047a33e401f8f0705561844179877b1fba08b46e1814105fd00fe0fc8ecd042239ec11e8cf901c6000404081511b1200dc14585d90cfe11445a3831b1b863e9c02e80a30c1603342e3877f007e3d6218dc141060508460718001010207e476681511b12176433f82111cf6172484b83ed1e0e0c6c1feccf90862119218dc0e308a2016c016831b0efe0eea1f6c28f0c3239921ddc0a504f2033218dc4190eea4c347af421181c6000404081f91d9a05446c485d90cfe11441458037273e1ebc7f282f3019e3c1c5a3878f1ebe119409691bb19f105468878e7b042208f418d8cf8807f00fc0a8431b82861e02108d10f1cf608ac78382730bb219fc3b38dc30b0e1e9c416821119f23d642188ef68457186410941f981021764000867f186a30dc539823500de01b420293490db61bcc78d41f799f2050c18241519fc23f440fb83dd0b860fb40058215097e05440b0831f27323862040cf670002038c228860f0102099411581f91e0e07ec13c82731b1239ec887925922b62dc47b28f691faa16bc2e983bb1eb107e6132860f08a20c6c5ba915b16e211ac7ea8f650b5e17347668f590ba63da40fc83bb87ba0836482833b041a386218dce7b05164de46c4422b810209947b3860f0002038c2288cf904560c6c78381fb04f23624025910f1eca16c42e98fd51eb24d8c01987dd24b208647b4833b0d263d0218dccf90002038c228846b1d9a0eec7b285b1048a3f5418d43bb8002038c8879272845733e473d822b1d9a3d9c11e808105163624132860f0776370c1698f5f0cca190a1ddc96500010c4602684ce8457020473d82731e0e0a2c67c82651ece038c1158f650cc20c446e18f5f25d61a144f6431b99f210b47ac43119b1202b413185991f3108ae040826504e63c1c1458d89015a098c2cc861d1ece038c61a8c37071e370c11a92491ebe209c2378f5908be48044dd82d51ea502067b3800101c611440408f6507fa216442e8fdd1fc208ac1888cf906363b341a38f07072a184c6e180a51b120a745454347a8520a3c2e685cf1ed23d643b489051c310c6e0228c35186e11ac0318f07072a370c0a08f9924b6026490a81990a3e1eca188c22b1ece038c22883fd10c23f9442e8fe110a63c2c7ac83111d9a2e347af43118002038c228846b1faa3c1c14e8d89014a00b4066422b9ece038c22883fd10c23f9442e8fd110b23f740008e7b019233e41158f07072a370c17982551b110bce01b831a84ab017c3f192e3117d08ae071845107fa21747e88e7b019233e44308fe510b22644000822b1d9a08fc9cf91e91b12370c1498a8a845739ec0648cf90002038c22887ab242a084c6c48037111603340518dc306d24e849b242138526445a040cf670002038c2288081221e17246c4821319f24d74a148f07014a484476686130f8e3f9406680cb006a00e408a8e191eb24c9c8dd84310ac641d404e42138002443c6c48f6701c6114401682130b92183c235828f1d9a08748298fd503f2175c0278f591c320f742dd834d06763da4106cf410ed21a4c88e40819ece000407184511cf6020467c810b1b12) (ReplayFast.packedGroup 6 0x3d947af86110baa09cc11f803b03f2288c3208f5905f245b46e1401b821619fc32f801b027e050c17c82ef09c621842db857d1455006e085867f0cbe0bec132801b0aea193432486cf10fa03743d8936f082e289c5b18a891b920204309851d0a12019421488d50362160220bd00b010224bc2be81db03de14d42a185470a424edc28492b3082d1ec617d810b003619fc326887d01ba22922c0c5b11c263e3c2c087b0914b438c452879d021d229617786cf12da148449788a50dea0dfc0ca901d0372076c0de818890fb193433f8a8d10fa010469888d501c24ef4466837d003e40ec38383a690fb2a348aa82ef12da1484497819519ce06e200dc10b0cfe006c2e28b6520160bbc3dc857d024a07bc1be837f0362428c43e8daf1bd205a445f916b16260fbc5de401b85f619fc3928cc10d723c0c06a80dd1fae159c75291ff0a82151437f851d151e4acc6018a630cba006c61f88d4951f14749e68fc9151d3c0e77e82ef010245ac9c24eff94c63f5c2b38e2d22a1042e77f93c51d9a3c1c73d8f6704e6289c53e84e3047a08fc17c8cf91eca24f40858f5f094e29da77fceff027e0be41e184e310c215f453e4eff91d21a143048b4b085a2d943b283c3117e1ee403c89de9dfb267c77bca3903e624c2752cfd70e4a1aec2b3854521d21182737c06d080939ae9918ab09ccb28e43aa8a3c9c8b26d437485d90c32080c1ef85c723ce3e441c98a649c1720345394dbf8d9e4cc26bec66d0cc63d82680c3751e3533be0a180412479320e3398bd08c2f176432c86552692185c854900c97a32f4467842c79d8a3c041638f5c987f06bc36e880898673b2473b823d19e93046339866d1eb5303e33986631eb9300e2cf85e128720184935809697cb11148e849df9996277c67a4bd19ce608f47624b9b9cee09cc782411d99e231b408e8c808fb31f6476240f181e23d846df82d51ea1214e4298cf496ff01a43f14a919e0609e46c14a4197723d5c2108cee859f0b3c548491f923e278a318c65f14823d547ab8d7f1d8633bc4f186309483197c21c891f16ca19345208f5b00123b146c085b5005a2dfa520cbb91481247e21c891f15762ee45cd8f5a9773106c20e8cf2973700241228ec48747179430c8a73046a4ffc1b48ea50746474432e4b8d8e5a1e144dd894896fb420c22b8b68937726ec5b4811d1b7e08fc6d34b699a6e08fc6c14631805a30fa2dbc63112b2372454482c50b6e332c090842116f920ee7ad8e73049633c22c0c76f107617d42ea88f90b012d8e0428b63058a2f425b2cbb9147903262ea80c896ab32041628cca859f0b3c6d782c31b650b3e16782c91d3d2c7e651827319952c4e45f8fbd26dd2a466dd8ec1058a3bf2544ce451c620b146d34a479dfa09cc737491f93c6291c48f4a519afe09e477f4a4793c6047c12284591b0516ae290838081e303c41258cf519020b5467640f19cee369c16a8e6e80ef03c42d580771479097e118823304be4cc42c7919293db17542db85f522a64732177c9ed05dd291668c828b1b4d290e737828b1af928861188233002e300a4fdce7504e63c0a4f6c9ed047e091465149599b4e09cc6d940c98b6e092c5f280c890a7332c1ca8c8081e303c4429807b26322562078c07900ea4c6407849f1999633d41668c8093bf0b1c65c496d93e224d44ef896c93e325a40fa893093db39d4679823d1d8d1ed625b87b493c73d5c67782451d85277e0fa8a388e9350042ba92550e9213cc92f49c79a960a2c7184911855624424dfce73051636024ddcd4b023a36ba4dad27b08ae114c6bf49af9d8a32e40908dae87870f0c7648e9f059a36ba45ecf5d1e020b341638dbd071e3b121e1c8bd07860b1c6e048bd9e0a0b4c6d948619e0209cc73947d99eba0b4c6de46319c6209cc74f42ff85fe18c40008c4d13b10bfe45e868f05fe259432680270c063e443ec89af10c2190a4d7c6490c9a009c30186450fba231c0b347d992ca192432680270c06411436786450e061ba43ec48bd85fe000445e85c50d1e24e639286bd0bb224a6494893893532b443aa8acc911728ec44582251565268611e8cd6931719b47914971a46235b2318c0010cea2764318868e927324e43924023804647fc0704631969618c24b2c1ff04061c0a4a1c6bd249524e63818bed0f2524a6101861917b118c631880010cea2762493c9fb13b11a6e0ff90490d6a0cec34d4923802e003c04d491f88b2352a318c2ff0002171431887470d1d231e19d92d290b717348a486f509da231a3a3c86103fe438c324885b0c8a190c3ee874702cd231e3ea84650ad2231a318c91d0002171487182ff0e0603a452693071d5629cc1cb891b133d0e5e326910521820e5c38382030c9219142ba860310b618c482d86b30ad124764db899f05c2249248dc91b0476090c73a491b9c62092476348f99d8a114c76148b58b364e5a445d325152121a680a82e7144d219e9a588cc90c3193401381ff0c06192482286e90c61214e48f891d0ea2246a41cc76507ce2ef2402cad70fef2b743a88ada8fbb07fc35a92708fb715dc9f847d5852e29323e0d08d03c51ee69e189528f67178432e47aba87a2402318c64d004e192432287f70fb218c23d3c01704c51e16862810e855f1e146d982af1b5d1e161598b128f0330cc5108b6485ff1a2c17f80011e4a)) (q (ReplayFast.packedGroup 6 0x411e82450b6e39ea167c905059d096632f8ecd0cfe17245ba8f5f1ece50a413285d70c1e3c1c9e280a504b224f453e87c90936482a319c2450b6f3d942e49263059d0fb676680011cf608f411f8cf91eca19fc7af8f670f12370c9d082cf838e38620fcc9430e49061e80386c721ad05c610d82190b22305200ac01b002a05c40c3874f059e0fb40fc85cf03fe0f7c02986cf0c62509c7c88633200e15d4607900d1f7e10c41bf814703b216720fcc015030e05c41f685cf0e9e07fc1ef80530d9e18c4a138f91059e07e400d84f10b6e436a318c5190a3a3fc22dbc9d90b9e1d3c36785750c6640347df843115ce051c0ec859583d2286a278c53320410fb60fc801b08c90b3e00a8302858f07cc57341f9802a061c051817100360b1c4d489b5200e0dec3ef8e6b044a07e2163c01b002a05c40c38acf136a401c1bd888b03f3420c762418782e2005400d87250d7a1dac803818683ef29fc541875314f9061e3748183982226d45674171830600540b8874f0d9e028c00d84652662061c608820d2015061e2e3900d086213c20c1c01502e2028c00d81831822402c5be8ace83071d3c3678183030e165456741878e9e244472289a883074cc43a741718036244410180150e4a05c401d86fb21ba18644678a3b197e234c608417180ea1c9435d86e9059e3044470900a802b00540fc817103060a3c59c8fd50aea080c3678dbf275243041f6864d10b5060e0b880150036060c0c382f909c636fc61e864d26e6291496f89fc830f3bf40c1c1710aea07e400a82030036060c17c8b390c3a20340c384670a5e1b3c9d491e105de19243268b8f18a5061e27189c704060b1c11293a923c2402c3268c3d16fa2ae49b98a4501ea283a0c1c18302e2005400d874121c6080c36793a923c20bbc32690bb0f0a4fe49c2418382e207e400a801b21c6080c36793a923c2402c3268b7d171905c60fc8015003605c41478fd503ed05c60fc85c516ca005400d817105f207dc30e842d09c6271c0c384670ac618c433f911b0b6e2fa4007801f06fe08fc0c18e171bad18c617c84e3138e1a1497786030c1246ec168840317a2290c02886e9072615f41ab8de1153d061e4e385c50e5a18c4061867f16d105c600d81f916ca1ee432087ab002a080c3a081710cfe0bbc80590bb1376496c058805f274249a47cd8393250505c60fc801b002a2d943dc86410e8210b423287ab04061a1430186090eca1ba43cc8187237642ec0b887810ac64284309479980f210cc5e884ad15d11d0629a90ea8c83171439680bf1a962da433f863083f3005439281f9051e2caa0fcc1f90e4a005400d899f0d7a1aec5168a3702d23bf417c861d09c64b843cc8a331f6626d2167c9b5059e38b488945b7938e0be433f911b17d227cc11f8e170f3107e600d85b703f118c62ca86848b6f19fc805807516fa15f45664595936a4694167cbd121060b3c11e84571a6d0b3e22b8c6c80eb3f5c2a292e0802b006c00a891105f23f5423284e314a204540ff807503ee438c36793a9152216d48f08631136a2dc48ad914906fe2b2c4bd89d1120a05945f042c7950218ac53b41f788ca26d43964075802a0be400d81f6802b3bf4167801b12220054022925b00be026428f8609284e140c21a837f200d005600d891103fe005403a867f0c8a192487185b7200e1ad443e4075802a006c48881ff23c1005600a801b122217143dc80750cfe0b1c2ca92630b9e16de232891e858f352c65c812d1d8901d621689df00ea2efc1be812903e6428c6a540158036244439291250036244439285cd059e07fc163867f0d7a401c10f8439001a003c00a9003021a42c43258bd88b2b38541228c6d0787071c64942c78b2a277c163813726f90b3e17d801b122219042db87b10fb20f0c5b182cf0e8215d402288670c2521f687181ff0b9e231c80347d98aea01140ff88db27521b3c433942709da184a3d8c01b05f619042db8911085a0f0c5b182cf0cfe1ee4022912527f21e0470786d30c261474a1345b784ca24440ff85b711b610b49d48a7d127a23a4326811d14f2126c7ad8245135d190617d8265003624443928595224a16de32f83c30cfe37242db8d4b1d3e26bc65c8ec50b6200b4052861108ae4a5a2dbc24516a916564db858194fa07cc49e44cf8b921a120fbc91102172cac392401b80360a4c267401b8036042c2c08ecd1e0e04fc6e182c5028633e42ca8e7b053a49640fb84e30e4a44ea2cac23d144d160608581430036133c14e84f101461c943748c11147513c6641820d17a1133e00d82fc882f0dfc2ce41f788a23b348878fd51eca3d6493681f68217006c18140a39cca28ea01dca3b14721d4c51f401b803608ac14980a31d9a3d9c01d813f1b863d7c30e82d308de121453c40a380360a4c1158203014604fc0a18b250d0a1874887848503f24e442168b650fb2042c61941f996961a12085c57d15d618fc56b40a3803600ee14982fa8037006c887829d009649647ea821902163d947b48f590076050c7af8cf908a6028a01dc29d221e3d94072803b0d09042e00d829d009608742ca92590e4a133c10c8fd5221e07fc085814303f21b3c1bf86f5120a0cec2ce84f109ea4024038893a83f310e45b2842d0eca278c6e48bb9083e0022085c01b053a0bea00dc10b0cfe006c7668f071cf6) (q (ReplayFast.packedGroup 6 0xd4e1a9867f15ce15f46784353a21e328c2de8ccb0c220c142718015071e214c4f887c90ede18bc2288347151a44c21a3c2f914fd0c16887801504ca0d4c1828347163d0c160a18cef0c120c121a9c67f05f90d1e8878015071e25644308121173611bc132838f068e15f456b8bb322610d1e07292eb12950c6e08d897085ef141c97342cf83d207c450d93b913050b1e0f889188577485c77f42af853a442a12cc25912a10ab678082791b0109be08f895084b307cc4ec42378df63f5a08fc2c713b1046663682791995045e11b81ee806b00c45b3882c805b00b46c081171b7900b609681211a31005600a802d1d9a3ca401a81191eca19c41218a3a823300540168ecd006a3ca408c8a3b0cee3d7a08cc23b048227bc73d8cf9063e1724892926306763da470c8f410d26046420c84310d563d6201ac68f1e52182401a81191446047c67c8f5f04b249741568d89055201149ae84570f52370c02f80b1013602640e188cf20d509667af8f29117e370c3d4845122f1047e3048119006a197c7af813905ee1f5c7e88fe1105a21ec73d8f591fe63fc480386c306964bfa08ccc37186a08ec12089ef1cf633e41bf80450de61b8403dc09b00cb0184442403584ca0a1413f8d8917aa39ea016c015005a019401a807a81bf19d46264065802a019434740bd855e501204ec045249501ee51d8675131500d6016801500ca00d42ec80a3119e1c9435e8928806b00d451d4065805a005403d8065119e24e45b2874701d21c0c5268eab072d01ee00a868a806b19d401a40659dee0bfa011d12d0046298a016c015005a019403d8ea90cea02f448d9125013902f603d802d017901ee032802d002a037c08c82430cea246c892872500f63d8a08ccf230cda04648ca40df80ca00b400a82ff01be4d7408f837f0cea08564c181f115cd047e03280df005a00546268119a24a1c9403d8f2681bf00b400a80df047619d437487251cf21c44a278e7281bf1ba43928f270e22047c79086731601033613280de80cb00b400a80651d5232e42e080bd802a3aa433a86e9013b1c94765807b8e222bb2032c02d002a006c032835304860904679406585fe1724931807b0482324c03282410cea012c9a5872508662bb203dc5c924c60bfc6ff809d0096059c9a581f906f63c9c7358711044a2a02032c1c718d900d63318f24805b005434780bd002a0194016865f12ca03342e4935d063e449403d926306763b2c3218d4b1bd23ad438880350d262c9c34581190c32469423284f107be1a6c2d640cd81d2033409e84e3209e3b148d2857d11f22b3205ec01500ca3aa40168cb9042217042e492631bd2005417f865f00f602f208ccecb1d861c1422c886c80f71724931804b17aa059c14b80db2696099418f833b1d3e3b2c75a86110e2216e4349862d10ba21e435684bf20221c12032c0150d1e01ec10a91250e4a011400a89650b922dd49ae926302320cec30486f30dc20dfc04d801d00c201943f987b50a1246ec2c38bbc843b05748354215802a00b403d821d047603a448d813d0d1639cc592857d0dd224e410a8e78843b1a3c10e91251e4e1c44392811f15d10876074813d023e1a2c59286e912723c9c10ac71115d1047e2be8f20813b071c6b6407b805a005400d896505fe01ec121824119e61ba43928433013a014c0258465023e2b4204ecae904860904679890912161ba408a935b013a0dfc0f88bbe80f70bfc66b82451e46172430486f30dd2498c79387251bfe1c44562807b130a0dfc8038aa309b24a1a04eccf70b72172432f935b043a0cec1328ce525a61a4c67a82bb0c1e213418d402d802a0bfc016809d042a32e4892872504b23b2a10ac015013a3aa42e086090dd21c9410a8eca817b071c6a5409d805a005405e868f26ba182404e42598e222ba4085c1f312a502f617f810b017a335c1228f230c121ba47938725042b1c444a980791589042e02581f90216090c1208cf302ce0dfc9a5843311e22612085ccd7048a3c8c0b3860906fe342c4bc8079149102f6121824118da33cc2e49263078501f629a9410805b005403e8ea9005a3b1203ec01517a603a48ca801b008201f411d8c011e461b84304861280fb395c739802d8afa04ec4a7401b8422268472b4015803600547668d89042a02f412c826f1cf6045451d8a39021609941478f07144e02941628dc3028233e47af802d00fa115c3be87728217138c0858627147909be01b939f0f5e1ddc51c807d19f205046e1826f1ebd01f608a800100b601f212cc215002a3bdc00040bd842a0054000801b1b1202f417c84e30516030c73d9273146502f632f8215002a006c6c48ecd073a39ec16782591eca17542d885f510a2212440389310b62000405e80bf068e40e21cec65f051627b47b28609147224c47af84ad14610b3e6c48cf9254624c210ac01b002a36247668001059e16dc67c8215008a0e740a08dc31ebe071c3c48e191ece0d2c0d8926326720e042ce90cf26910e766c485b70c6633e210ac0151d9a006c6c482cf0b6e33e40008e7b051600dc2de823f1eca1ba418181411b863d7c0e388f51c321dfc5eb81b11fa2085418f839d20990b3e00d80151b123b3400083ed0bae33e416783ed0c6701149fc80450002071c4978e1927420d2c0d8933903b5175e00086331b110b3e17c82ce8b6f) (ReplayFast.packedGroup 6 0x25220b5c8390e59031e52080c682a3018c29093b4803b007424f848d1579049e24884a715ad046e04a859c802b254400a894e822f04f49b740e3a01e2862037c06f022d031e7ad8cf1083e3d5203fc751120d01de021851480eb10c4023860b07fe466c2ed406f83ea07ba018c195125d008e6938d7f0982361a00ecac109162b5a00dc01b04223aa200ac75512a5000600a801d0002008c2358f29006217948ea8e0b14e648646e187d50236038c49e82bd14de47ac7a9403188d63ca47b38667006229fc15f82c11ea61d8c6e1403188d61a2a000c0230002007400a8e7b0b7a3ca413f806f0bca475403b8dc32432197c67c82470062031a037cf291ece199c1a28f29048e092467c92111ec9000600a801d00020e8c03b403d85163622000c0231ece00540008a27007a198431c8f65147e20345db403d94761a147b3838f2262370c0378f5f090e11bc51a400180463d9c00a8c37186a0004330803d1ec900060118015000230dc61a807517be486490a85e706e63c6c0db8685042901d661b8c35007b177c5db808700fd007601e80231e0e005403a8f670bca08d400e800d23aa08049ff8dc31ea6077c16480df83a6281203fc6f31a0101d63328f5e805b00b45db403d80463c1c00a803d1e523d2403a91d51b860acc91b8fdd0fa60bd40938f5e80eb00f401180011e92138c1548f291e0e00547b382b500ea2b9c06f811501b60bd456787d70fa61dd47ee816b246e000c0028dc3027a3d7c67c81f1093e01fa06fc023002a00f47a484e304de01d661b8c350d0e17dc62d403d802a00f42f2823327fe037a01ec03d00463c1c00a8f6702a2370c1668a7f00463d9c166800100ea362413c84e305f216020a8cb610ec6037e1b4839e80eb443c342403d80463c1c30880151cf609cc27182ab054a00f42f280df101a08ca01ec0231e0e39ec13984e3054a0aac2de8611002a3d9c01e862f08a201d453f8303059a483a06fce7b186e30d42f28937046a08cc67c80df17be19fc9a4802c81bf138c51d815105f2114454640759e0e39ec13984e3054a0aac17c8a8d22621a1201ecf6704e621647ee83951b8604fc1c786850605008e01180df030600f401182ff15ce00546df80751bf216520c1c02305fe00f4573874f002a33040f882cf130601a41be8230829316642d18c2a823b0eec72c40f185e6395c66b824b1e45038e8ea8148807b008c347811d004600548ea80e30c8603a401e86190b92382c0a4831b01e2481a071c015023a382c08e80150c06038c8ef861914e644c4903806d063212ec36b86e71e35038e00a811d23aa17940119219029a0054898801d002e04742f2921900461c0c025860323aa08040718b650f721824215876500f2335a08ec0230d1503c63dc86b10e4901d640690e0805b177c898806f1cdd008e00a8023005a01d403bc5e51c16218a03ac02d002a008c2358077030e35f41818ae7147601d40a0835280eb35f451d8015004629fc149846b01e2047490c858f101a1d3c39286bb00ea444c0c140f19afa28ec00a802314fe11ac90a823104be03c40368e0e830f00b400a82010bbe0e3c9089131176e0f84006806f101a1d3c392912d04b21aec373922320b100b600a8023074600b403b411d86de03c2016c02305260be434280150402177c1c7921122620f8400680190db204740168397225a44cc12c91a1136a252208eccf119ea320408e846f129504662c785910f4e08d203bc023002a3f2c5108a6f0afd008e00a818723aa29cc03b8023068e1d3a011c015004624440c385e5046a00340fc40778576046400a80231222061c2f2823500de003453991d5126e0be433f81f900ed0aee08c8015004624440c385e5046a01b40378a7323aa24dc58d8ccb16323204182839d19e619b415d8a7e873b17242024305926e475464082f9023a24f415dc2c90609046600a80231222061c49b84e31faa2d0c548811914a2107c4da846508722aea0c3c0150046244415d83c3030e36fc3a7418792221c9403a818703050aee15d80150046244417c8b430d090aee18186850046244400a85df07860e7490c82ba878708042ef85c9071e0f84615874f2266424c7208bd8873b00541c783e1004624442e485df040244c4016800d072e4d6c39291332126390435b42bb802a0e3c01189f1023a24f212cc5672265008e011801504b224dc15d8c1107390aee00a82590bca3e6412c8015126e1794011820107860be41198235001a01bc5b98bb305760f7c5e682190b22197448983790b390f7e27189fb163e21842108347279a1d921e1c2590cbe005449b85e500460804119823505f600740378a8d04ca0a742288eff078601de03b8913125d01de1be93cd00ed0f0e49b8ccb1946320430885bd0c5e21647ee91fb060b4ffc676425980460c146be8ae70786050c12c43c39afa0e7651d8ae705fa0a741a9c57d10750c160118684841b1bac3924121801a30ea011c0150bbe486400a838f0046197c1ce8c0e80470c142718353002a0e3c1e181211b66008c17c820d1b79008e00a838f1b82177c10091311776003454687491b76008c165842c878700541c7867f073b29cc30b834786fa244c2ce412182420be41a38ae70afa22f2090c303002a0e3c1f085df040244c40068a8d00460e5c09088bd275210b21cbd3910f71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40241c1839304cd1b5e557847916462b5236ac17f032a421c82f8fc7078e03ac36b895315022b6c55a863f16461b2c51e873915a21b5444c46c7a0f21b1a36bc17f032a417c0759087078e3f1c28586f9223e25045368a9b152e18fc8e38b23145a226454c86d5a0f22fec363c4eb09c51b0e29086091f92024c0468029020a1134854464783e64c1432585550ad6191c4a989551282254449e86f9076215b44a68fc7128a0f2c86c86cb112a46a43128889128e25248b487168c8f0704325875f260a05fc290819506fa4cd48438f4326da11f407583c70cb2191c3618aef150628fc12c8ef08d8719643af9305184a3ba436185791f051b0e3658c2502fe065452f93050aaa4014962809524060b5c1128a37145a447c51e4647a60a05fc2aa8ab3156a2adc5568259113e19d43238aab214e11e22aed3e11ffa204217cc2f91fbd0f8e2ae907b05fd0ed62b183ef07c611820bcc89302ea02548f981952356146c52f8b15076a0dbc23e4173812a224c28f819514be05e40b9837908fa0ed235bc4a5093223cc8538ac8830712c40c1464b86fe05fa1dac029076a3072323ca2f14e22aa417185d5a00212ac2f892b88a4b040ca0a44d583963682243c6611e6911f62bb8b611896497a236c6d114b1110625b87be868f192c3238bd882ff05fc52b433f875a118a19cc2f901b613c45fb42ff8d960f2c9eb417f83e205fa03fc07f12190aa63a98ad282ff05fc19c83970d8e4cf45df417f83e20aa40bf82c685530dec19c933d20aa424435b417f930a0dec4bb88b1115e0ce42aa8975055205fc4c182f926e6261c17f897b1646458c4be42ff8a321b0c2ea417f8a321b0c1bd8977116222bc19f898707ae14948a78fb50c6a040c0bf84d512fa0bfc4bd8fa912f10cfe36186cb0df20f2c8d4862523610aa64ba898506f625dc45888af067207d42aa897f0a160cfc17c9373130e1b2c37c83cb20e6224444d809f22c6121c4be8979091a147428a897b1f5a406c06d904f252647c452d82a90c3203fc2149049005212f43ed433f92fe142c4ba837b116222bc0e081f50aee15544c186b7067e0f5c383879d0a4a418441e914f1f6a18d427d881b01d6040c23e897d168e0d1c8e18477088210242a5897911be185a19fd001067d0ce619c937303e211b22b5d233115111b623683390ad62efa2fbc3d30bed15ae0fa86d488db0ce40fa86d503e211b2294ca8107962ad2236c37b03820ce42718555115e22c44ba898712ee261436583cb0766436444a88991136222483c862b164225ec34e846d12fe49f48d890b312f911b604f837b12ee0f2c36584e30ad612d42859025058e14a44be863f08da25a4275c2dd26a111b6075846d20be063427546d58eba32d2363c9830ea6261a35bc555130625d44bb898712fe263c36586390796142c35b433983e20ce48368555130625d44bb9055212225fc4c3850b0ea6263c1e586cb0c721ade44d9005013e12ac19f45f7838207d42fb8a6f061e448219cc1f109c60ce44c246ad94e62edc34346ab83963532350c4630766138a12cc65f04b116f611f89ec87c70f8c2de45b78b6e3f5a0b6c32b02d91a6e592915c8d272c9453046758ea65062037c11500dd190613288688c6707d4110444b8e16112a30bc51d261d184e09e8afa82fb05f44fc45f783ea40a2043c501010d0d5e0fa8356878b07d41e245f58dfa203a2f3c1f52745177e0d08faa8bb7444454e45d789f242822eac1f520fd17060fa8c0a8b7b44f452a45b7a3fe1b522d1c4bd18ad16561228b6e8357010c0d543a18e160e822b8c27912b515761e58cd8816713f40594491a0f6213a231c74d000106f6222914b20e206fc0de8463005110163148acc877f1d4c50f43bd8ace3564410854909e21bf406c8881211a4eb45fe43538a6a245219fd17506a50b5e53f8a8314f6506453c41f5877e07d4574837f067e07d61de81f505ae2baa1dec37f077a0b5c0f743bd8b3a0b5c4c0837b15621be43658a7d07960ef43dd873a877b18d431f8b9d15ad0b5e1bf859d06fe10141bf82c706fe0b5c4af837b13961d444db83cb21b2225c825849085af1d4435081f112ee0ef427189750796436444b8899209641e4315897b0a5225f431f896905ba0b5a294c1031882141482f451585f2035ca1a4491a80e267a243d1b9093e25f44bd8103209d115e4599183051635da219cd690516394a215ca5f246641aa202c1f513ba07c44c343ff9ff6263c4db435392f60d4c4bc41f586fe07d21fbc71119890fb696e88c887c3142c90443df941a089450243c38406448c43543bba53a11e21d1c3970b390e762498a14872f1d349ee41f583ea16721a3c4ab09320d1c4bc41f5877a1b3c81f83d703e90d4e0f98571123212641a3d05d12f90d1631289d08673189c4c1431b893218ec42143198a2e3c6a163c06f058e2492182c4ad094e2aea17fc51707ed0af615e82c91df10bce0b493ea859f20c441a88190f36116c29481ce857f1b2c4a242b58aba0ad215dc23f198d0ad61f3850d0d4e223c26142b395e62762155cbf508c909be7fd8fb71279097e70281a719c109666129432842b28741e68ab483eb07d48a7421187e61db20fccca9192e0c9c00341f5987a0ce44c44187830e32220efcc6504e631a20dbc9d3124a12444e8418798f608fc63c4183894a) (ReplayFast.packedGroup 6 0x23dc46c88e305e623ca108c4790e5e08444a488ef0305084603f802702fe1cbc012870103821d340ca88210422167c00985a5114e439c7a184650cba4eb43454211804e00943a6817f0e5e1c04410869d1fd60eac9f284e306fe0f842aa8183128205a449884c70412462203fc0250ea61cbc3e689030305009e012872f00fe042a012c1f3042200948cf8211004a009c397817f0216229c46c8fc71e86025447388f31646408c477421183e600940bf80270a3e094c13585652576084422885650e0215ac25b81951be205d42ed88a70bbe251459184e7129509ae01280270e5e05fc085875f0b3e169445389030caa3d0c35b82591f05094e012817f004e1cbc46c810b0aca4aec2a8830111b207042d3893c8423159495d84b71be24c540ba85db129100960f98024820b09940724025804e1cbc0bf81050026009445387791125009e0f9872f02fe065401382111e8615ac453810b020a417c0bf8f430382229c93e85650a36065491d86a4842305fc2aa821111e623ac24991b9266a236441e80eb08e9084610880270e5e467c08242118e5e05fc08588f311d6241c2498409210e4cd437c83c701d6426446c402782fe009c7a1894712a209bc94540278e5e05fc2aa92c5004e23cc475890323724cd412c8ead1079009e10882530aca1c040bf851b096e46fc6f8802700a205d42ed894712a2177c1354027842205fc89e8253004e07046f8837d02ea169c4a3895104d709bc4a24253a58a1cbc0bf81950aaa042c47988eb1206241c8dc90d110790846397817f020a23cc47b8903235e19d20c1c17f06fe042c08287531e86009c133815f210e0f1c99a80eb06fa07040c193fd042211e45578ad5157e0eec53d8a37212a12e4365863f0fde0894295881d104a0d7c3cb87d1060e4b5c16c825316bd08460bf9087078e0df499a8b6101d63d0c3a68555042209ac15f863f06724f84249840914660bfc23b433984d61d3455d8a310afa446417fc225104a4fb43e8869d09d60b5e77784e2857f2af45648a35003a0f9c1128ed284d729e453a901914ed08465568aa914e24fac55541839e86009c133837d266a2d840e0936d0a421d342bb856727ca05441de86b918aa191c23285d70fc62c9c2d1415189c6309432c8a7f156600ec17e822505ba3aba082c64b021605fc2bb85550a420704380826b1e8615ac49e894d1282142c0b482bf020a3f1c4a286cb0796060c4a8875d0c121b0c7e484bd0362054449882251be9060e0c186392009041620585671f4e41c40838105097a00a40498210857f05a40bf8f430e0207044a3908f1292159c8388fc7128a09bc4a8875d0d2a208462a8b9484d7042c325826b1296253449e863f057e25242468b23271e503c4a242bf929624f431f894d128205a4380817f0aaa0df44a286cb07960ed439c8951112a1d74351426b857e009c0858701038205fc290864b032a15dc1be9335210e099c04a847d01d60f1c17f815f092219d413590d3156629fc5918ace84d719d4285817f032a14841be847d012a009c08585770aaa0b5c31f826b0d961ce444a88990bf641e426283e5252610e4271860909d628ea135c567156609ac51742d78216159c0bf81950a420df423e8095004e15dc51382d704d71d7419c8529245209aa248ca79155a28d411284910eba2f9c86985298c12159c9288fb1151d124653c8ad9184a11ce2488fb6857f192c2aa852913e62c242398947129624f408690b314de0afa239c10b0c9614a40af870102fe14840ca855506fa4cd4843847d01d60f1c17f8473211e15b453b8ac927d22aaa2b6c47307c215542b688a10ace009c54d8aad146a1b2c112862b0eba0ce49148e3f0412138a323c5a722f60144232462ba58a3094802456d8ace009c53c8a6d144e0b5c249875d067248a427182091d1d11ce0138a75157a2aa42398a310c7e19d436587391586226419c86c68a53009c0bf855504ce252c4a3893d06fa0afc85942678a42065499a9087214a12240dc8383072600440a0813d04cd139e8b8905e88e729d455e8abb16462aa21dac50b0cea18dc24c80eb200a0f1c8a7426f8aaa4004137883c85ff3f1c36b41799e862552085c10b28620ed4325880b02162bc41d88463078a50f4323817f0aaa0df499a90871e8605e45fd8b65156e03ac1e387f7085a4c6c396822502d21a9c2468443226a4fb441584730fd6139c272836482170ed43a8810b076a1d44325880b287a191c0bf837d266a3d0c0bc8b650a522ad407587f7085a15f498d81690a1618fc365822502fe15543f7835f267e139c23b881d104a418c9f687970bf61f4444c8325098a13ac17f83e509c614ac94981cf24ce05aa1dac1f30c96191c0bf8521032a15542b583b515e225545528a8306fa4cd48438f4302f20ec451f847d156e03ac1e38add15ca08940b4856d0d4e149c89a93ed238a20d456387e9012a0cdc926820925490ed62b5864b0c8e05fc2908195076a1b540e08f4312a624f44a6927d12920df44a286cb079641cc44d809f0c56138c22586e7128e182485746e7893e46da36ac17f0a163d0c4a0911f12a50ed62b5864b0c8e1b540bf8555210e3f1c1e386d702f2254c49e894b128a1be494886cb129242cc1da89468daf1b5c53d417983824db40ca8a5f20be421c0bc91ab240622fc01481b10282)) (q (ReplayFast.packedGroup 6 0xa7e14f84e281bb03742714295852a138a147c28f09c50a4e14984e285230a4427140d581aa138a10dc26504350866132821885f7099417d42fd84ca0bf2073c26501cd098e1328262854f0a9c27143c584ca0f12068c0d109c5035e06b84e284bb097427140db81b6138a45ec74d27ba1d3a458cae713b207a44ec8a1b115f009457348ada74e00a215bc2b7108d008e0118283051a48b23ebcfd523161f5a454c0d91059229e49a80251241008e912828500452296739827f1e41228e6ec8dd506b6373a385c6190b59169638585a48d2f1c2c34b410b8e16042a450c70b2149227e38591708d871c2c36141738e1605ca0bcc70b02f10d1e385834687871c2c1e141bd8e1606f23eec70b0fb90d8e38583628fb71c2c3ed47c18e161f02448c70b11fd223e385920289131c2c244488d8e1640722ebc70b0bad222e38590b4910b1c2c60c48818e162fd243ec70b17b121e638589e490db1c2c824486b8e16255a434c70b24fd219e385926081fb1c2c07e41778e1605da431c70b21191fce38587f290b71c2c9d448538e16415a428c70b26a52136385931e90931c2c82d48438e1648d20cec70b033920ee38588e490731c2c8b7482d8e163ed240ec70b22051ad638586b490231c2c440480f8e1641aa405c70b197d201e3858fb88fef1c2c7dd45ad8e1616b2014c70b00511fd63858563096e4aba219d2f304e610ca3f7c28904ee39323f1c7e3137d1fa67ad828d1b291f8e144828d1a751f660a184648faf2ffc91447d58faa39d413f8f228fab0a241418e5e85571c2c15547cd9cf20a0c730421d8e1606c410e47cb83020614028942c8e8f07a418f8746875f0ebc4ed47bfa2362442163d2c515822b5c24a8ae683df0b1c0f747bb96b6289a3dccc07111a2e0a0ebd14f115a075c84247b1853a3f523d7d1470706402201ec03d1cf60a346a1403d851200f23d5c7ab14d61e2c2608a848f5709b413c922c8f531ea46e847a78f4e39423d4c2791a3d1e9e13c8d408f332e841428b328f2f3a6c1428d448f173bcc6b047898e1611b465f478580864b523c1d0251f5e508a1f6c8fd07da1e0601288b887db0fb447e477f8b7a3afa26dd1f509b51df61228c9c8ef723748c28de28ef34d943728de0854b0a945a884e28eef1f2c27147758a6645423b9c70b0406448a3b6ca9f004a4cb23b5c2190096190a3a4c4631ea51d1e1d682208e6711645654717926645fc19591868e172404461923311951c1628891728e074cf427146fd883633fa375c2891cc51b5e38391008dab3954730832b1ba51b1e2a9923e8d6f42eca094405880a2b9a352d38d051209dc72946a3959a123c56b4697840644aa34acd11047a3b9233dc0d308924b82325cbc718b2092c5964487890e3ccc3328f38890f19bc24346478cee343a319cdc71a0e40cc654462b848a34ba311c02504410f3e4db89dd079e265a30bc2771b49177e144828d1a2d176e37c88a28b4f02c430e861b0a95169625b856301b24a222d1d1a70f062d422cfc3cf1379042e06d856302151616947943526b515b62b193fa8ad7144c8da456185c619ea2a8c3ef0c2d14ae0dd929e8a5303d46e540ef8ef603bc079899889d7146c803916524964fea273c0eb08e5137e3378f22892315840b486a7221911de25691b688db14742364473879618e42394475a4724f9c9df43e1875618ca1dec4631ec90eee4d389f713ea27344de825312c50ed624184850822218a180c34b25950bfe18082ff26d2188a19cc233176e497c2c786d1266e1bd2180c2ff196208ec66342ff99c64da473142f38096087a16cc59306390afe28784c684df1a5c19e426b846608c42cd80190639099e9fc8885012d094ea0383cb0fea4362108c191162241a20fbc3b1044105fe8ee91d123f905e6102924e82a30a14790410b87de134c30b86b31e55041e00c858481cb142c3a8911e80ff07d43c5402785da0b94513402583e600940bf807f0382009c8df8df10aa242440288175121a169c4aa407f82fe14840128195004e4244487890d12aa05e457293351f8e0dfc56e847d156e2a0c5528267147e05a411280e5158e060c577849900fd039651f8aa501d62b74249807f0eba039480c8ad281cb4f9427192bd041238da03fcaef0cb2096476d402782fe06548308025121a042a012c025004e01fc3a6902680ff07cc0bf872f004e009403f8151030625341bf894102d222a4453837d020e114428f874d032a24f4072869d0d7207dc4a590170d86004480841f78a1644e4415881b091a18fc84d905e81cb24f44a2845114523bbc11984e301ca24c417d80c305ba1cca0a8c17f0e5e00943a9802700fe041c2aa87cd15c2421c99a8fc71e860dfc44983c701d64c840fb8ad924823094550815f00762d8489f86cb044a05443f7835f27da0f041928462820f009c012874d0e5e05fc0838609030625249f284de830707042bb80951126451486984f70a51041e01380250ea61d34397817f0f9a2b3c99a8fc71e864f945b0815080ff084403f83e102fe0094013874d032a15dc2aa852106fe060c45388a9128e25344a0849f07ce05a4262882b106220d482f8fc7103620643cd80eb0972252c083825309c60f049e48eef068e14bc22586b913ca32fc8af904925d1094e06190b925b1060e0bf872f06fe08440c18f4311d6) (q (ReplayFast.packedGroup 6 0xa0c6b849ed804a267a4b1c83b074d1e5e5818b050a951e2e1368d68856f09b43cb878b1abe359415b8c68902b453440a470b8bb21c2a2a8c7210e3a1c6c47c8a4b0dd22cec59e85510c3207122a8cd771ae619b434388b082ef15444b181771115243e4f6890e93df2ac401289ca929f253c012892480eb171c03a47238e4620844f6c565123527a64068a0c93cb4a94497405b80b600d215ec80709c60ea2158c2bd1b6a0ac46dc49e386fa16aa4f0c51b27f63f0c81649c79d02271c7b945ab8b561bd21bbc37704d5277e20c809a939b212c0d8838093930ca463549c79da216f46c640cb9fca032a4e1c9c3047e380c1938f1893873a9c1938de4937f212c5b2477f8efe34b471385bd1be91dfe1938d7b0efe3d2a4decb2313a5176e4ee89db13a2275c2ed89d29377287450c8751143d1b5636a89b9937237f41948e0693730c9c5c549b59ca637ec1998f16935f07d41c191471f8e0c720eecfa3071a0e0c0ee49a986d209aa4d0c52103712666034915e930b11b40fa89851841262e7318f3d06523c724c4c8b10cb2270c74b8f4d06523e2a4c3cd770252338a4c2cbc3065231824c1c4a1158125f65f2823888f311e456f497b98462f1c1948c6292eb4914704477b8ef639b44ba8f4e92f33dd474083331c3525464a88e8d1cce0cac6ee495192a23d1c1938e1e92ef3a3c7c283331c4125d61998e1092a30ca41998e0c895325444a784a915cd254625384a512a125c64e9896d83d228524aac65f12a9258e35984d28d47254c3518955a4821264564495395ce490456748479432285424c8a1a8faf07d452b859c8eab38f46e7832b1c5d1cde16188468cf732646504655832a07ba323c6471c9a0a2c6b2464784e609e469e46159dd638fc1948ebe8bf32eb45d7925f1c6515ae36790f888db07d42368a9e8ab3411c2a2910089ab1564590446d83ea13542368025138913560e881f5265911b60fa8a0a8823276c3aa89d8876b498c0dc43a1874207120b9c19f02e611b408184451882452c2828411076a19544b186151892033a236c19f0cb205ce236819f116205cc0128aeb0ad617e43a783e10cf63d9c1d980db09a915ae31a863718862b5a0b9c19f02e618d462182b282e7277433d819f116211b42fc874f03fe05cc4eb856b0cb21f5c4e9456b93ae22c43a7810325d611141da903d0c8e273c06d84ab078a3c4a0b9c74f13ae158c458817312be26dc4a9856b107a20fc7fd85fb049e43244e5837b138915ae2a68531200215ac4e78499207a274a0b9c5630a9a14d437c88b1032a3e6c0ed83c701d6040c39b8659112a226c2fd809f200205cc4f487d789323e0a0b9c67513c2224c0b9815f2846272233dc5f90ca7255c4ed4647949e19621d2cb5f074a0f4c8e045f98bf2159c23687d708da23d22fcc1f5196a11b60cf846d00a6011447f82fd26ad1226290848888db067c3af864708da231c4aa446d8ace067c0ff857711fe036c48485f90cf6173c27888b10a7e111c431886d0f1211b47df898d0ca60a6c24346478c8e159c4b680db17fe0f04372872a92db191c4aac955043125a653582791ae9259677682791ad525562b381f50d7a1dd4395495393aa009456f4647833e3fc4323875e925310543da46478d764bfc2e79262890f121c3388646833f254c0cf89288f6b21b43da419f92aa231c0cf896500fa4eb24b2c8c708c9067e46381ff033e066c155496381a606fc97d495592a62554069814a92ab07fc4a9895510c6076c463807c92b748840a5814d20be0184440495580962c3a4a9c953118e255407f81ff0b6a0aaa4abc02515d125564a988f70d2e11924a9c0fb01fe07fc47f80530052252e2da90069293171401286a115d1033e2bb914303fe00a444080ce928f00a42dac34b067640222cac5b5083e165215ac1f507562b3456f8a9f15d22bac15a8ac0928b35ec696832b1b45250e7048f1d06563cf24a0d2ab14251fd650992ab159916965748589804a16221fcc56307f211148a591bd0ae6201c3fa85a5253524f64578a1b03d22b9a457c8af13b109961328ffe8faf09943eb47bf84ca1efa3b5c2650ed51a5e132918a8b4f09942d344e38d2e138a085c10b09c5168e13285a28bf317e427142f985f2138a0bcc17909c517de13285f68a2b145427146a184ca1a8249dc26520a105c613281708233099408c493984ca2c5a090c265024124de1328bcc926b0994510431184ca0c42498c265257905f6132817c9257099485b444b8896138a494d04f09c5248662d84e2923f2fb427141a384ca068a48dc265173124661328b1c80430994010491584ca2dca489cbfb09c5243e132892a8d230994348490d84ca26e20e2c2650389242e1328a8a92134afc271490784ca281a482c265160d240e1328fca92030994482435184ca0d4247fd29309c523e613294088f2709943c9439b84ca0e6a47bc2651f9d23d69f284e291e7099482948f184ca4642477d10909c523ae7cb84e28c3b099430e48e79d56138a472c265183d238e94084e29087210c27148e184ca2dd246fc26517a92376132911a91b7099461e48d9a366138a46ac26522b5233e132915882df09940b7478d84ca1e32465c2651499231e1328fd48e6b099439a461b84ca186a461c2651f250a6e14d84e287830f042714297852e138a14ec29d09c5) (ReplayFast.packedGroup 6 0x28641548981241a20ac3f58a7d1f8e2ac4a03803a85530df408883bf14320654290865f0e9e073c35e8a9f0d762b7c0b486b90d6215dc47e8aeb0e9a0f0466088f511de29f4154852f0c72116c32c8f43115612a405f84bf096a2d7a25fc61909c621b485644b58686470400f801101c234a222dc74d11de14c447a8701198219b422d8b5f0c3e0d0c43e94371c45116e29786b90d761ac418584e30f1250dc87e90651ef1073e22d865f039e1d3a22dc73b0c520aa21dfc111004a0efa088c1e90e9a197c3a78111204e2b7a16bc909125d079e3809316822306ec32f874f097e156c0f28111055207a4575898105ae1a7435e8a9f02d2143456b81e7158241942508557105620c441a8ffb10321e6c96c837d201e2ac436583c108c6072c22d86630a4d079e54f816906fa156c25f900f156212d40f3879f115617ec04a84c907ca44a2286c1e903ca260408882a903760df48078ab1032242fc53e44b583a214ac49780eb012a3024894804d028d0b5e08882a90cbe1d3c31481cf8e9a0b5a088c1e90cbe1d3c39d81e515d6260431e86bd153e159c25f84b503a21d340c886cb079a073c088852b125e03ac38088f50f2a2b04286906715ae293c874865a8f2b0fb48978095110a051c44084bd0dd24f3421c84fd0735073e0b4869d0ab606ec0e88795105613241f284650176073c49783ad11fd1cee32f874f0ace1d348c045278a4e1cea154c2a915991afe5ff8fd68d670fb435986bf0f6a10542d64a6194c2328c6578325194129865308ceb065e3392530c321065233da521c1ff04060a92511ca23148527e64ec89d1091e274a452c8a5050627e2143c2871ae128de5168793075d253e5cd82770512393a40bc20913c506de58f8289146d049e0db894f004a049c56640c1902e249406089d094b3367c6a1823f1aad295e1468c6494a314841bf890111aa06e210ac21515e1293628f91d894670a245198a36948f14745234a4994923a8411e8cd29493092c11f8cb29447288c767823d19fd288e1258a22948f1bd492186b4946709145194a439cfe38cc1228ca493db14c4a0544a394860a341448d38860b0c1425149e39d2a38fc1228cb08f2f467c1e2477d84f2251239bcefb1bf60cac78b464787da21b44f141df83be191c13c877d1c5519e687785aa8bcf27b451c41df9a7a34bc12281de8b0f02b40734437886e15c62b88b85065a2e922b8c32306422de213ec34d04f9135630c82a4886f304c5d48327170d07f635384d483c7017c01441cd9fee0eda07cc1cd053a012c07c85910d5e1a5c19d85430a82084c1d341cd896e033c7f885430a7e13ec29781fd08d20734236829b285e47e42f3893111e616441788279010a0e2c1c2816f149a078c22c87f485e311b42a185410a7e12ec25e84f709f213ec29784ed169229443cb8b4d07160e0c18e8369010a2d1439b8b36839b07f425b84bd04fa4b0c0e6427d8a8214bc2e693370dca1ca20e6c53f0a5e12dc0678ff103fa11a42a18541097612f40e68a49063a0a3c33c41fd83ea0d2c19d834d039b14bc2a184b7019e3fc42a0853f08d2292414783a6819f0734803837f096e073406790d6839b10dc1a58437069a07340fe843703ea150c2a082f083fb291c8d141cd886e07d45238541096e14bc39581fd039a15c45718ad104fa295a2b8c4b70ae21c542c38aca83fb12dc0fe89d48ae315c422c8c450e2a309a2b8cb410e2a2d4a0fec5410a5e10dc0fa872b148e161c20c8a4903fa1c544ed427186fe07ba0fecc4516a609c40fe85710f720a3c0424a49949229842c38a59051a2d4a530c4b713a929262a0852f0e5612dc0e68a5914922b2a52cc587051a295e59884c11691292625b80c315c60ecc5a04437949210da0e6cb9316a60734618443789da13dc21b4a5593b20b8c4db4a5196622d4c1958b3e949b31145c4832b182d292627b84ed26ba10d2493d035004a249a523c53f0a5e1182067c5430a8214fc27d852f03de167452f81db01fe033a522c04f26b127de2a184fb125e07bc0ed8905245e02a449542879e420a1c72e49eb88c63da24cdcafd0d4227aa1abc3571bc228b2455c94f125d167e1f0899b0b3e27da0ebc61d1156186c0eb4a41884210746c84a3f99e609dc6694a3d820616842274a3185123a22038c4fb09ee12f403849599462291a30bc9590512185a430c861147709dc1448e4a946f09dc64e4a3584ee0a346b249fb8c3a48022efc7ef13f50b662ef8a448437086410d801105b128ce13b8e2a946309dc1448e46945f00041468d768b6f3f6c304851d1f92011c39385b7256d28b63b689c492d719348f042378eae08da384d009005116a62d487088ea314644b546c78ea21b1a077c11501dd16560198594875f0eb41d74a2b892a404a385c2030e150db652582a684df0db413747458df61d643a291e30fe60e0c392489184022242215c19508550c4618882928baf13fc2eb48b58bc222d2513c5331721004e00780128d6f021413b826d1801004e00980110d6d288e11f8cba94430ecc1d68aa283ef0c7c0fb407180e200a250dc8ff1fe2239a507ca0f17420a0c5d44a0f851209fc6004a07a70602141398ba88cd719ac38a87131a291dce02f87728e131ad438449fd838600a24fac9fd13ea327a4fec27f0506328a4fcc2891cb927d61448cd693e3)))) (q (q (ReplayFast.packedGroup 6 0x7f45f58a11024228742aa83c508da1d344589001107e17ec2488a1703da26ca0fec0b3024207a450e855508da1d3450a875b1162211c0fe817d02d21e0a0fec3c512de24bc1f688190c760b8c2ea8a11021626ca0f6c0db0f1d073e0e0819507da4db452f9087111e0e0c10e41bd889a00a2059c0b313ae04844ed83c50dde07d43a6875b116214840de908b132e0df44e5899f039e274c24c81ed139e0d1404a80db203e296c2f48013043e18ca0f6c4990be2102443a89b6839f422c4cf899713ae154c5f589cf136e12ac2889001107a21043f58813210217c42728625084627441f288fe837b02cc492908b165d02ce4eb81210e9a1d7c0598997037a07b445541bd93ba1d34090875f0166265c1e2837d13960f344ed86f91f9a225c82586cb032207d4952899f06ca088c0de89cf012a49320dec46d13ba0eac4ed86f9132e272c7e68895111207f44ea889b013e275c1f691b70926127c4b883f913a102ce4ed89dd0df2275c1e281f50166421c7a18913136e0f1c4e9929113a102ce7e389ef032a07042bb89dd13ae276c1f6846d075626dc12788951136222404f81fd1c76275434e879f27720e0c1c4904121e202cc4e886e71646273c36189d28167222c2b188830b3202cc3da412182420f020dac75d116106ae01289d482e709b45d041579ad635d41958d24828b12944c14121836a04840e7871f0e3a1bbc23681f5028a13b427d84f909ee14dc2a1815701f200ac5998bb503b62d6413c859d010a0e2c1c28b81175a4d640d581d300a22c2c21d8bb1083e28420abc53f096e07d43cc88f708d2291446a82f1050a1ee43998c06828b081c377871d0e3e1c6409081b5105605cc12f815706a216740d88145037a13a415442078e3a1c640da882b02e6097c0ab838b039e11b415b86d5050a081a15bc1730b3a06d409081f511aa301438f871d0e3220ac0b9825f02ae0e442d3814482fb4ad450b415783ea292c2ce88f702fa055c15b87ab02c6116a0abc1f5009e055c942818884bf20ac0da871d070a0e0c525835106c105ce41581b502421c6438f871d03ea0fb42bb81c11f8e152c1548a4b04be0e0c1eb817306c2013c46185b310c6113c0818e0e86c311b415b896912ca0cac22d425f83ea20ac0da871f0e3215dc09082a9149623dc7e381c10e3a0fb4843882d229e451c1d48045009e459c081831d056e1eac2cd897f0eba1d5c7ec8a8704bd0a666f78ebb06563b8a0dac1f50d2e04840e787190e3e1c74377882b036a16741d0804927360fb41cd829906c60d840d8814c86c3242c1b081bc87370e842ce939b099a06c43d381bd909625ba0dac6ef0e3a1c7c38c81cf024220ac1d08049273607d41f683ab0e9a15dc0e08fc7105a243c7ca839b07ae06f443186231c1e46fc0758185036a26644e689a7135a26944d1875d0cea22c21d0c46d074215dc3d784d70e2e2e0415444d79f8e07d41f683830d320c748a788a9015e28f21d0c59d09ae196c4858c05245e1f2c1c6838b07060e6c49983a1230d1f2e23686d50e2e254446d86770f2b1a24458465b8b3a0fb4236865b0e2e02b41c8821d0299196e2ce83ed071a0e2c1c184cd1266461c3ca8089012a058c260865b073643b425e88808f2b24cc2ce922f07360e863ca865a82430e8438c879f070e27dc0828121125e07bca0d9155277113365cf826d17450e8617d869103ea1c740e7893107421334348c273149513360fa88f7154e09cc47b8279050a1eac4a6812911aa33221d0c46d040e09cc15b879f1aea34941c1832b1ad509ce1c2879e840f11b46a08a4b1a3e0cac1c58d34839f1c740e7871f0e3209cc103883484e709fc139820708da13341c5808505f62e8c8c386910741133613f820708da1334056892b0e630bec36a44cd88da0bec26643a1866624ca0e7c27f04e611b410482070e321c7c38e81cf0e620e341c5808507420e0c09f914f12dd1cc60e7846d04121c7439884cd027e1f5c99a896e899b081c266473188da08243e544cda2fe0ca48c343a19746461c1cd83330e6237da0e7c71d051611b410481cf07160e0c26683a0839f081c38e846d0412073c3e5c71f070a075c4b744cd82b21334843896e899b07d40c287cb099a46fa41ac46d0f3e0e0c1c281cf9c860ca40e7482b8eba0bf240cc93f13291e9e0da820e8f3f24bc3cdd08703dd1e56260816388da058c56f89d5210e2fc2398c1f5251a4fec39845b38b6605f44f9478b82d211e23c4ce931bbe0cac734475392be00944c0473b8bce428c01284c88cf727540128bf0839f1e9c14581ce8cc7171c817465b9cb609b4724461f84de43ba30cc67b193233ac1998c90834f451c2ce416d834e05b2293ca39133e179c902450d92de138685184c903d20f7a264c9cb044a26da25ac8b3050a1e2c1418d8911f211b41a8838b128912a651083af1389116e5348df6856f09b447c828503ea23dc2368a6b1a460cac6ad838311aa23cc10d8369056d0efe236875f0e9e1dea1d0c1cf066609cc69141cf84e6359a033c06721fd02d601480b518fd04460e7875302222772154c38507160e441d041cf93ae044608883bf14320aa432f874f039e1af454f83ad0d762b7c0b4855b0d3a2bac01d82091f8e2ac419b87e50fce1fac41984c709c2219453e42a9877e197c3a781cf0d762b7c34e8aeb0222) (ReplayFast.packedGroup 6 0x28a41c190c106fa044411c89ff00da06e2088c0b308da04445ad812f12f105ae17f87ba825f421c15a885703cd04462368b650b8a2ef40b581691c0237ac11d8dda802b00ec1e28521016611b40fa86af200e0a6c00a8383218204bc3a78b650b8a28a40d988ab05f2119414a811126ba0f4426c8bbd02d605a47008c95048237aa088c03b016600541c190c1025e04443a7429581660df429081f504724cac00c935b27ed096e801868a836704540d98014825f0054097811503670e0c0abd087125d04be01d80b3002a0e0c86081f506fa0f1414a90070d5e421c232815703ea401c357812e82af36347b780391e1104be05981e71b260d4a00ac03b078a0a5414d81f5200e1abc059837d02ae00541e885ab03621b3c458874f025e06cc12d82a1007219c46cf42a18ce23c5212dc6711ef506ce6bb8f3100723be2097c0b3004e261a00ac15700760f1414d86af016611b400a812f022a00ec45e892e802b055c01d83c5052a0a6c0fa90070d5e02cc29081b30e9e005436793310b0a1bd20d9c0b308da1cdc4a281b31fa600e43e18e1d0b063d1201cc039014a3f4c22c82a083670294059846d1efa38a443f8fd282af00ec1e28295053607d435780b306fa14841f6846d0cbe28a43f98157036617241e888070e6e25144a190f1014a16b4306825b1fba1f4c19a88ab11420bd41ed8b5a866b02cc236812f928a04bc4a141578a4200ec19a815703ea401c35783d109b211942b44335807607d41f685210fe617140598a29078a0a6c23684eb177a05a40d985c926b61824403876521e216b422583350e5a15744024335888e1da20d9c03b02af02cc088c3c505361a3a061c111116100ee0fa803b01660df41e088d511e624c433c403b818602cc23683c10076149c1048157070a0bf40d9415788da0f042938209007602cc1be90c11d02421c071815703cf27744e583cd132d055e0f481e7078211b42938209007602cc0fa90c1210e3a045e38bc517820df44c285210756285c50f8a0d0a1605a43658de3035a06c458481570472205c71f86e106b60d742848335080e20dc3f241e78166079a01dc0c301660d4451c803b0d9e43148eb435187821c0406180b303ea11b4458811105d243041c1838505fa1b54391836c85cf009452a85e6843702cc23689e31f120ca467441578a4202cc0fa858f0b3244dc32340c381661c0441081f507da467c1e08157018614843a2846d0436041448d8919140212243bd838312f20f3c1b290fa843702cc380882107da467c1e08157018614843a28a2906fa11b4219845707160e1417d877b1402421c119896f27fa185410484c90e8e23ec7434157818602cc1be846d03ea1abc1e0821b12621df40b8873681870f0405987970e0220841a880c306ca0e44500892e818702cc1be83ed0a421d143cb870110420d4c0618a29032a07042f3815705f628049d6823305cd0d4e56680250fe90b9e236820905ce0d940ca873b14a234ba173ca7515822aa45638225079600941ed8d4c82af11b410480b30e0220841be83531156041406082e702ad0d4e059870110421e5c1a9836514020e469588a1086cb1fd47bb83650186127c5f882cf88da0eac0b483e7059e155a1b2c46d14322b7c56681bb02d21d2c96b435387da14843a280b308da00947a1818315be2b5c5668ac102d215721a8c0b307821c040fa83ed0a421d14514837d133e0d442d585070d9a0d4c1c8836482af11b40fa8156872311b410480b30e0220843cb81f507da14843a2837d0722273c0c182fb1156041406082e702af34cc10d893102ad0e464ea89d107ce1064236820906fa148452889af08fa13243aa93fd1c690d964cf846d041207d4119931d079e1324719821b02e20ea21a8c46d078207d44cf820901661c04410879711e618247738351139e27544eb87f50afa0f9c741435181661c0441087970c0607d447983ed0a4228a40e0836512363e6c1c183850bea20442d6835106d90d960e0819507da11b47cd81b90f5e10ac48e83830e610d864e6896e86a319fc4f643458a221b1a195c74f05e31d3486042b78b121042154c2a919fa3dac20f8f7085530aa467d84211ed90aa620e86fc85330c4c0144285896e15944fd42799dea09dc790426d84da19dc26f426d9eb619c4790425f8d961b1a03bc18509a601da121c92b0371088e3e6828904fe3c9a110c6d504421d541218788844326e4124823b053107f669083331aa907b6667827918dd077e10481de81cb0394098813713923192059c0b30fad04864f789b7137a2772072c131026e31d2059c1f507561d3405980e5032a418431140e5824202cc1e281f507da1bbc23683ab0e9a24bc0f6875f04424a94290837d0aaa07a45068a1d143e03943658a1703fa18d485e889b013e088c50880950a2a297457c91d8844724bc1f691b90dce25c41fc87f483fb048437783c50ebe236449741ed816607b41be875b116207f456b82230c6a081e5588a19127e428c83e80f50792081a111cab1143215ac1e3893f214641f407a863b040f1e8429541fd81661bbc49781ed143225bc0fa875b11620df455885210aea2fac560893f214617c41e481fd040e497c1189215096e2c2491742079dc2199476c41fd8e7e29cc76741ed925e04841e286ef03fa07b432688d883db02cc0f4892f0dde)) (q (ReplayFast.packedGroup 6 0xea497a874307b500e601d81b1002a4c9c08a86e90dba0df429080b303ea0f140339403218243141c2808512de273414f80d70fbe39ac1128039014a38e201cc46d0416292401c80a58cda30ba01ccd511fa6029401c87c71daa3f943548fb281af02cc28689e3198e092c772408583ea4a941b04067878a06b40d88015264e1ba41be8521016607d4033896f010a4a9435689cc810b0df400a83db12de0f140d893270dd2148405981f5018622c4325922706720f3c07189cd13c6215c0f482911492287c50682c908e5019e08a81a5016607d41d58f4308fa078406186590c460acc74b8ee91a2632b402d403b83ea0fb400a803b23c61aec1be8521078223c403388a10a4e11b4104808501ae05a40be40d787b60f3c26485f8810b0f6c5bc8b7b1bb2083c0f380e311461742033c1f5002a0f0447883ed23c61ba435d837d0d3a11b41d5815f036206b458482310a4e08244e683370fce20cc03381c1210e4eb41c281de80cf0f6c51181e701c607a489a8a168077005438d87210d761ba41be852103ea0fb403388b1078223c404289f300760bf49cd80490f1a0d8c32c8486810b030c1f688a1016611b41ed82fd0d8a25d41748c3880cf005435886b90dba14841f6857521ba299c434871b0e4207d41f68387070a0f0447882fd06da45fc033854b25ea3e540cb819311024f42033c36d08da02149cd8933064e05ca01dc0b301860bf422b401581ca25bc00a80e506fa138200ac15700ce00541be80d7007605d206bc0b308da26144bd83fd0c2900ee06b80e502ae019c00a803b078a02cc1be852108da07d40bd832b0e9e1fe41c283890d9e234c0d881ad067224bc08a81b3039e181c2e381fd048e086c1948ea31d623b5c14f80391aa9086e7538e9d1d6e0a7c01c8d4883fb38f43888aed158a2ba42558e36839f1d3c53280b326621fe41e283ed103a073c71e871115da19cc71b41cf88da091c0e7832917c63ac4331829f08ca1a8c76e41cf979e3a9c331829f08ca1a8c75c41b3993632dc1948cc482f703940ab8067002a00ec1e280b306fa14841f68a290fe6180c30485c5100e43c449783ed0b5a112c2718765254a0a9c05d80db0e5a2bdc00e82cf177a278429a83db057905d6033803b0a420fb45b287f30145035e0598067002a11b43bd80e502ae00ec1be852103ea0fb44b780d70aea1fcc3ef8e6b067208943aa817506660c9c75e41759be60ca46f340d7925e02cc236877b078a0fb41df85c51452180c30492a5100e1d9487884e30b5a0a9c22580bb01ae036c3a8872d15ee05f400e82ce81cb055c033801500760f14059837d0a420fb423693dd01ca0efc3bd88a11452180c5b285c51156201c01289ef21e22ba457585ad0e1e112c21683e315ad0396059803b27ba07040ca857702ae019c00a837d0a4211b40fa83ab02be039484381cf1e864db40ba89850c461b842bd898882eb02cc9ee83c503ea1d3c2e28bbd0c124a9448980250eca1cb4088c55d15ad0396059803b27ba22ac0338015078a11b40fa83ab0222188c0d8891d13160a7c0728274822315dc01d80b30a4207d41be833927ba055c3a78b650c1206c4088415780ce005401d80b306fa14840fa85ab0da21b3c0ab88ab02f62d942e28175036606c47e4892f03e627bc5748aeb15ae160437c83e2836702cc1be803b002a019c0fa85ab0da21b3c0ab892f0076019c00a817501660df40fa85ab0d9e05ec2e28b650e9e1b440ab88ab07da402401289ef0d862ba45758ad70e1e0f8c2164175807602cc1be81f50b561b3c0bd85c516ca005403386d102ae22ac1e2846d0eca01e40ba861913fe088414f892f03e61cec57487550e2207f40e38df282eb02cc1be81f50b561b3c01d801500ce1b440ab892f016606c40bd837d03ea16ac36785210076005403386d102ae22ac27f833902e905ee29080b306fa00ec00a806703ea16ac36886cf02ae13fc236877b036224bc19c821b0bcd055e059846d02ae1dec0d885270466086a0abc3c50166096a033c01500760f14059837d0a4207d41c190c100ce16ac9fb826f02ae05ec84381b304b71d3c0f0d2a50d1d06ce059846d12f2038c0f3897703d215e450e8a1f1422447c24f817d206e284a0bdc1070c3d05d60888b6482af0e0c0ab80b306fa07d403385ab012a187a033c03b01660e0c86081f506fa4c241c68015078a1484033832b116205d468281590b26166c2d086cd0c1606b40d88f9b1012195c0bd825918bd05ee4b7892f0a420fb405983fd0cc6142417f840f053e0aac6c987f482eb00ec1c18067065611b400a80b3070625e41c589b5218207d41be908701c6079c1358857058637d471f83331dd505ae0718555016607d413590fb10ae2d5c16585d480cf00ec1c183c500ce4a943cf41118b8a1d94012873b00f20fdc57440678c1200ec1c5837d002a0f1429081f5054e019c02688012712117481b80db08be05d434c892e80cf00ec1e2838b002a0a9c3048521016628a41c190c103ea0df498483ed02223fbc4b9884502ea05ec682852d0d9a0ff40d681b102d62d943b281b31f1a03f403341b3885a31f403c812f829a22aa088c03b078a0e2c00a82a70c1207d4059837d26120e0c29083ed0222035406d80dd0dc224bc0ca81e104b61f6a088c1f500760f141c58015054e4a3430485210166) (q (ReplayFast.packedGroup 6 0x141d34297800a0e7a14ac0051b6d0a460028ecc850f001467c4281800a370a0a8c005050205446c04281851a27c213fc2830dd505ae002816b17b509ee5608025139d09d60128ad6836b00140da874d1fd509ae28e86012055088e2229300836b09ac11181b482fb00140be82ee8447088c1354273800a2442111c00504462184377866f0bbd09ae00286a50445096e00282a4849b001417d82a4848f0874497424394fa00944db424190be0eda111c7770dca23d2110c0050e0207041d2421d8f0223f210dc9c5004a2a7a10ac0050dd21bbc392420fa3764f6c8d2420d8386203a105c20b000a083412685c2841b001410682411d9a19f4763420d800a33e433e8cf2841700147948ea919ae19f41a441fd800a441c73d41f5800a4654791823b1ce9006e002801a83c70f5c3e0405b800a016a0f0c0c90539077e20c8c5483bb237c14b41cf800a463c002828704f60a0469d41c7800a15f443041bf91b605320d9c0050d4a232c01e41ad800a1bc410640a38286443c463843880470014392874f0e0e0bf400280a30e4a1d3c3678743119603a4463890100463fbc5f78ade8147001417e87250e9e1b3c3a1846306561f7c1ea8e6b14e6028c13b918c834b0ecc4ab418985120a34599417d800a28cc2ef40a5800a0bec05282a5031202b4495817c8313001405282fb054a232c344417d8c12180c0c486f309b201343a840a5800a0292059c6ef11be1b8430481a502fa19fc09f93310165069600286ef0bfa000446f86e10c061a940d681a50456135438582230b5228b419782831cc506b600286a50e4a18d4345813f0c3a18d424282891d323a3c6d6871503590006002800083130014377860902fa19fc17d8143027e06242318cf91b863d9c7af882711a23d620c4c6ef0dc205f433f88df0c120bec09f93310166062414487151d31062600286ef11be05f433f860905f604fc0c486e1266202cc0d2861d090a1c941448e8f1b5a06b62378ada834b0a2474b40b3800a062430e84850e4a1d9421681a515b62ba454984930165069600287250d4217120c4c0050e4a1a9443084630afa06063898ae882fb001437788df054a02b4467417b800a1c942b44175879e0ecc10a4173800a2444479864303fe17240b985fd10b60dec19d80050fee0e7c0e083da82e7001417e864282d709dc1468d688087146c84e8852806b010c01a416995be2b542468aca82c74354382415790c6417a094c1810ada0622072c0410152078a06bd3bd22d64ee2064c14305f5031627990f681731bbc74740b39eba0a2474540a585f603a2047c6d324f1021625a8a2e80cf0ab414682771ac5016e3ac872480770f1c383808280734f2c65440358a321d9a00ad2990a7e42a2002c7d706fa00e400280150a4202cc23681f5068647041c583830022064c860924b00761aec01a83c100b6494c49681e7187208243d4816902c5016e236836d138224cc48c84510f16079a01dc01503ea00148e08011249602cc1c190c1032600641c583430072148401d83c512de1ba40dc809503c21d3c458805b053e1ffc0338997139627744ed8211136d019e0598067038e386a033c0b321f605ac2f88f1480b702cc1e281e111621d3c0fa82a7090e04f47fc8d03079e167c1588856807724bc01cc00503ba005201ac1f523820f041c582fb120e0db2002c015000a00e429081f5013a4c9c01881b8800b00e400a86e906fa1484059846d03ea00ec033808f0cbe02141e08005172e0ce43bf8e3f0e7624ba002c0850072001449780b303ea0eac9ee8622800b06c401d83c1002a1ba4033808f010a197c01c81a5016602e40028d431962278c4978129114d00160028c771b3e03246ab400580b616f40528cc7000a04a4125803480b73b946888129047a016a052c5bd014902e600a86e906fa148405981f506722d84325899316ed029666381290189021604280a5016614840fa837d0aee0ce40ca808f00ce00e400a86e907da11b49ee88ab16ca1714216802513de1cec5748aeb0df20f8c56b9087070a383c05c81b12012227c02384650e5a02fc6908d2f064e352205cc65f03723f2462a876500f2319c65e88731965029601d83c0811f00e4181806700760a9c01c827280cf019c042c039125d019e01d829f0072005437486dd06fa148405981f50aee0f0419c80670d1e249a033c5e70aee07d41f6846d1096273402088512012270c9dc8ba1037e0194014403b80720bec348803907da00ec0d8892f038221449dc403b807600541e2871b0e4200e4290892f0aee06547ca824280770f1401c82fb002a27dc3cc828b04fe154201cc06700720054a1786af029d00e6033852107da00e4450803b002a1ba41be80b308da0f1404783db014a1b1404283ce814b02cc3a792a50d5a26fa042c37d0a4207d41f680391142023c1ed8015007625bc1e280670dd202cc2368b970d8a0f8419c88571096278c1488a4905860212047c03900ce023c29090f2811f00ec1e280b321820e1401c838702ba0fb4421836d254a0df42909403002a019c45086e912de035c23687df1cd608940428dcf1a5e38e433681c713b1021667483271bde092c64740678a4207d41f68039114200ec00a86dd06fa02cc04e808f011206bc41d815d043a0f14421825d06da4a940a080b916ba14fc29c8545089a) (ReplayFast.packedGroup 6 0x254449852521a627e4061873b08fa3b7a1e3c9d706fa27bc13d82e713ba0f1c06189d90e0a0ffe1ff883c878f275c13d849f07da0df40ca852108ae0f544ea873b08fa0f9c7694183959a044e30689408223188c26381131f8e422c7a19087266a090c56b83c701d60444293873b030611d449e41138002131c31184510226044613d8623145a00042638701075a072c0e4845107da4f8c56f90650a2a4a941a381108a2b114438093e3127a030c0a28d98822728b41d68113012a0df428f82151f922b5c103c93d127e18ec10344c7945a00041d681c90c46157c22883ed004a07a4380855d022624f406184a50c86142c812883f0bf6131c34e835a8227025428f92a511de14540a685651812044c911455d84f6191c06192a511de159450b855d068e2852323c27b0e02423c321d3e3142d18f604a827a8c4728b42d283b10001187e255827a8c330bec14745e7887209ea1c5ceb305cd01563c280548657111487a827a85730ae4195429f853e0b4c1c541aba0ca0f9c0d542e785ce4244329456b84ea274a173c2e70c3111ee03c852685cf0b9c845827b0ea64dcc5738243183603ac0818ad71456207c409847b14710b9e9b9827b01860f5c2b588af05ce154c31a85d50bcd18661eb879a8a47089429344718c76124c2b085d510de148c40d84708bbf03ac239852684f72b0413d88ec868f1d749528347211115c61bf8264899b1bbc000442d80820114074424983ea0b0c124838a86671b941ab42f585ea0ccc2ef432f865e0ce2052c0e901660292197c32f065a38a219cce9906520cc46f14113885a044a132c75b2182099430c86cf07da0ce437a87f30726096c27284cc86731d6c00093730b3a0fb430c874504ca1d6c860888d0c3e4dcc516880d0dd223a432286490dae1b3c2ba8339125e25bc311884b139a15c45c746238fba44940a7461f87264c4c12d426587da18643a2875b0d9e216c37a88e926e6099425489e484cb118c4f2826503651866290875b0ff6167202dd1e300b5185e4748615919a192432286b4833306640c9831c8c1b27440128acc8c071d741d745ab8db643e2264c3c50af611bc2c24397827e0bc426b8203015a055a178d3dd0a550ade0ab859c8187030c15b425183920e5a061c2510ace1d342d580c284a3030c264825101862b34573874d15ae4f7417883c713ae28640dd8a7d217e064431e859c84a3030c26480c304a20bc41e389d913a226dc30186350e9a274c9ee899701ea49d4412859d0fa20df44e5884f133d09460f482b70e9a174401280c304a2282a301c2b701861bec3a690da89930fb415b874d08d34374208c64f0ca211a21cbc1cb1a410ade15b874e86bf0a346a7425184a208dc20842518822180c3a688b107da0bc41e3825113a20e5c2ce899706fa25bc1ad90dd0d721ac440e89b70992274c07a847484a30bc41e386cf08c61d3401281c903d216744f4852112de24fc11282e304a20d7c3f687f10bf61ef489a869d065e311a128c321064a44d441887bd0cda0942301d1570cf5104623186030e9a4f7450e81e908210e8e5a38272856f118c1d1837f145a0adc57483b113ad0ade1d182b706fe28b423186038762104215fc1a9057d17e6380839f020909fe13f800087730a3468d4005800a0ee2063c005018d09b6002826c810b00140424279800a09e22fac005146d09f6002827c8bbf00144f543bd800a0ef22e8c005196917260028a42886f001421b42ef800a0bba2e1c00514c116f60028a0e80cf001403345b7800a266a2d9c0050d7d0d5e002835689ab001426a45ab800a491a2d4c005140d169e00286b6846f001411b45a3800a16da2d0c0051435167e0028a3e836f00140db4589800a19aa16cc00505b1128e00284a28b0b00144a74583800a27d22c0c0050bbd15ee00288608af30014513456d800a258a2abc00512b1154600288a48a5700144a4450d800a263227fc00511cd00f6002803c89e700143df44ed800a1fa2275c0050fa913a600287e289cb00143b544df800a1de226cc0050e91135e00286a489a700142d1433f800a0cfa0bcc00502f10d1e002834688c7001423140f1800a03c208ec005023913360028920896b001448f4491800a30a2236c00517d111a6002887c88b700143214455800a115222cc0051981115e0028726817b001405e444f800a1e4a1aac00506a911360028c0c889700143ce4447800a378221dc005275d10ce0029364885b0014475442b800a3e82074c00501d1108e002930a881300147f543f7800a23921f0c005259d0816002820487ab001493243d1800a238a1e2c0050c2d0f06002922a877f001459a43ab800a26721d4c00517e50e9e0029160874b001482643a1800a2e9a1cfc0051fad0e6e002906e87230014411438d800a33321c5c0051c610e260028baa870f00146c14385800a3b1a1c1c0051d950db60028ec086cb00146bf4361800a3c7a1aec0050e550d6e002872486a700143944351800a36f21a4c0051eb90d0e0028f24866f00146c24335800a3702195c0051d910ca60028e7a864f001473b42ff800a39c217ac0051c310ba60028f5a859f001479142cb800a3d8a161c0051d510af60028f20856b001476242b3800a3602158c00518d90ab60028cf0854f00146d742a5800a35b2150c00519ad0a7e0028da68537))))) (q (q (q (ReplayFast.packedGroup 6 0x35e41c3831f021236741988d2b06d2498c2c9919c82130c7c1a08369265503b6183829680d30bec14e86191aca18441c381ff11560c0c32f82631af206e415b8d9d0f864c9c4018f3f1a56028407683231a3a28b4034810905461c22131c2fb06ee0c7c1518262856f1f840fd8611070e06e46ce93271a560c8c0a98309061a0d642c5921516c208c46398d1d00ae00bc053800a84fb4cbc9c38d9b23aa3472131c2fb053a0e1c30c8d650682367438a85b9076e1ff43b78a031f3d090617d829d115604dc6ca422f85f60a741c386191aca087c92585930b5e367438a83030cbe28b47cf8331064a21648ce8d7913223f741b4835906ce35441178d8a845718441c380450f921dbc100809d043e36742d7887684030e1c1008715069a3672100c31f0f8a0c5c1db838683db107c13d41c5881609ea0dcc3250b721c54120862c83670b9c4588265043a0526304875b119a1b3c28e94030c2a1b040a48a46835f04fc5bf8445060646f47cc416f84b6050c13940e3818e019c51a841b084207b2055c84b0a4d01c603887410106231c05586890dde1a2a055c8cb04b5020e463807101c602ac02680cd02de1a0c03880e301560134041854902860e44293853d0a8614d436f86f1033205f417789fb09520704511837b02e905be071804d00e211640b78527072e105c10040b384561a1437480b282df02ac06640e38e8201c2041c07101c6020c0ff820302de1a040d981c711f906b60be8526810701c43a080e307c2020c0d686810c9a231c17d81b3027e071c17883c514fa16dc07a8a18835b01c40b7c5492229020e02680e300e2152429e85430a6a08ac7e089fb0b560c440a1883b010624d417b40e380e21524463825b01c6152429e85430a6a0712071c6452229026e178803c80e301c446381af01d20e440d686830d0209cc274875b0c3a119c293856304fa06e42c883f1023205bc131827b049a0b64242801701364cd41be83db0946038c0e9839c84fb149c85d82618e6a09320dcc527118e1a0c23684e904e61a0417d811508a2197c2018419037228b42548209064e16c42e985f310aa20a425982d90282240c17741b986fe149c13982030d061a0417d81b904c20dec13e8935049909f60a082b6849b0bbc14482ef08da0a343158c648373080c131886d232e0ccc1878315126a490c2d641ad835e0e4446380710372080c30e8527040200f423184e908ce158c14481ad08da1a1446e800f049a0fc41bf827b1246108452b424d86fe100c30b852b0b8a2efc0f289ba835b118c101885b035908561d985a4840328b4254820908c60ca20dcc07104e506be03884f0835b14ac20b84a88357134436441278a3a4ec2038c45f009a117403881271ab2231c0d5861b04b506ae29d8541027e186c0da857b03561a0c33f84d7099212142be85b6835715ec0a181b70a4e05f42c0842104f603140cc84f50a3e221a0ccc20124be067478d4127918e0134269804d1f820932038c127019e16f417d8127019e16f427d845d08be13bc9d68070819f12dc0678ff080e3117c6ac8537096e12f427b84f909f601342de85a90056050c101826300e222042c889350b3a4ddc201412788ba117c2a58a95145a23dc29382090712180c20483ae820f041c0f792a508b603a4083875d06b61ae4358870307da0eac0d68215070209f434388ef097e0dac1b8839a820f1d741ad86b90e060fb408392a5068e03a4993821f013a00442448b28820f1c0c45585270a421d741ad86b1145a0eac1828273024e09ec03c8107035608541be8199086e497c0d74199833206e20d7c2ef243a32841918c8c83570c141398127020e149c38188ab04f601e43ae835b0d761ac45168c55161216cc10a837d067a08c4177921d194e06ac49741078eba0d6c35d8703020e2bfc3ae8703145a0eac290875d06b6116436e821506fa06bc81d8437125e14240ed90df0d09049e455875d024d0c16381875d06b61ae4993821f013a0854182900710290c163ae835b264e1c0c04e852711561aec516827b1fe216cc182807903f10cfe17c88ab024f049c49742f985f2174451642f9863e0fb42d182f90c123f7c342844f0366118c19f89d713a6108c4e8848d09d208ac51d4127824e0df40374127843a168c2b5824301e6045443584750c7e27bc1e5852707c64f0437b87cf07221dc43068127223106ae30681ab04f5051620b8527132e24bc2ce818302220f1c0a290c2878f16941e68527125e060c3a68a190b3a15c41e3827b0dce20f47fd8a1f06fa28341278818879b26cc45843c783060df43a683c713ae27744cb89cb12c215ac59189b6878f0df43a683c7156228641bf81450437194c0fb821a878f060c1be874d004a287c5068961142a2c8c40c41458eae0f1c1ff8b0d03061d744588145078e110c1e683cb103105160a284a5091e258456b44438d96060c1ff855f06b21d74458874d078e11f422186370e7246b4103447d87fe0f1c23e8a1503d22b5a23ec6cb03060ffc2af875d11621d341e3896104f611f450c8511200a18e440c447d8e9a163449f43ff86b21d744588757078e060c4eb89dd03ce1b2c1ff84a50e9a45dc38284dd04f643344b089d2878f0df44f7852706fe0f1c3a6875d11621d5c23a933509ce090a23ac9dd004a2baa1e3c37d032a060c2908111078e) (ReplayFast.packedGroup 6 0x1a4455401b80ba22c4136801b037e0274043405d810e0174002868a80bb01740df825a80bb017404340a1800a000204ec8df04b5021e0a788ab010e027415e812d0549027609c812b0565021e15082ad02660ac203dc34d060100c62938463077a0a1c12282908037006c33b86650685006e15e8667069100160438031000a050c9528683006a01c40634005806201ec04385c90a4e032c00d813d011202644ae8005014219f48fe809d17ba02f2050c68906860cd489882b8800b18d4344811d22620774002829f04760b041534099832a00ba00dc0310a4e01ec00d86ef0132297405080db21ae00d2050c8c70069026601885270196006c03d809906fe086204cc0310a4e032c00d86ef17ba172403d80db01a229341e880348037006c078405d918e237c01a403180f6021c0188041125e017406b8195120a1a0402080d5048e09540ab405d80f624bc01885271156021c02e88bf0a3e026430482e902760b3a04cc8bf0b9203942f6868923aa045c124894b13610176455809900ba0af204cc13b024a0a52018c07b0132012401889a08133149c455807b010e24bc123819501320384066815700d21a0c14e81af05dd026600b80a9005d01ee03d81ee80d301a404c407b814e149c06380cb00f61724043874d01da1674344882d0142082c3b1814c81431b7c37880a081db029c0768527018e032c03d85c902ce03dc0a6859d01fe16d442140f7814e031c29380cb00f617242ce861301a2055a076c0ed0a4e029c06380cb00f603442e480f1013a1674309806310c600ba076c527014e031c065807b00361bb42e4859d0dbe028200dc01b071e0532065c42d009603c400d838f179101ee05380c7019624542e480e7034602b412d84e50b4e237c54a859d005e13d4282850715f210d403d40cb918e01342c3825a818f149c0438143254a04fc34086830042245448c80350f62013417780e70db208c41b780ad105a155c1e284c903a62852053c08703de036c06980d90b3a01c403e819f014e050c3418034814f149c2e4825b10c6076c48589030035021e37780871156047c181826c810f22c4377852704da029c21d8491006a1ec417786df0de2179404388c51e35029e0a1826c814304f491080410aee034442188631896019204ec1f504920e1204cc2bd026e0a82034c13b026a0ab202ec12306a1015e15e82cf08360d8201ac439018e09ea017d221115900ae4db830305fa149c4ec82db01b600ac13d802f0be2030c4eb86350c7612ac28889d31212410c4ed8407236e210440990aa805708dc17e830301b6275c01a80c3022a26dc29389d9117222dc45d82db13b600ac4e9805702162752015c575060622e47d3840b0282040c367851d225200ac1f980fd0326167202cd2e30c9e3e9c0a0840b0aea1b3c28e8fc90056176439e91290dc6181c2d683f321e2056c07e40578a16114424c831b204a17bc41f85fb0c4211941f284c30e2a1a7c06582b2806b153c84f89d4805f276413d80c313ae11c42ea89d30aa624244ed400b93a612644eb400380060bec463800b028610e413d80c7005e00d420e827717ba3c3201ac003118e0bec0058143087209ec063827717ba3c3a019c567085500be00182fb0016050c5ee859e8017000c46382fb070e36440058d65005e31cca1487d911aa17342768d9d08a61c546ce8d91070e00cc1a58d2a8067057c0e484c113ce2a9c565402f80060e1c017893111e234ac6ce8331283a2712017c33b0006231c6c88d7906960d34695816d1b39002e1c3827700070a741478d650c2200bc8038d91000634740058c73008a087c6ca858f08a648646a8822b0459002e147829d1aca000c68e80a7005e401c6c883dd03f60e1c02c8033006a35e479f87c30f8a002c18b81531a564c9c6ce8715064a0eda01ac29d0006347402c8035022a0a3c6b280a7005e18441c3830700ba042402b8d512496087c162822d1b3a164c3e383310f0e467407b836703a6362a02ec02f1459015e0278d2b00220e1c1988d9d23820d9c1d383550dca23ba01ac28f053a35940018d1d014e00bc8038d910b760f7430881fb070e22ac0348d5101420b1402e822d0f861edc7f0803518e608bc0198011009e002c695816106620c8c1f58d9d1af201e48e08359044d00d614e80691aa202840178387169e03e4022809d1b3a0c941988d791a5609bc0d8803504cd000e0179007053a015c181829d0cbe365414e802f200e015c6c885bb051e359430884530c5e216442e8fdd1fc221ec639804500be026479f841900060fa202bc1411b2a10e46398a4104f500be14e80ed1aa201a4952802f1a3a47546ca8d9b0cca22c2017c29d01da354418f828f1aca07ec1c380a7037235e479f87c30f8a1f8418b83b70e2a36749938d2b02a60c2418683590b1648541188c7300ae00bc00541b9853a03b46a882a3063e0e1c1478d650682367438a81b91b16073413e41b9870e08a42f28d9b039a0e52076c31f01424a94147829d1aca1844100822d04ae466468e8d9b1b16365407681b91b3e19cc45841b9a716040c2ce40ed916219cc6cf938b0e7e0de408183da814328b4151828f053a359430881ff048231cc100822d1e7e3474050805f128e49a2034c2fb053a0e1c30c8d6500d2362c13e87c5062e03b408483b70e1a1c541aa8d9c8213)) (q (ReplayFast.packedGroup 6 0x8c33784ea80471bbc011827e803b00e400e80c304fe1bbc039800f003613ac21c81ec803b01cc007801b014a4bdc00e403b81861b8c13f403980e6003c00d80390dd210e201cc27b083e1ba4275402183d2051200ec27b083e13aa00dc2830781000e952809b00b61a0c0108039000609cc065841711a9000e04d859d00b61a04952861d0006003c0a08485003611ac010803908ca026c04a827b12ba00741a8834905a60ad2001c01b08d64a9401c802100b61a0c340809b0cbe0454001835f007605041dc828d1b2e0b4c4ae403b887209ec14680a2800700e402d86830136000c13d811b0871000e00d92a500b61a0c01d828d000500ee952861d0042016c01c84650d02026c210841b014e0504242801d8fea106400e401ba54a008402d80390d06026c274846d0076167404a827b08361d7400d837f095100ee23684e9001e10e413d84210836029a01cc02100b61a0c95288c704e600e40a08903014100e602d92a5118e008401d8189077e09cc03886830a4e00e402e824d126a021c034405d80424a9402d88c70d0209cc30e848509d201c404d859d012a00740c1403b80b61a049528021118e09cc30e848505b213a404d805d08de285456b81e913a500e64638273008e0982010c05b0d061a04952813f000a00e403880bd027e016c34092a50d0603240028039118e01c401d827b018a01342d480212022145c21e850509fa3c6c0d6402180b64a943408683027e001401c88c7019200842c781ad06de08ca01dc04d083210042c88213036e15ec21087ee8073032405d843904f600e40578bdd0076000a01cc0c9087209ec05d803917ba000c13b8cd0807310e413d8a31051200e2057c0af0842106c1448ca6815f0a247428e911956209c6d4403b8842106c13b8cce8043016c09f92a5019202ec3418681013602bc010843904f600ec068800301ae037c16a8cd50592108478840d7887209ec64384210836321201dc0af0042016c09f92a501921a0c340809b0c3a084c24285990076245411a80d70a4e2f7495280c900b61a0c010843904f604fc34080e1190e37141688187083a36c201dd2a5015a186c02d8005013602bc064813f0042180c516807f0c3a080c03e82ab08c20fdc2b3830f126a05d417b803a81c3016c00292a50042187404d81d3018e062c0a240d7887209ec06f8a7714f2122c643402180b604fc34092a5118e01c4026802081a30f142c281d305aa2812010c9190042039c36c80ad09920f142c282d514f102be95280c900b61a0c05788c70aae027405ec04d0b0d02be15485e6814f0a3463740a38006028c63885951b1d028e520841b18dd016e95280af014e026c0a292a50136028c05e805b075a105c51640b383d22ac202dc0a30136016c1ed89b713960f2404d859d254a02bc05389d11172028c05e852708ae0be41bf89d504f60f5451685f507ce082473e405b9172016c057c09b015e02ca063ca1d0766265a05ec527001e118c90a84e1052102ce051852701364a941ed80b3001e118c26c8141242a0a040e983df052102ce051809b254a085429389dd13b6265c4db89cb0b8a0842057c5710b39028e1be80a2814f01c43ba839e8147167404dc0a30a4e4a94057809b0d021a0c5ce80bd018e13a4059824d0282017405382d8818f4a94057809b0c3a080c2bb813f015a4cd4537905f0382055c30d838109f62f5c06c804d01a2152a05ec90314de24d2059d2a50146026c341846d0d022e74293824d028202f42b5409b815e028c95280b31f8e04fc0a08903007a13a4007857d0136428c4eb835b04a20eb41a7876c81674a9405781c10c3a028c2bb9335229e417c1cc818d09f614142a584830a9a02cc01e809b028e13a42318409050a0d6c039857d13ae1d4c0b4869d0392143c15f40b381664a92057c0a3254a09cc0b7813f036e15ec05784d7038e031c13d84210b0219fc5ce84c915ad031e05192a5015e135c17c82f0815f028c9528273027e0f142bd816f036e149c3408683173a1614264858102fa29e41258421059a0b5413d8e4708720dbc04e89150461028e95281ff033e031c02581e1027e24dc051891501ce00bc04c800f0b1e164417380af034220e432e84cf0e9a1d740d283bb02422742063d2a5118e031c46a817111e6032a063c34d018e050406b819f01f24a9446392f704f60384072817301c503962bb861d2402075a070cfef02f603463ae943b0ad1031e0ff92a5028e0114068802f0132031ca0f40d183fe003406840d792024a92068c01702ad032e21c80e304f5031e28284f5118e238421a40bd89d20b6423780bd047e0a3469f40bd88de0a346a940a788de15aa04ec07109fd020e796841f1e6500d60a388aa80370d9414582fe801f003c2668034801f006c17d801b001e020c4638463013a0134002858709ad0276231801b001e231c0418273007a1a0c04e806901430934293409d8a4e12dc00d800f118e118c01e8683077e09cc04182ef126a1cd4043c11906ea0dcc18c840080d31cd408c9010801f02840348087118e0d6c45887570e0214341ae84050a62159404e846d0cc20174279800f2692468204ec8c11dce003c274842709e612044aa4087916244ec463827309d219bc332846d00ba171c2ec84f3168e003c8ed87ac80d31b94000405d866e0a2c193401b8036) (q (ReplayFast.packedGroup 6 0x17fc13d409587ea09ea049c3f104f50236302827a8117180413d4085886209ea039c42f04f501a6045827a80b3023413d4055812609ea01cc40f04f50096206827a8047147413d40218a32224200ac9e30d2a092c15d4001800215fc7e38000802711d40344011892a3dfa000c527004600944978021010a08940008021004600942aa80850036004400a857107b6004c50f86cb164642cc509827b012a451402c843f01b6028a011c0210036000400a8a19004600542b88000804306ec059801b000200540f48011079203d40c881d50f4a2274010857115d5008631f940c8003000449e4011800222c4010827b00e6015400a801103a200e2008c015010a004401cc40b228a24ba008c0150a4e0894205801b0a3e087423a80390d960f2c45582e10022183405f86091fb64f343618047242a007c25e89ab0fb61b7c6ab401180364b8c00886350add01ce010827b0ab201ca042c9ef141901ce0008ad704ea026a010c021010a005400080730ae22b9a039c021010a10640398001013724f40f48a15119225aa042c419161a01ce17384748043008402a402380460dfc10d40218e5e0084012801b00e602740fb8a2d06fe0052039c001014900e60018866804310640398a190072008405082d6807328341e588c90e5e0f6c00088b1028a24bc2228039237a031c4be852306d901ce00088b1002a07a400d872f004602740fb80bc80ab2b5c13a896c802b006c00a859d000206cc23a4015800222c400a80230139013e349869b1c1d00562ce89ef0ea6094c293401387960f2450f401181d603cc7d3856a80030004012801b018a004423a8fb7112e412c51c940708e646bc3a94011802222ac172800105ce147436785770cbe1cec1818c1b089640fc5b090df1796195428440118002422c00082e7043a15dc008915702ee009432f85be80230004012898115be05942ad80c5031e0b9c008873b002a013c5db801b0025013e28e93cd086a01cc1f28084802b1cec012898115be059400d85e90027004c96684548027026c6f7866f1bd9004600a82e70cbe024400682e704d608e4008802513022b7c0b28ad7043a1cec0098051254e013c21c884d07461b3c37787428027147400d8ded1bea02bc3778012802b0b9c28e86cf004a087400d8103081640f47d280150a621cec53981950d3601544c080910f0a2b7c0b28fc901371bbc6fa4001800207a404f80c500020f240c881bb013623f456690bf15ae03243ab84688193197c2df809f818a000404d865f08a2027c23c81e9125e167411b809d0036428c1038ad7259208c41bf8a9f0d4e0ec41c186e50521028e355836c813f1c1c0f483ed079206440f28981125e44f42b184b7214e0d8c13d81bb0cbe2b5c163891680b3028404f4001828a286404d80c50cbe24bc11b852705c608940f8896700020bf4063809f242a0b0a000c0db143200040a3814b242a01640e580c880b3051c15a80950c3d00064648a190cbe2d8405180c903960ad4255884704f6016400040c99192006c32f8d4f1aae12ac423805904f5028e16181cb1a8d027e063800e8137031404d8a1f028a006c50c8fb71136027c0f8896703e622ac2aa900104f6232432f8451214e11e481288470bbe3e9a04dc3db0036031432f81bb03220f2404d8a091f6e226c3d181e9125e075407580f515ae11147d3914b090a09ec111926f2692182c51c90a30be23b3a04dca0900363edc31c889920c621c40f487f50b3a24bc93a8ad70036032413d80a3013503264b0837f022103164f780b3141901ee02985cf21ae468403d9006816b09644584043896e14040218193016a09ca061c01b04fd0306668841b0842333a05dcf0f1e1a10746694083887209ec05d80c101063372060c41b0842336a05dc43904f63ccc66f841d1e5d028605080ba80cf019c887857a817b0dfc51640b9817208f43778ede81771c041a986e506b902be4a98499091e2b32053c9d1094e275a052c0231161028e13d92c709422b32050c567004622c42028629022502762d289da8137158429340878952003a042c50f0352131201ec01b06720cbc17a4023810e02143ae8023007a1af41f6809b0969021e3ae803d0145021601e810700461af40018293053a06d44d5809c807b1d7401186bd0036021400185f902d605c401e4085803609fc486808480471d741ad401b80461d3438093e30186102405080870006118c1ad85d11fbe495c516827b014624341d6801b13aa0f9c4e840a38ba20d6c00184b500060d6c35886b9164e138a050c0c3010e000c011874d020e0d6c2e888f101d1021e0618023010e041c3a68409135609c41ad83ed01360276110892e813710241ad86b10d72041c185825d23460a4c271887922821a3405540878186008c13883ed08ae1d3451688ab08c60eb4043839f020a26dc06089d513a20cfc16f827b07aa0f9c17d8d6e810f1c0401140699412287a02ec115125d00ee28f827a8047030c011826506f600ec32f81b30b39016e132814905cd00ee06185710047008c0c0846280730fe42d04023804626ec01285c4804707a42e2401d81d200742c1825b015a24ec48589390b92256c106859c803b03a400e825b015a013407384d3013a22c401c803b004500e612d80e91196121a011c0e9003a096c056804d01ce1544269809d1162) (ReplayFast.packedGroup 6 0xe406d80250b2e0a3c07c403981b6014c01c808b01c2116c3b98313038611542ce408b8166022c06d8025152a014c2e780cf03fe03d40e18089019205e4014809b0ac602dc900408b804a00e406d80b300a6173c0ff808b013650a407b409b8ada4bec14c408b80a607fc00b80df0b3900e605980db152a01d40ff80cf00a6009404d8563015a022c01c40b381b61d02056d071088a294c41d409b804a014c2e781ff019246ec03480f51076022c01c811f01ca1672045c0db03fe038414785c125f6055a01cc6590245009601280db09e100962e781ff100e02b40128a9500a6033c045809b09e20a7409185e1024e00e4062837f012d022e02985cf011618c4059408b8b9e07fc40380ad011502ee258849d15ad02ce38087070ebe152429981ff0bae509a056c5cf00a61d8406440a7815a0332015c5e7018202ea000c0010055002e000800a813f0004053408f8002079a040c0010bb501f600083ce80ef00044e9406d8002272a032c00113a90126000895e808700044db40318002265a010c09f020d007e01180c48033000400c88b107da008423280fd200e09cc01889c50a4e007c0248043028609742f88025015e008c0628447072603fc03480f5034e00a2021c049003e1b44293803300320084232900704e613c43a088b10b36163c1f693370d92132c2b183fb0166110423385f10a7211240cc806d00ca0494014804302ba006c97a86e5028e02d47c3406d8002002c3194049804211942cd858f006606ac010846500a2163c093801f01fa006400086d10dea00cc015875e803f0084232858f07da022c024801f00a2049c06493590ac6119c29c9137033a40c2024c001138a008423290070dd200f6377803c806322c40198030804300644588033004200c6313809c8043000400c88b10b1e036c06e821f0a4e0bb401080310bb2179446b84b113ad00c600080191162048c04585dd095e410c4db92ed13a5008606d80ff003317f40a28a2d0b36163c019802100620abc024806d0d9200f41ab8681003204244d48b6c803301dc297852d028a28b4024858f00420abc2cd8033006201b4364803d0d020d5c2cc821300062bd409e857b01ba26a42938b6d003101de0a28a2d0092163c01082af0b3600cc018806d0d9200f4340835700062bd423080fb0a7e14e406e852713522db4084813d0033006408186328033166c00c8415011e0c72036c59b0b1e00cc2b184da80930514010803100fa1dd4036856308c214e4224859904260a6c024859b0b320fb40ac8d05025200a40ce86b280db00840188599028a084c03e8775251a0a6a031c023017d00c601081450b1e01340188063030a032401d802503620312031c021028a00c4293800315ea28b405984d1027a01e461681b100ed00c6293804d00062bd451685990b1e00cc1f68031016604f403c80ef03f2020449481028063401c516859b0b32163c1f686c9019200f41ab80250d0226a443685ea804305140018af5145a163c232900700621a14368802101ae149c41789a90bd60094064813d217618ca010c031028a119480387410006166c2c78033003e06ac2c78051024e1b4451683ed004200a425e815902aa0e8408e85090b8611ec01240218b1e049c368859b082a17ac03189a900da0ea401080c90189007e232801f08924b043c84031828a1194803801b145a00cc34080310b36163c21981ab074900c62f281450d021194803827300e2006c516865f0b1e00cc12e8393138e0524093851921760144988832f0061052600085e30bc2166c2c783ed23ca00cc45a84b707f61f6c1e7414581fa163c2fe81230bca2bd417980010246096c46580db0a4e235c4eb849b13a503f60a2846481df00042bb80fd01de2daa09ec4970279051680380e88067159c21580330dca02841f6839f06b61bfc27887750d761ae440580dd22f6077c0c2812710da064c0a440338002271400d80a107da37c4019839f06b61bfc27887750d7249c440580d501ba049c4368433028a03240a440338dca00ca0a5c03b0a3603220a4c0252871051e2a385390a7e0e4c97a90f8828b0fb40ad819d2381050e1c682cb1c4a0cb4749414180aa0164014411581ea0452068c5310a8a0d72000c0010486034209fcdcd1b56092c645413d895a2b5a09dc5d9007d04e653e800113ad04de01f85dd0bb2410a099c3b313ad04b6072812e807300e403280c480eb01d4107412b8d1e22c2092c06513bd048e24387948243027c458411f888a041208ec0650a12040c051411b9162027c085411984ca22c208ac0db01f1044e05080db25c10446072802e821f172c064410d8ae222c2085c1c5017d042601280be820f008c0e280c4820b07142414103822a19a2066c1150199025e08a80968203045408640ff822a0c0a07ec115021d03ee08a82fa81f3053c45540f7829622aa048c091115501a603488aa81eb18f445540db81b622aa06cc0d9115503c609f88aa81db050c45540e7820222aa072c1031155038e07d88aa81a7034c4554089811222aa070c1411155000e00188aa817302e46e340df8382078a06bc01b09bd016e1ec805a818f028406340d1800224fa043c0a1010d032e05084a88193106420140c5887a09ea05fc43504f502ce1f7827a815f0fcc13d4091812209ea051c42904f5027e304827a8137)))) (q (q (ReplayFast.packedGroup 6 0x140c27b80a31e3618ca006c00100ba000c3a0846500020034975813d015e003c53e801100c2076a008c00125d62b5c07980050006149c029803d1aba2bac31f813e801f126c03b400d8002003400b832a801b0014001805304e602c401e8001027a01ec080806b003d00260008055000a025c001c00500120004006813d0032035400185c901ba01bc03980590282064c017805c801b00f4001801502560044006809d00021b9436f86f10a4e15cc007806f00ba11340ca850908fe417a00cc03d0006001400a800d0032009422e825b0156009c016817e804f000c0028019004a003412d803d015617948ef84d508ba117c00485c9000204f404988490382017200cc009007a00042f38017895a04e2004c03d00060014006800100ba005c00c8027004a002409a8082804f02ac1e98a72803300f400180150256005c000806f0032022c0d8833280330014012800100ba00f4001806f01aa03742e488630a42417c08b805f0206042a00ac015002f001406a80dd001608144319084802b002c00080270006004400d803d07ae00a479d866f1e6d0036001803d0245000e000806f000a0034293829d007a0004001803306fa0dfc00c8233002a09543198139095a126c0108076802b000499a805c80070014006829d007a00ac00581950aee149c00d803d0a420df4539801500ce02f40d8800320be0cbc08b86dd1449003602a8000800b000407d800d0096014401e85e700e20164000800507da017404c890b08c900360258051007a000400680cb0c82015a006c04d0096006c028803d0002003400b808300ae04cc256847700ba0114037883d032a070c7fd80430bee27bc127801308960f5c1e140178c820002006c04b00a200040068017019a1192022c0450082073a026c0110139012e00082eb009a12bc04385510096029c13c404d810e0004031804d014e021c031800105d609e405d804d000201d408f406380020bac008808904f2127403181c50c4e2b6a044c00105d600f404190bb014e021a031c03d00c5021e01e80010246054422d84af11b6047c05d403d80e2021c2938011013a000437481210dde00f403c8588810f149c00d800105da00f41be86ef0112314479b8c4f1a1a021c1fe80b8807b06c41bf86e9017a4d7401e4089800212c409c40878002443c07d805280eb02a4066407180de000202dc05b1161008601088b080ab197c07f405180e222c2023c38b116100fe4b588b0806b42c445840338d0222c2016c64d116100ae34288b08053197c3af4011800201bc1bf8032801f0b84021400b80ba0002002c05500dd000e25d84bd03620dfc05e837d063a10da000c00b001e000c01480051162149c2f88001013601dc32c8010800b001423285c7001e000c005803f00322a5403a800f0006002c00282fd00a604ec01680298052003c001800b000a11942e38136805300142328445015a003c00188b10016001401480470056149c4ef85f10f1e043c0d88143017900ae46380248053001401a80e50016293c3c7854d0056032402880292086330c2ce4029800a293c2a6801b001e000c45882db001618d401485268057001401a801b001e000c45882db0016163c2e785271f3218cc33280298baa04e200ec05f01c6451c014400f800a003c04b400b800a007404b80030056038408f800b00021962033c1fd0521002e015801b01c2047c00188b1000202d4033800b1f05014e0128464805700ac195801d0a4e000c00d80530bce00940438001016a3a5c689824b1f0d021e001800100cf1d7c08980330d7a0342029c01d00560cac0028465004a024c016c6ef0036149c0018001016a317c62e802d1d2e3ba411e8d128057149c00188b10086000432c8013023e111407280eb02261d3c239859d06fa01b200ec00f00060bf2007c00508ca231c0744005800a003c029802b01b6023449b801c8057036c050802b0139014e007800501b6014c46f855080a7003c00280db00a604bc470801c80a7036c06980d91216021c1f6805301ca039c01481c30b39003e00280db01a6036400180f101da22c400783ed02ae031c033800b023e12ac09c40678086019c9758077013614a2033c8dd00cd001606d80a1013a0014015c6271161001606980db000601c4044802b1216036c03880d301b20012015c00f010609a4015408991ba1a22002c0030a4e001404182dd00850016001868f000a032c1f681570b3a02244fe4097812e119200ec01d0196001406140ad8826039c2414097804a03a2042ce8f1dbe08fc7c0406180c2065404b40758b8e01d404291a5003200fa04dc0430c7601da045c39304b501fe0f5803080f702c4039c05f0201014e09c849300ed0096803837f004a01242ce807b0086060c00d809d0a4e07fc1bd89ef04a6004c02d8625116100e600188b0804b01cc1478025067615e2012c0390386009454a80cf20ee014a039c0390386014c06a825d08b5014e2e78053029607fc0148197076a050404d80c8807301bc0128053019e07fc06d80390116000c22d830b04ba02b405980b700be1dcc051808500e601fc344859d07ae066c08887b30fb502de06d808b000603e2059c0db0072022c0018115015b014c2e780c9015a052c04d40ad81f2017c4ef409ba696498c81b403981b603dc06d8003007200d2045c0db0e82) (ReplayFast.packedGroup 4 0x60c0058039002e005403b80e5001e0024020804e802b1c144208813107a206c24f801521ca03ac31a812f084a048a00bc039002e000400d83ed014a016c09080810c6a1e5200bc00307da039400781052442010403481bc80070004001800b00da060c01c813901f203dc052809d0232004c365801700ee039403e8019093e0d1200bc001002604e400d806d030600365918042800700e400680010272060c07c80f702a2000c24f80e5003100360008017003e04e400d807705460fb40c1803901f203dc0758015003200740ec800c803f00e407b80e5082d006607a859c802f00e4074401582c612e2008c07f0271003e01c812c801b00041f6805b0026006c052800f00420032007c0010026006c1f6806901220444006c077010218fc021400b9f8e15fa001c001000500260728046800f03d401040058046046a001c183091a01da000c00b00e200140048003012e149c003803300a61d0400d803d00024ee48ea808502622962003c00d00120004293805d00de003c03c80072176040c5fc8010800f00140018451195231c41568d09000e00dc3078321042d00460ca80050006014c139874100220002007c001001a0174002803d00de06542bb80030a4e014c1398741065600ec00780c5002301ec0ed400f800a000c0298465007a)) (q (ReplayFast.packedGroup 3 0x18940004005894a0006000800480070df402440018002027c00140058002002c009801b0086001403b863f014a0202002c0010086002400580130306006c09c80050e0a20f47fd800c800b000400d813903060024001805d032a071401a800522ee20f47fd80430016004c006c0a506fa0274127806c800b071409c857307da142c0328005012a1ed2005c10d001301bc00140078002060a001c0010016060c036801b0272001c03b8003001a004a001c10d0005001e00080030272002c03683ed03060024052803f000e0274009808f093e144412f400980060654072905e8007167400081390092144c00d800307da) (q (ReplayFast.packedGroup 2 0x10c812883d1036002c20880768003000401880430036000c036800f0a4d000e006800280030704021800d0092006c9dc8fc701d627bc0008526801b0044003801b027200142899177107a3fec0218139001a3f1c4f74015813a00260048006800311cc000400f8b1a0002006c98f0001002e93a80008013) (ReplayFast.packedGroup 1 0x5400180012122004a001c0070062000400983ed003604e40028009013a455c3ab90dd00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34294 : (runProg 6 (evenMask 217) (s34294,get4 s34294 0) p34294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h54 h78 h84 h87 h92 h93 h96 h104 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5212 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z6458,Z1780,Z1780⟩,⟨(R u124 Z2662 124),Z7231,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1109,(R (R (R Z5549 u32 32) u87 87) u96 96),Z1109,Z1109⟩,⟨(R Z2043 u104 104),Z6739,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2875,Z7467,Z2875,Z2875⟩⟩,⟨⟨Z333,(R (R (R Z4572 u32 32) u96 96) u112 112),Z333,Z333⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5864 u112 112),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u107 Z2237 107),Z6860,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7599 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5016 u32 32) u96 96) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6182,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u49 Z2490 49),(R Z7003 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3376,(R Z7836 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z5296,Z934,Z934⟩,⟨Z1856,Z6530,Z1856,Z1856⟩,⟨(R u54 Z2736 54),(R Z7282 u104 104),(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z194,(R Z3980 u78 78),Z194,Z194⟩,⟨Z1138,(R (R Z5613 u32 32) u96 96),Z1138,Z1138⟩,⟨Z2061,Z6782,Z2061,Z2061⟩,⟨Z2953,Z7496,Z2953,Z2953⟩⟩,⟨⟨Z360,(R (R Z4752 u78 78) u84 84),Z360,Z360⟩,⟨Z1312,(R Z6008 u104 104),Z1312,Z1312⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6903,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3203,(R Z7654 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z5080 u78 78) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1514 93),Z6302,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2515 113),Z7035,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z5382 u84 84),Z995,Z995⟩,⟨Z1890,Z6634,Z1890,Z1890⟩,⟨Z2809,Z7411,Z2809,Z2809⟩⟩,⟨⟨Z263,(R Z4168 u78 78),Z263,Z263⟩,⟨Z1158,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1158,Z1158⟩,⟨Z2175,Z6801,Z2175,Z2175⟩,⟨(R u124 Z2987 124),Z7531,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z385,(R (R Z4828 u32 32) u96 96),Z385,Z385⟩,⟨Z1342,Z6066,Z1342,Z1342⟩,⟨(R u109 Z2323 109),Z6944,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,Z7704,Z3255,Z3255⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5113 u78 78) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1554 93),Z6345,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2531 49),Z7142,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5468 u32 32) u96 96) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1990 u104 104) u118 118),Z6710,(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u54 Z2841 54),Z7432,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4415 u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1207,(R (R Z5775 u32 32) u96 96),Z1207,Z1207⟩,⟨(R u43 Z2214 43),Z6826,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7558,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z469,(R Z4913 u78 78),Z469,Z469⟩,⟨(R Z1382 u28 28),Z6124,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2339 45),Z6964,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,Z7788,Z3317,Z3317⟩⟩,⟨⟨(R Z775 u80 80),(R Z5158 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6392,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),Z7200,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,(R Z5234 u87 87),Z894,Z894⟩,⟨(R u43 Z1789 43),Z6476,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2671 124),Z7237,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z172,Z3874,Z172,Z172⟩,⟨(R u54 Z1113 54),(R Z5570 u87 87),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2048,Z6743,Z2048,Z2048⟩,⟨(R (R Z2889 u104 104) u118 118),(R Z7474 u104 104),(R (R Z2889 u104 104) u118 118),(R (R Z2889 u104 104) u118 118)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4583 u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1275 u29 29),Z5962,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2241 107),(R Z6871 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7611,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),Z5023,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),Z6206,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2499 49),Z7008,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3390,Z7848,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R Z5332 u84 84) u87 87),Z958,Z958⟩,⟨Z1867,(R Z6578 u104 104),Z1867,Z1867⟩,⟨(R u54 Z2750 54),Z7292,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4012 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u118 118),(R (R Z5663 u32 32) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2065,(R Z6787 u104 104),Z2065,Z2065⟩,⟨(R Z2968 u60 60),Z7503,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4764 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1316,Z6022,Z1316,Z1316⟩,⟨(R u45 Z2310 45),(R Z6911 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3208 u118 118),Z7659,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z5084 u78 78) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1518 93),Z6314,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2519 113),Z7077,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R Z5391 u84 84),Z1002,Z1002⟩,⟨(R u109 Z1925 109),(R Z6654 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2818,Z7416,Z2818,Z2818⟩⟩,⟨⟨Z270,(R (R Z4214 u32 32) u96 96),Z270,Z270⟩,⟨Z1162,(R (R Z5761 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2180,Z6806,Z2180,Z2180⟩,⟨Z2997,Z7536,Z2997,Z2997⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4860 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u92 Z1346 92),Z6074,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2327 109),Z6948,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3262,(R Z7722 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z683 16),(R Z5120 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1589,Z6350,Z1589,Z1589⟩,⟨(R u113 Z2552 113),(R Z7158 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1097,Z5473,Z1097,Z1097⟩,⟨(R Z1994 u118 118),Z6718,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2846,Z7439,Z2846,Z2846⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4476 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1214,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1214,Z1214⟩,⟨(R u43 Z2224 43),Z6834,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7565,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z478,(R (R (R Z4942 u32 32) u84 84) u96 96),Z478,Z478⟩,⟨(R u92 Z1388 92),Z6142,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6970,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3322,Z7796,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z781 16),(R Z5172 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1754,Z6402,Z1754,Z1754⟩,⟨(R u113 Z2617 113),Z7206,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,(R (R Z5268 u32 32) u96 96),Z906,Z906⟩,⟨(R u107 Z1827 107),Z6492,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u54 (R u49 Z2688 49) 54),Z7247,(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩⟩,⟨⟨Z180,Z3880,Z180,Z180⟩,⟨Z1123,(R (R Z5577 u87 87) u112 112),Z1123,Z1123⟩,⟨Z2053,Z6753,Z2053,Z2053⟩,⟨Z2893,Z7480,Z2893,Z2893⟩⟩,⟨⟨(R Z351 u87 87),Z4600,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1283,Z5976,Z1283,Z1283⟩,⟨(R u43 Z2247 43),Z6877,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u54 Z3169 54),(R Z7620 u104 104),(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩,⟨⟨(R u43 Z531 43),Z5032,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1500 93),Z6224,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2507 113),Z7017,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5373 u32 32) u84 84) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1879,Z6594,Z1879,Z1879⟩,⟨(R u54 Z2759 54),Z7402,(R u54 Z2759 54),(R u54 Z2759 54)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4084 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1150,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1150,Z1150⟩,⟨Z2069,Z6792,Z2069,Z2069⟩,⟨(R u124 Z2973 124),Z7510,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1326,Z6034,Z1326,Z1326⟩,⟨(R u109 Z2315 109),Z6933,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3220,Z7672,Z3220,Z3220⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1538,Z6322,Z1538,Z1538⟩,⟨(R u54 (R u49 Z2523 49) 54),Z7088,(R u54 (R u49 Z2523 49) 54),(R u54 (R u49 Z2523 49) 54)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1011 u28 28),(R (R Z5433 u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1943,(R Z6672 u104 104),Z1943,Z1943⟩,⟨Z2830,Z7421,Z2830,Z2830⟩⟩,⟨⟨Z276,(R (R Z4294 u84 84) u112 112),Z276,Z276⟩,⟨Z1166,(R (R Z5766 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2201,(R Z6812 u104 104),Z2201,Z2201⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7545,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z406,(R (R Z4864 u32 32) u96 96),Z406,Z406⟩,⟨Z1350,Z6092,Z1350,Z1350⟩,⟨(R u45 Z2331 45),Z6954,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,Z7771,Z3267,Z3267⟩⟩,⟨⟨Z724,(R (R (R Z5149 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨(R (R Z1594 u29 29) u32 32),Z6366,(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨Z2575,Z7189,Z2575,Z2575⟩,Z3543⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1101,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1101,Z1101⟩,⟨Z2017,(R Z6725 u104 104),Z2017,Z2017⟩,⟨(R u54 Z2853 54),Z7454,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z309,(R (R Z4560 u32 32) u96 96),Z309,Z309⟩,⟨(R Z1223 u32 32),(R (R Z5788 u32 32) u96 96),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2228 107),(R Z6850 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7570,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z485,(R Z4951 u84 84),Z485,Z485⟩,⟨(R u92 Z1392 92),Z6160,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6976 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3337,(R Z7803 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z5178 u78 78) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1769,Z6418,Z1769,Z1769⟩,⟨Z2647,Z7212,Z2647,Z2647⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5272 u32 32) u96 96) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,(R Z6510 u104 104),Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z7264,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3884,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5609 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2057,Z6762,Z2057,Z2057⟩,⟨(R u113 Z2937 113),Z7488,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4741 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1293 93),Z5994,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6892,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3188,Z7638,Z3188,Z3188⟩⟩,⟨⟨(R u107 Z548 107),(R Z5066 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1507 93),Z6294,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2511 113),(R Z7026 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z988 u87 87),(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1886 u104 104),(R Z6608 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2796,Z7406,Z2796,Z2796⟩⟩,⟨⟨Z244,(R (R (R Z4150 u32 32) u78 78) u96 96),Z244,Z244⟩,⟨Z1154,Z5680,Z1154,Z1154⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6797,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2983 124),(R Z7516 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z372,(R Z4798 u84 84),Z372,Z372⟩,⟨(R u92 Z1334 92),Z6050,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2319 109),Z6938,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3236,Z7679,Z3236,Z3236⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5107 u78 78) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1544 u29 29),Z6338,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u54 (R u49 Z2527 49) 54),Z7117,(R u54 (R u49 Z2527 49) 54),(R u54 (R u49 Z2527 49) 54)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,(R (R Z5464 u32 32) u96 96),Z1065,Z1065⟩,⟨(R u54 Z1962 54),Z6688,(R u54 Z1962 54),(R u54 Z1962 54)⟩,⟨(R Z2837 u87 87),Z7426,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z286,(R (R (R Z4382 u32 32) u87 87) u96 96),Z286,Z286⟩,⟨Z1174,(R (R Z5770 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2205,Z6821,Z2205,Z2205⟩,⟨(R u107 Z3042 107),(R Z7552 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4871 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z6110,Z1360,Z1360⟩,⟨(R u45 Z2335 45),Z6959,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3292,Z7781,Z3292,Z3292⟩⟩,⟨⟨Z767,(R (R (R Z5153 u32 32) u78 78) u96 96),Z767,Z767⟩,⟨Z1617,(R Z6378 u104 104),Z1617,Z1617⟩,⟨(R u113 Z2602 113),Z7194,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3550⟩⟩,⟨⟨⟨Z160,Z3845,Z160,Z160⟩,⟨(R u54 Z1105 54),(R (R (R Z5544 u32 32) u87 87) u96 96),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2022,Z6733,Z2022,Z2022⟩,⟨Z2859,Z7459,Z2859,Z2859⟩⟩,⟨⟨Z323,(R (R Z4568 u32 32) u96 96),Z323,Z323⟩,⟨Z1243,Z5839,Z1243,Z1243⟩,⟨(R u107 Z2233 107),Z6855,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),Z7577,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z499,(R (R Z5012 u32 32) u96 96),Z499,Z499⟩,⟨(R u92 Z1442 92),Z6174,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u16 Z2453 16),Z6987,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3359,Z7824,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5188 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,⟨(R Z2653 u60 60),Z7218,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5222 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z6460,Z1781,Z1781⟩,⟨(R u124 Z2665 124),Z7233,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z165,Z3866,Z165,Z165⟩,⟨(R u54 Z1110 54),(R (R (R Z5550 u32 32) u87 87) u96 96),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z2044 u104 104),Z6740,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2884,(R Z7468 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z335,(R (R Z4574 u32 32) u96 96),Z335,Z335⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),Z5954,(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u107 Z2238 107),Z6862,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),Z7600,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z5017 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),Z6186,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z7004,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3378,(R Z7841 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R (R (R Z5317 u32 32) u84 84) u96 96),Z936,Z936⟩,⟨Z1858,Z6532,Z1858,Z1858⟩,⟨(R u54 Z2742 54),Z7284,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨(R u1 Z195 1),Z3984,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,(R (R Z5615 u32 32) u96 96),Z1142,Z1142⟩,⟨Z2062,Z6784,Z2062,Z2062⟩,⟨Z2963,Z7499,Z2963,Z2963⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4754 u78 78) u87 87),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1313,Z6010,Z1313,Z1313⟩,⟨(R u45 Z2299 45),Z6904,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u118 118),Z7655,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5081 u78 78) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1515 93),Z6304,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2516 113),Z7036,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z5383 u84 84),Z996,Z996⟩,⟨(R u45 Z1892 45),Z6642,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2810,Z7412,Z2810,Z2810⟩⟩,⟨⟨Z267,(R (R Z4172 u78 78) u112 112),Z267,Z267⟩,⟨Z1159,(R (R Z5757 u32 32) u96 96),Z1159,Z1159⟩,⟨Z2176,Z6803,Z2176,Z2176⟩,⟨(R u124 Z2988 124),Z7532,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z391,Z4831,Z391,Z391⟩,⟨Z1343,Z6068,Z1343,Z1343⟩,⟨(R u109 Z2324 109),Z6945,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7711,Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5114 u78 78) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1563,Z6346,Z1563,Z1563⟩,⟨(R u49 Z2532 49),Z7144,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),(R (R Z5469 u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1991 u104 104),Z6712,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u54 Z2842 54),Z7433,(R u54 Z2842 54),(R u54 Z2842 54)⟩⟩,⟨⟨Z296,(R (R Z4430 u32 32) u96 96),Z296,Z296⟩,⟨Z1208,(R (R Z5777 u32 32) u96 96),Z1208,Z1208⟩,⟨(R u43 Z2218 43),Z6828,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3089 124),Z7559,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z471,(R (R Z4916 u78 78) u112 112),Z471,Z471⟩,⟨(R Z1383 u28 28),Z6134,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2360 109),(R Z6965 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7789,Z3318,Z3318⟩⟩,⟨⟨Z776,(R Z5165 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6394,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z7201,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z5237 u32 32) u96 96),Z897,Z897⟩,⟨(R u107 Z1815 107),Z6484,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2677 u84 84),Z7239,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z174,Z3875,Z174,Z174⟩,⟨(R u54 Z1114 54),(R Z5571 u87 87),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2050,Z6745,Z2050,Z2050⟩,⟨(R (R Z2890 u104 104) u118 118),(R Z7476 u104 104),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨Z348,(R (R Z4584 u32 32) u96 96),Z348,Z348⟩,⟨(R Z1276 u29 29),Z5970,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2243 43),(R Z6872 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7612 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R Z5024 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1497 93),(R Z6210 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),Z7011,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3412,Z7852,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨Z959,(R (R (R Z5335 u84 84) u87 87) u112 112),Z959,Z959⟩,⟨Z1873,Z6582,Z1873,Z1873⟩,⟨(R u54 Z2754 54),Z7398,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4068 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1146 u118 118),(R (R Z5664 u32 32) u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2066,Z6788,Z2066,Z2066⟩,⟨(R Z2970 u60 60),(R Z7506 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z365,(R Z4766 u78 78),Z365,Z365⟩,⟨Z1317,Z6026,Z1317,Z1317⟩,⟨(R u45 Z2311 45),Z6912,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3209 u118 118),Z7666,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z593,(R (R Z5086 u78 78) u84 84),Z593,Z593⟩,⟨Z1519,Z6316,Z1519,Z1519⟩,⟨(R u113 Z2520 113),Z7079,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z5392 u84 84) u112 112),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R Z6662 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2819,(R Z7417 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z271,(R (R Z4216 u32 32) u96 96),Z271,Z271⟩,⟨Z1163,(R (R Z5762 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2195,Z6809,Z2195,Z2195⟩,⟨(R u43 Z3018 43),Z7537,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4861 u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u92 Z1347 92),(R Z6078 u104 104),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2328 109),Z6950,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7726,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z685 16),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1590,Z6354,Z1590,Z1590⟩,⟨(R u113 Z2556 113),(R Z7160 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1098,Z5482,Z1098,Z1098⟩,⟨(R (R Z1995 u104 104) u118 118),Z6720,(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z2847,Z7442,Z2847,Z2847⟩⟩,⟨⟨Z300,(R (R Z4554 u32 32) u96 96),Z300,Z300⟩,⟨Z1217,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1217,Z1217⟩,⟨(R u43 Z2225 43),Z6837,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7566,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z480,(R Z4944 u84 84),Z480,Z480⟩,⟨(R u92 Z1389 92),(R Z6148 u104 104),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6971,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3324,(R Z7797 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5173 u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,Z6404,Z1755,Z1755⟩,⟨Z2626,Z7208,Z2626,Z2626⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R (R Z5269 u32 32) u96 96),Z907,Z907⟩,⟨(R u107 Z1828 107),Z6498,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z7258,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z182,Z3881,Z182,Z182⟩,⟨Z1124,(R Z5582 u87 87),Z1124,Z1124⟩,⟨Z2054,Z6755,Z2054,Z2054⟩,⟨(R u49 Z2902 49),Z7481,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4616,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1286 93),Z5978,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2249 43),Z6882,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u54 Z3173 54),(R Z7622 u104 104),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5057 u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1503 93),Z6226,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2508 113),Z7021,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5374 u32 32) u84 84) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1883,Z6596,Z1883,Z1883⟩,⟨(R u54 Z2760 54),Z7403,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4126 u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,(R (R Z5668 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2072,Z6793,Z2072,Z2072⟩,⟨(R u124 Z2975 124),Z7511,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z369,(R Z4792 u84 84),Z369,Z369⟩,⟨Z1327,Z6042,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z6934,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3232,(R Z7673 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z606,(R Z5094 u78 78),Z606,Z606⟩,⟨Z1539,(R Z6326 u104 104),Z1539,Z1539⟩,⟨(R u49 Z2524 49),Z7098,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5435,Z1042,Z1042⟩,⟨(R u54 Z1955 54),Z6678,(R u54 Z1955 54),(R u54 Z1955 54)⟩,⟨Z2834,Z7422,Z2834,Z2834⟩⟩,⟨⟨Z277,(R (R Z4330 u32 32) u96 96),Z277,Z277⟩,⟨Z1167,(R (R Z5767 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2202,Z6813,Z2202,Z2202⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7546 u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4866 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,Z6094,Z1351,Z1351⟩,⟨(R u45 Z2332 45),Z6956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3272,Z7775,Z3272,Z3272⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1610 93),Z6368,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2576 49),Z7190,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u54 Z1102 54),(R Z5530 u87 87),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2018,Z6726,Z2018,Z2018⟩,⟨(R u54 Z2854 54),(R Z7455 u104 104),(R u54 Z2854 54),(R u54 Z2854 54)⟩⟩,⟨⟨Z310,(R (R Z4562 u32 32) u96 96),Z310,Z310⟩,⟨Z1224,(R Z5818 u112 112),Z1224,Z1224⟩,⟨(R u107 Z2229 107),Z6851,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7571,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z488,(R (R Z4956 u32 32) u96 96),Z488,Z488⟩,⟨(R u92 Z1394 92),Z6162,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6977,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3352,Z7811,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z792 16),(R Z5181 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1770,Z6420,Z1770,Z1770⟩,⟨(R Z2649 u60 60),Z7213,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z931 u84 84),(R (R Z5273 u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1849,Z6514,Z1849,Z1849⟩,⟨(R u113 Z2725 113),Z7271,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3885,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1132,(R (R Z5610 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2058,Z6779,Z2058,Z2058⟩,⟨Z2942,Z7489,Z2942,Z2942⟩⟩,⟨⟨Z356,(R Z4746 u112 112),Z356,Z356⟩,⟨(R u93 Z1299 93),Z5996,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2272 107),(R Z6895 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3191,Z7641,Z3191,Z3191⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5068 u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1509 93),Z6296,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2512 113),Z7028,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R (R (R Z5378 u32 32) u84 84) u96 96),Z990,Z990⟩,⟨Z1887,Z6620,Z1887,Z1887⟩,⟨Z2797,Z7408,Z2797,Z2797⟩⟩,⟨⟨Z247,(R (R (R Z4151 u32 32) u78 78) u96 96),Z247,Z247⟩,⟨Z1155,(R (R Z5753 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6798,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2984 124),Z7517,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4803 u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1335 92),Z6054,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2320 109),(R Z6940 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7681,Z3237,Z3237⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z5108 u78 78) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1545 u32 32),Z6340,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u54 (R u49 Z2528 49) 54),Z7137,(R u54 (R u49 Z2528 49) 54),(R u54 (R u49 Z2528 49) 54)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1067 u29 29),(R (R Z5465 u32 32) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1965,Z6702,Z1965,Z1965⟩,⟨(R Z2838 u87 87),Z7427,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z289,(R (R (R Z4384 u32 32) u87 87) u96 96),Z289,Z289⟩,⟨Z1201,(R (R Z5772 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2206,Z6822,Z2206,Z2206⟩,⟨(R u107 Z3044 107),(R Z7554 u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4896 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z6112,Z1371,Z1371⟩,⟨(R u45 Z2336 45),Z6960,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3295 124),(R Z7782 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5155 u32 32) u78 78) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6382,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2603 113),Z7195,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3551⟩⟩,⟨⟨⟨Z161,Z3847,Z161,Z161⟩,⟨Z1106,(R (R (R Z5545 u32 32) u87 87) u96 96),Z1106,Z1106⟩,⟨Z2035,Z6734,Z2035,Z2035⟩,⟨Z2865,Z7460,Z2865,Z2865⟩⟩,⟨⟨Z328,(R (R (R Z4569 u32 32) u96 96) u112 112),Z328,Z328⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),Z5842,(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u107 Z2234 107),Z6856,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3134 109),Z7587,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z500,(R (R Z5013 u32 32) u96 96),Z500,Z500⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6176,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u16 Z2454 16),Z6991,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3372,Z7826,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,Z6438,Z1775,Z1775⟩,⟨(R Z2654 u60 60),Z7226,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5225 u32 32) u87 87) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z6464,Z1782,Z1782⟩,⟨Z2666,Z7235,Z2666,Z2666⟩⟩,⟨⟨Z166,Z3868,Z166,Z166⟩,⟨(R u54 Z1111 54),(R (R Z5561 u87 87) u112 112),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z2046 u104 104),Z6741,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R Z2887 u104 104) u118 118),Z7469,(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨Z341,(R (R Z4576 u32 32) u96 96),Z341,Z341⟩,⟨(R (R Z1253 u84 84) u96 96),Z5956,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u107 Z2239 107),(R Z6863 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3145 109),Z7602,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z5019 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1494 93),Z6190,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),Z7006,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3380,(R Z7842 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z5319 u84 84),Z941,Z941⟩,⟨Z1862,Z6572,Z1862,Z1862⟩,⟨(R u54 Z2748 54),Z7285,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3986 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u118 118),(R (R Z5616 u32 32) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2063,Z6785,Z2063,Z2063⟩,⟨Z2964,Z7500,Z2964,Z2964⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1314,Z6012,Z1314,Z1314⟩,⟨(R u45 Z2307 45),Z6905,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3206 u118 118),Z7657,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z565,(R (R Z5082 u78 78) u84 84),Z565,Z565⟩,⟨(R u93 Z1516 93),Z6306,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2517 113),Z7069,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z5385 u84 84) u112 112),Z999,Z999⟩,⟨(R u109 Z1918 109),Z6646,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2815,Z7414,Z2815,Z2815⟩⟩,⟨⟨Z268,(R Z4183 u78 78),Z268,Z268⟩,⟨Z1160,(R (R Z5759 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2177,Z6804,Z2177,Z2177⟩,⟨Z2990,(R Z7533 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4839 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1344 92),Z6070,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2325 109),Z6946,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7717,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6347,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2550 113),(R Z7152 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z5471 u32 32) u96 96),Z1095,Z1095⟩,⟨(R (R Z1992 u104 104) u118 118),Z6716,(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u54 Z2843 54),Z7435,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z297 u78 78),Z4440,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1211,(R (R Z5778 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u43 Z2222 43),Z6830,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7560,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z472,(R Z4921 u84 84),Z472,Z472⟩,⟨(R Z1385 u28 28),Z6136,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2361 109),Z6966,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z7790,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z778 16),(R Z5166 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1731,Z6396,Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z7203,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,(R (R Z5248 u32 32) u96 96),Z904,Z904⟩,⟨(R u107 Z1818 107),Z6486,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,(R Z7242 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z176,Z3876,Z176,Z176⟩,⟨(R u54 Z1115 54),(R Z5573 u87 87),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z2051,Z6749,Z2051,Z2051⟩,⟨(R Z2891 u104 104),(R Z7477 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4586 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1279 u29 29),Z5972,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2244 43),(R Z6873 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3158,Z7613,Z3158,Z3158⟩⟩,⟨⟨Z512,Z5025,Z512,Z512⟩,⟨(R u93 Z1498 93),Z6214,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z7015,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R (R (R Z5342 u32 32) u84 84) u96 96),Z960,Z960⟩,⟨Z1877,Z6590,Z1877,Z1877⟩,⟨(R u54 Z2756 54),Z7399,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u118 118),(R (R Z5665 u32 32) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2067,Z6790,Z2067,Z2067⟩,⟨Z2971,Z7507,Z2971,Z2971⟩⟩,⟨⟨Z366,(R Z4768 u84 84),Z366,Z366⟩,⟨Z1324,Z6028,Z1324,Z1324⟩,⟨(R u109 Z2313 109),Z6916,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3210 u118 118),(R Z7667 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z5087 u78 78) u84 84),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1536,Z6318,Z1536,Z1536⟩,⟨(R u113 Z2521 113),Z7081,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R Z5418 u87 87),Z1008,Z1008⟩,⟨(R u109 Z1931 109),(R Z6666 u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2821,Z7418,Z2821,Z2821⟩⟩,⟨⟨Z272,(R (R Z4259 u84 84) u87 87),Z272,Z272⟩,⟨Z1164,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1164,Z1164⟩,⟨Z2196,Z6810,Z2196,Z2196⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7538,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4862 u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u92 Z1348 92),Z6082,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,⟨Z3264,Z7731,Z3264,Z3264⟩⟩,⟨⟨Z688,(R (R Z5133 u78 78) u112 112),Z688,Z688⟩,⟨Z1591,Z6356,Z1591,Z1591⟩,⟨(R u113 Z2557 113),Z7164,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u54 Z1099 54),(R (R (R Z5511 u32 32) u87 87) u96 96),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z2003,Z6722,Z2003,Z2003⟩,⟨(R u54 Z2851 54),Z7443,(R u54 Z2851 54),(R u54 Z2851 54)⟩⟩,⟨⟨Z303,(R (R Z4556 u32 32) u96 96),Z303,Z303⟩,⟨Z1220,(R (R Z5784 u32 32) u96 96),Z1220,Z1220⟩,⟨(R u107 Z2226 107),Z6848,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3095 124),Z7567,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z483,(R (R Z4947 u84 84) u112 112),Z483,Z483⟩,⟨(R u92 Z1390 92),Z6152,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6973,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z786 16),(R Z5174 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1756,Z6406,Z1756,Z1756⟩,⟨Z2628,(R Z7209 u104 104),Z2628,Z2628⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5270 u32 32) u96 96),Z908,Z908⟩,⟨(R u107 Z1830 107),Z6500,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2718 113),Z7260,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨Z1126,(R Z5586 u87 87),Z1126,Z1126⟩,⟨Z2055,Z6757,Z2055,Z2055⟩,⟨(R u113 Z2928 113),Z7482,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,(R Z4676 u112 112),Z353,Z353⟩,⟨(R u93 Z1287 93),Z5984,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2251 43),Z6883,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u54 Z3176 54),Z7626,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z5059 u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1504 93),Z6230,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2509 113),(R Z7022 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5375 u32 32) u84 84) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1884 u104 104),Z6598,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2787,Z7404,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4128 u78 78) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1152,(R (R Z5670 u32 32) u96 96),Z1152,Z1152⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6794,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2976 124),Z7513,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4794 u84 84) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1328 u28 28),Z6044,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2317 109),Z6935,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3234,(R Z7675 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u92 Z607 92),(R Z5098 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1540 u29 29) u32 32),Z6330,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u49 Z2525 49),Z7106,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R Z1063 u29 29),Z5441,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1956,Z6680,Z1956,Z1956⟩,⟨(R Z2835 u87 87),Z7423,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z283,(R (R Z4332 u32 32) u96 96),Z283,Z283⟩,⟨Z1168,(R (R Z5768 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2203,Z6815,Z2203,Z2203⟩,⟨(R u107 Z3037 107),Z7547,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z6100,Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z6957,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3278,(R Z7776 u104 104),Z3278,Z3278⟩⟩,⟨⟨Z750,(R (R (R Z5151 u32 32) u78 78) u96 96),Z750,Z750⟩,⟨(R u93 Z1611 93),Z6372,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2579 49),Z7191,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3546⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,⟨Z1103,(R (R (R Z5542 u32 32) u87 87) u96 96),Z1103,Z1103⟩,⟨Z2020,Z6729,Z2020,Z2020⟩,⟨(R u54 Z2855 54),Z7456,(R u54 Z2855 54),(R u54 Z2855 54)⟩⟩,⟨⟨Z320,(R (R Z4564 u32 32) u96 96),Z320,Z320⟩,⟨(R Z1225 u32 32),(R Z5828 u112 112),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u107 Z2230 107),Z6853,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3099 124),(R Z7572 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z489,(R (R (R Z4969 u32 32) u87 87) u96 96),Z489,Z489⟩,⟨(R u92 Z1395 92),Z6164,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6980,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3353,Z7817,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z5185 u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1771,Z6422,Z1771,Z1771⟩,⟨(R Z2650 u60 60),Z7214,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z932 u84 84),(R (R Z5275 u32 32) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,Z6526,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z7277,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3886,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1133,(R (R Z5611 u32 32) u96 96),Z1133,Z1133⟩,⟨Z2059,Z6780,Z2059,Z2059⟩,⟨Z2946,Z7490,Z2946,Z2946⟩⟩,⟨⟨Z357,Z4749,Z357,Z357⟩,⟨Z1304,Z6002,Z1304,Z1304⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6896,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3197,Z7642,Z3197,Z3197⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1510 93),Z6298,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2513 113),Z7029,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R (R Z5380 u32 32) u84 84) u96 96),Z992,Z992⟩,⟨(R Z1888 u104 104),Z6628,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2805,Z7409,Z2805,Z2805⟩⟩,⟨⟨Z261,(R (R (R Z4152 u32 32) u78 78) u96 96),Z261,Z261⟩,⟨Z1156,(R (R Z5754 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6799,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2985 124),Z7520,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z380,(R (R (R Z4816 u32 32) u87 87) u96 96),Z380,Z380⟩,⟨(R u92 Z1336 92),Z6056,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2321 109),Z6941,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,Z7687,Z3239,Z3239⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1550 93),Z6342,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u54 (R u49 Z2529 49) 54),(R Z7139 u104 104),(R u54 (R u49 Z2529 49) 54),(R u54 (R u49 Z2529 49) 54)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R Z5466 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,Z6706,Z1976,Z1976⟩,⟨(R Z2839 u87 87),(R Z7428 u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z292,(R Z4388 u87 87),Z292,Z292⟩,⟨Z1202,(R (R Z5773 u32 32) u96 96),Z1202,Z1202⟩,⟨(R u43 Z2212 43),(R Z6823 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7555 u104 104),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z455,(R (R Z4905 u78 78) u84 84),Z455,Z455⟩,⟨Z1377,Z6116,Z1377,Z1377⟩,⟨(R u45 Z2337 45),Z6962,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3301 124),(R Z7784 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5156 u32 32) u78 78) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6384,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7196 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3553⟩⟩,⟨⟨⟨Z162,Z3848,Z162,Z162⟩,⟨Z1107,(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),Z1107,Z1107⟩,⟨Z2038,Z6735,Z2038,Z2038⟩,⟨Z2871,Z7461,Z2871,Z2871⟩⟩,⟨⟨Z330,(R (R (R Z4570 u32 32) u96 96) u112 112),Z330,Z330⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z5845 u112 112),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u107 Z2235 107),(R Z6857 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3137 109),Z7597,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z501,(R (R Z5014 u32 32) u96 96),Z501,Z501⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6178,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u16 Z2455 16),Z7001,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3373,Z7832,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,Z6442,Z1778,Z1778⟩,⟨(R u124 Z2659 124),Z7227,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,(R Z5233 u87 87),Z883,Z883⟩,⟨Z1784,Z6466,Z1784,Z1784⟩,⟨(R u124 Z2668 124),Z7236,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z167,Z3873,Z167,Z167⟩,⟨Z1112,(R Z5566 u87 87),Z1112,Z1112⟩,⟨(R Z2047 u104 104),(R Z6742 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2888 u118 118),Z7473,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z344,(R (R Z4582 u32 32) u96 96),Z344,Z344⟩,⟨Z1254,Z5958,Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z6869 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7604,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z509,(R (R Z5020 u32 32) u96 96),Z509,Z509⟩,⟨(R u93 Z1495 93),Z6198,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2495 49),Z7007,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,Z7847,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z957,Z957⟩,⟨Z1866,Z6574,Z1866,Z1866⟩,⟨(R u54 Z2749 54),Z7286,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4010 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1144 u118 118),Z5626,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2064,Z6786,Z2064,Z2064⟩,⟨Z2965,Z7501,Z2965,Z2965⟩⟩,⟨⟨Z363,(R Z4760 u78 78),Z363,Z363⟩,⟨Z1315,Z6018,Z1315,Z1315⟩,⟨(R u45 Z2309 45),Z6908,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3207,Z7658,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1517 93),Z6308,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2518 113),Z7073,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R Z5389 u84 84),Z1001,Z1001⟩,⟨(R u109 Z1924 109),Z6650,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2816,Z7415,Z2816,Z2816⟩⟩,⟨⟨Z269,(R Z4184 u78 78),Z269,Z269⟩,⟨Z1161,(R (R Z5760 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2178,Z6805,Z2178,Z2178⟩,⟨Z2991,Z7534,Z2991,Z2991⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4859 u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u92 Z1345 92),Z6072,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2326 109),Z6947,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R Z7721 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z682 16),(R Z5119 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1572,Z6348,Z1572,Z1572⟩,⟨(R u113 Z2551 113),Z7155,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1096,(R (R Z5472 u32 32) u96 96),Z1096,Z1096⟩,⟨(R (R Z1993 u104 104) u118 118),Z6717,(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u54 Z2844 54),(R Z7438 u104 104),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4474 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1213,(R (R (R Z5779 u32 32) u96 96) u112 112),Z1213,Z1213⟩,⟨(R u43 Z2223 43),(R Z6833 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3092 124),Z7564,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z475,(R (R Z4927 u32 32) u96 96),Z475,Z475⟩,⟨(R u92 Z1387 92),Z6140,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2363 109),Z6969,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3321,Z7795,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z779 16),(R Z5170 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1742,Z6398,Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z7204,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z905,Z5250,Z905,Z905⟩,⟨(R u107 Z1819 107),Z6490,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7246,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z178,Z3878,Z178,Z178⟩,⟨Z1122,(R Z5576 u87 87),Z1122,Z1122⟩,⟨Z2052,Z6750,Z2052,Z2052⟩,⟨(R (R Z2892 u104 104) u118 118),(R Z7478 u104 104),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4588 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1281 93),Z5974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2246 43),Z6875,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u54 Z3160 54),(R Z7618 u104 104),(R u54 Z3160 54),(R u54 Z3160 54)⟩⟩,⟨⟨(R u43 Z522 43),Z5030,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1499 93),Z6222,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R Z7016 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,(R (R (R Z5353 u32 32) u84 84) u96 96),Z962,Z962⟩,⟨Z1878,Z6592,Z1878,Z1878⟩,⟨(R u54 Z2757 54),Z7400,(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4082 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,(R (R Z5666 u32 32) u96 96),Z1149,Z1149⟩,⟨Z2068,Z6791,Z2068,Z2068⟩,⟨(R Z2972 u60 60),Z7509,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4774 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1325,Z6032,Z1325,Z1325⟩,⟨(R u109 Z2314 109),Z6932,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7668,Z3211,Z3211⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z5088 u78 78) u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1537,Z6320,Z1537,Z1537⟩,⟨Z2522,Z7086,Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1010 u28 28),(R (R (R Z5421 u32 32) u87 87) u96 96),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1939,(R Z6670 u104 104),Z1939,Z1939⟩,⟨Z2827,Z7420,Z2827,Z2827⟩⟩,⟨⟨Z273,(R (R (R Z4276 u32 32) u84 84) u96 96),Z273,Z273⟩,⟨Z1165,(R (R Z5764 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2199,Z6811,Z2199,Z2199⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7541,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R Z4863 u32 32) u96 96) u112 112),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u92 Z1349 92),Z6084,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2330 45),(R Z6953 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3266,Z7732,Z3266,Z3266⟩⟩,⟨⟨Z696,(R (R (R Z5148 u32 32) u78 78) u96 96),Z696,Z696⟩,⟨Z1592,Z6358,Z1592,Z1592⟩,⟨(R u113 Z2558 113),Z7188,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1100,(R Z5519 u87 87),Z1100,Z1100⟩,⟨Z2006,Z6724,Z2006,Z2006⟩,⟨(R u54 Z2852 54),Z7453,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z308,(R (R Z4558 u32 32) u96 96),Z308,Z308⟩,⟨(R Z1222 u32 32),(R (R Z5785 u32 32) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u107 Z2227 107),Z6849,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7569,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z484,(R Z4948 u84 84),Z484,Z484⟩,⟨(R u92 Z1391 92),Z6158,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6975,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,Z7802,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z788 16),(R Z5177 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1768,Z6414,Z1768,Z1768⟩,⟨Z2635,Z7210,Z2635,Z2635⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z5271 u32 32) u96 96),Z926,Z926⟩,⟨Z1833,Z6506,Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z7263,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3883,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R (R Z5588 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2056,(R Z6758 u104 104),Z2056,Z2056⟩,⟨(R u113 Z2934 113),Z7487,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,(R Z4704 u112 112),Z354,Z354⟩,⟨(R u93 Z1292 93),Z5986,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2270 107),Z6886,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3181,Z7632,Z3181,Z3181⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1506 93),Z6232,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2510 113),(R Z7024 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5376 u32 32) u84 84) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1885 u104 104),Z6600,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2795,(R Z7405 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R (R Z5671 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6795,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2979,Z7515,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z371 16),(R Z4797 u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1333 u28 28),Z6046,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2318 109),Z6937,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3235,(R Z7677 u104 104),Z3235,Z3235⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1541 u29 29) u32 32),Z6332,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u49 Z2526 49),Z7109,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R Z1064 u29 29),(R (R Z5444 u32 32) u96 96),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u54 Z1959 54),Z6682,(R u54 Z1959 54),(R u54 Z1959 54)⟩,⟨(R Z2836 u87 87),Z7425,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z285,(R Z4376 u87 87),Z285,Z285⟩,⟨Z1173,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1173,Z1173⟩,⟨Z2204,Z6820,Z2204,Z2204⟩,⟨(R u107 Z3041 107),Z7550,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1358,Z6102,Z1358,Z1358⟩,⟨(R u45 Z2334 45),Z6958,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3291 124),Z7777,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z761,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z761,Z761⟩,⟨(R u93 Z1614 93),Z6374,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2588 49),Z7193,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3547⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨(R u54 Z1104 54),(R (R (R Z5543 u32 32) u87 87) u96 96),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z2021,Z6730,Z2021,Z2021⟩,⟨(R u54 Z2856 54),Z7458,(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z321,(R (R Z4566 u32 32) u96 96),Z321,Z321⟩,⟨(R Z1227 u32 32),(R Z5830 u112 112),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u107 Z2232 107),Z6854,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z7576,Z3105,Z3105⟩⟩,⟨⟨Z495,(R (R Z4992 u32 32) u96 96),Z495,Z495⟩,⟨Z1397,Z6168,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6981,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R Z7822 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5186 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,(R Z6426 u104 104),Z1772,Z1772⟩,⟨Z2651,Z7215,Z2651,Z2651⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z933 u84 84),(R (R Z5276 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,Z6528,Z1853,Z1853⟩,⟨(R Z2731 u118 118),(R Z7281 u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z193 u84 84),Z3976,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1135,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨Z2060,Z6781,Z2060,Z2060⟩,⟨Z2952,Z7492,Z2952,Z2952⟩⟩,⟨⟨Z359,Z4750,Z359,Z359⟩,⟨Z1307,(R Z6006 u104 104),Z1307,Z1307⟩,⟨(R u107 Z2277 107),Z6902,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3200,Z7653,Z3200,Z3200⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1513 93),Z6300,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2514 113),Z7030,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R (R (R Z5381 u32 32) u84 84) u96 96),Z993,Z993⟩,⟨(R Z1889 u104 104),(R Z6630 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2807,Z7410,Z2807,Z2807⟩⟩,⟨⟨Z262,(R Z4166 u78 78),Z262,Z262⟩,⟨Z1157,(R (R Z5755 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2155,(R Z6800 u104 104),Z2155,Z2155⟩,⟨(R u124 Z2986 124),Z7521,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z382,(R Z4825 u87 87),Z382,Z382⟩,⟨(R u92 Z1337 92),Z6058,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2322 109),Z6943,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,Z7703,Z3246,Z3246⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5111 u78 78) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1552 93),Z6344,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2530 49),Z7140,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5467 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z6708,Z1987,Z1987⟩,⟨Z2840,Z7429,Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),(R Z4408 u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1204,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1204,Z1204⟩,⟨(R u43 Z2213 43),Z6824,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7556 u104 104),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z459,(R (R (R Z4911 u32 32) u78 78) u96 96),Z459,Z459⟩,⟨(R Z1381 u28 28),Z6118,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2338 45),Z6963,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7786 u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5157 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6390,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z7197,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3555⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨(R u54 Z1108 54),(R (R (R Z5547 u32 32) u87 87) u96 96),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z2041,Z6736,Z2041,Z2041⟩,⟨Z2873,Z7463,Z2873,Z2873⟩⟩,⟨⟨Z331,(R (R (R Z4571 u32 32) u96 96) u112 112),Z331,Z331⟩,⟨(R (R Z1250 u84 84) u87 87),Z5859,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u107 Z2236 107),Z6858,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3139 109),Z7598,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z505,(R (R Z5015 u32 32) u96 96),Z505,Z505⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6180,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2456,Z7002,Z2456,Z2456⟩,⟨Z3375,(R Z7834 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5203 u84 84) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,Z6446,Z1779,Z1779⟩,⟨Z2660,Z7229,Z2660,Z2660⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34294 ok34294)
