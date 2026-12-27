import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s21168 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 100060658843676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485355) (lf 1098956382189060110) (lf 7449485355) (lf 7449485355)) (lf 8389369941) (lf 3490065)) (node (node (lf 13624254603) (lf 7379562412976084877352) (lf 13624254603) (lf 13624254603)) (node (lf 1098977826827436180) (lf 15570567272) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 108807751488355205487820840) (lf 3359063)) (node (node (lf 31337759301641) (lf 12885524544) (lf 31337759301641) (lf 31337759301641)) (node (lf 869299194305052832) (lf 11945836594) (lf 869299194305052832) (lf 869299194305052832)) (lf 1144046262788341966) (lf 13087473688)) (node (node (lf 57727112241189) (lf 9372026976508780085344) (lf 57727112241189) (lf 57727112241189)) (lf 5436465229) (lf 8523800631) (lf 7084306412609045069848))) (node (node (node (lf 2483101701) (lf 105558217064476) (lf 2483101701) (lf 2483101701)) (node (lf 7449600015) (lf 90169885884436) (lf 7449600015) (lf 7449600015)) (lf 15101206689) (lf 3227941)) (node (node (lf 1006739465) (lf 9372080988917983051816) (lf 1006739465) (lf 1006739465)) (node (lf 31339772813337) (lf 1098968476816965668) (lf 31339772813337) (lf 31339772813337)) (lf 9150634525732254580904) (lf 3342691)) (node (node (lf 1269899) (lf 16107044940) (lf 1269899) (lf 1269899)) (node (lf 954873085387358340) (lf 1044942878306795588) (lf 954873085387358340) (lf 954873085387358340)) (lf 132507192074417) (lf 1116991671687995444)) (node (node (lf 57728185999369) (lf 90169080578056) (lf 57728185999369) (lf 57728185999369)) (lf 132506252353743) (lf 17114833147) (lf 10201169944))) (node (node (node (lf 1006706695) (lf 131948912148508) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685160) (lf 12617678868) (lf 131954281685160) (lf 131954281685160)) (lf 7315726437) (lf 3277113)) (node (node (lf 3422724115) (lf 864790089602433076) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 114360350015526) (lf 66524816023577) (lf 66524816023577)) (lf 68727060930661) (lf 3506545)) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (lf 128107132035269) (lf 68727597867123) (lf 16107044899)) (node (node (lf 1044931881915957384) (lf 107761266884616) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 974871) (lf 1139548161054703836) (lf 7822320290746845429784))) (node (node (node (lf 110512261111943) (lf 1144052852273938460) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339638464533) (lf 11409817642) (lf 31339638464533) (lf 31339638464533)) (lf 15369543845) (lf 3490121)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200686117047) (lf 855787295105073200) (lf 140200686117047) (lf 140200686117047)) (lf 8523751535) (lf 3416479)) (node (node (lf 12148056197) (lf 9150666030031676768320) (lf 12148056197) (lf 12148056197)) (lf 100344827939109294114947084) (lf 139104933028021) (lf 756688302966538264)) (node (node (lf 15906250917) (lf 96766418878476) (lf 15906250917) (lf 15906250917)) (lf 1007691) (lf 3227907) (lf 927833887449874460)))) (node (node (node (node (lf 1335429) (lf 1144014369366392860) (lf 1335429) (lf 1335429)) (node (lf 4228259855) (lf 12617629710) (lf 4228259855) (lf 4228259855)) (lf 8389369885) (lf 3408153)) (node (node (lf 1155085) (lf 9150449844055423057960) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 6494001601647080685604) (lf 34638441930791) (lf 34638441930791)) (lf 132506789404841) (lf 3375457)) (node (node (lf 10330428896601853558792) (lf 131954281152576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115489988768) (lf 134153036005432) (lf 106115489988768) (lf 106115489988768)) (lf 62129856946225) (lf 1335324)) (node (node (lf 31338833174537) (lf 1540191) (lf 31338833174537) (lf 31338833174537)) (lf 7583965263) (lf 1693419988264583272) (lf 98966247473176))) (node (node (node (lf 2483200005) (lf 1080969471201902620) (lf 2483200005) (lf 2483200005)) (node (lf 401449) (lf 96766955749396) (lf 401449) (lf 401449)) (lf 1925349) (lf 3162407)) (node (node (lf 5435940873) (lf 9150404814656219037748) (lf 5435940873) (lf 5435940873)) (node (lf 66524816023607) (lf 12617809956) (lf 66524816023607) (lf 66524816023607)) (lf 7449976939) (lf 3342697)) (node (node (lf 1279072873654468620) (lf 116562057658446) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302198343) (lf 15570796648) (lf 5302198343) (lf 5302198343)) (lf 132506789224625) (lf 13087719478)) (node (node (lf 92919941079177) (lf 792708304966385672) (lf 92919941079177) (lf 92919941079177)) (lf 1080987069898670280) (lf 17114816747) (lf 131951596797976))) (node (node (node (lf 11208302727) (lf 1144027563506122780) (lf 11208302727) (lf 11208302727)) (node (lf 133602945179827) (lf 130851816718356) (lf 133602945179827) (lf 133602945179827)) (lf 7315693637) (lf 3440961)) (node (node (lf 12013707411) (lf 9298023803242437673012) (lf 12013707411) (lf 12013707411)) (node (lf 94300641436780481776779288) (lf 855787294702420010) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 13429734148749317144652) (lf 3252619)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (lf 14027399305) (lf 66528306045013) (lf 16912449571)) (node (node (lf 11879669925) (lf 6493893502061884063756) (lf 11879669925) (lf 11879669925)) (lf 2040021) (lf 9335178535360133824700) (lf 7822347312344609701912))) (node (node (node (lf 756688309476966532) (lf 100066832859176) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11363716797751741415444) (lf 1071953479075741744) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6912794663) (lf 3457357)) (node (node (lf 117110136316053) (lf 7379562420672666271798) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581121) (lf 1071960077219250224) (lf 1581121) (lf 1581121)) (lf 8523735119) (lf 3539325)) (node (node (lf 3691323431) (lf 927851479636213832) (lf 3691323431) (lf 3691323431)) (lf 100948774286038799349235726) (lf 139104664461493) (lf 864774695634042904)) (node (node (lf 12684927117) (lf 12617613324) (lf 12684927117) (lf 12684927117)) (lf 1810635) (lf 3326211) (lf 1144006672784883740)))) (node (node (node (node (lf 1597575) (lf 13825064988) (lf 1597575) (lf 1597575)) (node (lf 2886000655) (lf 103364831641620) (lf 2886000655) (lf 2886000655)) (lf 794719) (lf 3522841)) (node (node (lf 9887797112474035109892) (lf 1144006672785178664) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104703966975552176150) (lf 7010555471708161441828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 136904835899561) (lf 3490145)) (node (node (lf 10805780629) (lf 116561655005256) (lf 10805780629) (lf 10805780629)) (node (lf 1663171) (lf 13959299128) (lf 1663171) (lf 1663171)) (lf 62129722499121) (lf 123158389325852)) (node (node (lf 26940786647049) (lf 76974940848136) (lf 26940786647049) (lf 26940786647049)) (lf 62128917192781) (lf 1693419988130267192) (lf 9150395792063801491480))) (node (node (node (lf 11074084997) (lf 109956263641116) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 103364025581588) (lf 4362477609) (lf 4362477609)) (lf 1990887) (lf 3359023)) (node (node (lf 5436219405) (lf 113261777895476) (lf 5436219405) (lf 5436219405)) (node (lf 35737953542185) (lf 846773498109362214) (lf 35737953542185) (lf 35737953542185)) (lf 16040960235) (lf 3309933)) (node (node (lf 12751995034) (lf 123159530176596) (lf 12751995034) (lf 12751995034)) (node (lf 57729796874309) (lf 114361960628286) (lf 57729796874309) (lf 57729796874309)) (lf 1085498367650955440) (lf 13087801408)) (node (node (lf 97318121808009) (lf 1044909887320424456) (lf 97318121808009) (lf 97318121808009)) (lf 64327135043605) (lf 1711436586065756252) (lf 7379562404179991855128))) (node (node (node (lf 1677795335) (lf 1117015860944044060) (lf 1677795335) (lf 1677795335)) (node (lf 1089971177395601554) (lf 11007164452) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15906709733) (lf 3547567)) (node (node (lf 15944596496403) (lf 9150593965840568942644) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091061) (lf 134151828045866) (lf 16980091061) (lf 16980091061)) (lf 16980484331) (lf 3449251)) (node (node (lf 1351717) (lf 9150485886046581620800) (lf 1351717) (lf 1351717)) (lf 15772278987) (lf 112434676557187077582389300) (lf 1080971125838446656)) (node (node (lf 12684976293) (lf 81373255860236) (lf 12684976293) (lf 12684976293)) (lf 1843353) (lf 14093884496544902398014) (lf 9298275989428408090648))) (node (node (node (lf 900812294652502150) (lf 105564391079976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702322573477) (lf 12617777208) (lf 134702322573477) (lf 134702322573477)) (lf 1908841) (lf 3457359)) (node (node (lf 954862087049461892) (lf 1135007169977614390) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028280) (lf 104465416306736) (lf 175926223028280) (lf 175926223028280)) (lf 140203907735783) (lf 3441023)) (node (node (lf 819747502366670982) (lf 8855446071655795523656) (lf 819747502366670982) (lf 819747502366670982)) (lf 131405666967695) (lf 9298276040563618382004) (lf 1008889885857382424)) (node (node (lf 1062952877965000868) (lf 792721504877281294) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 1663131) (lf 3547567) (lf 900818886352863260)))) (node (node (node (node (lf 1335443) (lf 16643981340) (lf 1335443) (lf 1335443)) (node (lf 7449436175) (lf 6567779561946705330196) (lf 7449436175) (lf 7449436175)) (lf 1585320401457348688) (lf 3473693)) (node (node (lf 122887) (lf 9371954888128416448552) (lf 122887) (lf 122887)) (node (lf 12282380454) (lf 9002812838871671652388) (lf 12282380454) (lf 12282380454)) (lf 136904835670185) (lf 3195235)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1044939579771912254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13577312604388730732592) (lf 900827139132686376)) (node (node (lf 57727112224777) (lf 7231790284410349322248) (lf 57727112224777) (lf 57727112224777)) (lf 6510223433) (lf 8389615731) (lf 9150404799263056248856))) (node (node (node (lf 13221601413) (lf 1135017065582231580) (lf 13221601413) (lf 13221601413)) (node (lf 12953460905) (lf 9932570644) (lf 12953460905) (lf 12953460905)) (lf 1925283) (lf 3359031)) (node (node (lf 10035389090457404407816) (lf 136351522422836) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 66524279119913) (lf 11140530214) (lf 66524279119913) (lf 66524279119913)) (lf 15772246187) (lf 3375473)) (node (node (lf 12953329817) (lf 139652204838996) (lf 12953329817) (lf 12953329817)) (node (lf 12101532530700077023300) (lf 129757942218856) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16443662515) (lf 14228414548)) (node (node (lf 792726454291169416) (lf 1044938476770623496) (lf 792726454291169416) (lf 792726454291169416)) (lf 134704470204565) (lf 139105067245757) (lf 8265006119719660945432))) (node (node (node (lf 4899282953) (lf 1135039055815114780) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864371) (lf 11141382182) (lf 64325255864371) (lf 64325255864371)) (lf 16443613413) (lf 3342661)) (node (node (lf 46732801155093) (lf 12214435894) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956087) (lf 855780690384846896) (lf 69823350956087) (lf 69823350956087)) (lf 16980484325) (lf 3187075)) (node (node (lf 10773348927598900822020) (lf 9298113881832055013440) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 44535388872717) (lf 139104664576213) (lf 1008919572671742019)) (node (node (lf 15906349227) (lf 91268860657676) (lf 15906349227) (lf 15906349227)) (lf 761931) (lf 17114808558) (lf 11274616860))) (node (node (node (lf 2885787659) (lf 131952670539816) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 1540256) (lf 134702322458773) (lf 134702322458773)) (lf 66528037642281) (lf 3424597)) (node (node (lf 3691192343) (lf 9298276005921082507318) (lf 3691192343) (lf 3691192343)) (node (lf 106115691421873) (lf 129754184122416) (lf 106115691421873) (lf 106115691421873)) (lf 140203773452495) (lf 756694357796782104)) (node (node (lf 1384489) (lf 1135020364117164108) (lf 1384489) (lf 1384489)) (lf 130855776895118) (lf 8523817079) (lf 1143997876691763224)) (node (node (lf 1062952877964951692) (lf 91268994875406) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 6510321741) (lf 3293453) (lf 1144013269854748700))))) (node (node (node (node (node (lf 1106053) (lf 1008906378532012060) (lf 1106053) (lf 1106053)) (node (lf 4228259879) (lf 9529917454) (lf 4228259879) (lf 4228259879)) (lf 6241820701) (lf 3522833)) (node (node (lf 11476787339) (lf 864783492532666408) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319459988) (lf 15839002732) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 31337759285257) (lf 113262583201856) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304816) (lf 855787295239290930) (lf 106115624304816) (lf 106115624304816)) (lf 1144045712696983758) (lf 1134996726496591896)) (node (node (lf 31339370061863) (lf 9372063014101892137072) (lf 31339370061863) (lf 31339370061863)) (lf 53331750412361) (lf 2039929) (lf 9150341748868272947224))) (node (node (node (lf 4630585349) (lf 927847081589604380) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567661928462) (lf 93468420816916) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 123709823778976) (lf 3260709)) (node (node (lf 3288457229) (lf 100067638165556) (lf 3288457229) (lf 3288457229)) (node (lf 66524279136309) (lf 11006312484) (lf 66524279136309) (lf 66524279136309)) (lf 9150666052579047833768) (lf 3178857)) (node (node (lf 1279038238836817932) (lf 16643981388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026930679425286276) (lf 13154877508) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507191877809) (lf 12214255651)) (node (node (lf 89462576903014139050622984) (lf 6494001586253917896712) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 132506252353737) (lf 16980599027) (lf 113259898847256))) (node (node (node (lf 2617319431) (lf 136347495530524) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 107762072190996) (lf 1466419) (lf 1466419)) (lf 7852597349) (lf 3350935)) (node (node (lf 1812127763) (lf 7822284277342989189172) (lf 1812127763) (lf 1812127763)) (node (lf 66524279021593) (lf 96768432144426) (lf 66524279021593) (lf 66524279021593)) (lf 68727060930637) (lf 3178869)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 114912455598217) (lf 68727329415253) (lf 16107044931)) (node (node (lf 1044931881915941000) (lf 114358336749576) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 12618104422855913029654) (lf 1139548161054703804) (lf 8265042148516679974936))) (node (node (node (lf 92919001325701) (lf 98967321215016) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325255864357) (lf 801737501433020464) (lf 64325255864357) (lf 64325255864357)) (lf 1892455) (lf 3375437)) (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341567) (lf 882808892869345328) (lf 17114341567) (lf 17114341567)) (lf 7584211023) (lf 3441021)) (node (node (lf 15369412773) (lf 9298276011418640646208) (lf 15369412773) (lf 15369412773)) (lf 100344827939109294114897932) (lf 136905641205941) (lf 810731499300290584)) (node (node (lf 12685025421) (lf 97865930522636) (lf 12685025421) (lf 12685025421)) (lf 614427) (lf 3252619) (lf 1008898681950502940)))) (node (node (node (node (lf 1597573) (lf 12885426204) (lf 1597573) (lf 1597573)) (node (lf 7449600049) (lf 8781587005880947834894) (lf 7449600049) (lf 7449600049)) (lf 15101305045) (lf 3424537)) (node (node (lf 1946263563) (lf 9150485872852442087464) (lf 1946263563) (lf 1946263563)) (node (lf 93694038668630720082395158) (lf 747687701855387684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 136904835915945) (lf 3408225)) (node (node (lf 1261038683667218440) (lf 136352327729216) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 565315) (lf 1540152) (lf 565315) (lf 565315)) (lf 62129856913457) (lf 548892)) (node (node (lf 57728185999399) (lf 5239505895649074839560) (lf 57728185999399) (lf 57728185999399)) (lf 53331750395977) (lf 1693419988264583224) (lf 7084360455804573614104))) (node (node (node (lf 4630814725) (lf 1116998268757737500) (lf 4630814725) (lf 4630814725)) (node (lf 532529) (lf 801722101290909716) (lf 532529) (lf 532529)) (lf 1990885) (lf 3424553)) (node (node (lf 5436219407) (lf 105565196386356) (lf 5436219407) (lf 5436219407)) (node (lf 31339772715033) (lf 134151425392676) (lf 31339772715033) (lf 31339772715033)) (lf 8255283307) (lf 3178861)) (node (node (lf 1279072873654419468) (lf 131955220676686) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912794631) (lf 15839232108) (lf 6912794631) (lf 6912794631)) (lf 1085498367919587536) (lf 12885426211)) (node (node (lf 128104447402149) (lf 7010555456314998652936) (lf 128104447402149) (lf 128104447402149)) (lf 131956429430984) (lf 2072701) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 1117009263874179100) (lf 11208351879) (lf 11208351879)) (node (lf 819754100241744018) (lf 134150351650836) (lf 819754100241744018) (lf 819754100241744018)) (lf 7315693605) (lf 3473729)) (node (node (lf 12013756563) (lf 9371810779537410097204) (lf 12013756563) (lf 12013756563)) (node (lf 12953559221) (lf 12617859114) (lf 12953559221) (lf 12953559221)) (lf 13429788191944845590604) (lf 3375481)) (node (node (lf 1368227) (lf 139654620758136) (lf 1368227) (lf 1368227)) (lf 128107132035209) (lf 66528305913909) (lf 16913031292)) (node (node (lf 12685025451) (lf 846754804666581004) (lf 12685025451) (lf 12685025451)) (lf 1745049) (lf 1139544861982818492) (lf 8265096191712208519192))) (node (node (node (lf 900803497552822404) (lf 8264961092519480180776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915996995733) (lf 11812470832) (lf 103915996995733) (lf 103915996995733)) (lf 16040927463) (lf 3490125)) (node (node (lf 810731505810817156) (lf 864791189114060854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356228145) (lf 1098981674983522352) (lf 35738356228145) (lf 35738356228145)) (lf 110621361578709332567834702) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 1008916274136842312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 100949364644900102929465358) (lf 139104664330421) (lf 900803493189877784)) (node (node (lf 15906349221) (lf 114358605185036) (lf 15906349221) (lf 15906349221)) (lf 2056413) (lf 3350935) (lf 819754091852234780)))) (node (node (node (node (lf 1204363) (lf 14227767324) (lf 1204363) (lf 1204363)) (node (lf 7449436199) (lf 936836693356052500) (lf 7449436199) (lf 7449436199)) (lf 778319) (lf 3293467)) (node (node (lf 9463480452) (lf 8855446054063609479208) (lf 9463480452) (lf 9463480452)) (node (lf 93696104730989123407757334) (lf 8560081973902582349860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 136905372803273) (lf 3514795)) (node (node (lf 10268876937) (lf 123158724870216) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 15570108472) (lf 1613893) (lf 1613893)) (lf 13577312605488510992464) (lf 131954482479132)) (node (node (lf 57727649128485) (lf 720654014831771656) (lf 57727649128485) (lf 57727649128485)) (lf 6510223437) (lf 16712106216) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 927851479636181020) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446953) (lf 882786895388934164) (lf 62126769446953) (lf 62126769446953)) (lf 1892547) (lf 3277107)) (node (node (lf 5436219401) (lf 116560312827956) (lf 5436219401) (lf 5436219401)) (node (lf 35737953542169) (lf 8560081975002093977638) (lf 35737953542169) (lf 35737953542169)) (lf 15906726059) (lf 3342701)) (node (node (lf 104464343318670) (lf 131955623329876) (lf 104464343318670) (lf 104464343318670)) (node (lf 44535120437257) (lf 114362363281476) (lf 44535120437257) (lf 44535120437257)) (lf 1085497268139327664) (lf 13423370312)) (node (node (lf 128104984289445) (lf 9127264264) (lf 128104984289445) (lf 128104984289445)) (lf 12544308438262509879364) (lf 1711436586065690716) (lf 864774696439644184))) (node (node (node (lf 1677795333) (lf 1135030259721961500) (lf 1677795333) (lf 1677795333)) (node (lf 1482805) (lf 765703206855852070) (lf 1482805) (lf 1482805)) (lf 16443580645) (lf 3178821)) (node (node (lf 46731190509587) (lf 9371954894725486215220) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551351550132) (lf 846774598292095024) (lf 138551351550132) (lf 138551351550132)) (lf 139104396091621) (lf 3473785)) (node (node (lf 10773132748219717271556) (lf 1116998268757835840) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 13893197963) (lf 112434676543674628493180980) (lf 1116998268757762112)) (node (node (lf 11476967565) (lf 87970325921804) (lf 11476967565) (lf 11476967565)) (lf 2040009) (lf 14093884496544365527102) (lf 9372062965723380514840))) (node (node (node (lf 900812294652502148) (lf 109962437656616) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702322573461) (lf 129753110380600) (lf 134702322573461) (lf 134702322573461)) (lf 66528037642343) (lf 3490127)) (node (node (lf 954862087250813060) (lf 9150593966940080570422) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 175926223028272) (lf 107763951239216) (lf 175926223028272) (lf 175926223028272)) (lf 132507192058063) (lf 3473791)) (node (node (lf 1035927981128999074) (lf 9372026963314640552008) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 130855844045002) (lf 9150688575524852891828) (lf 1080947480969052184)) (node (node (lf 1062946280492531852) (lf 936836692953399310) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 2056347) (lf 3293449) (lf 1080962874132037660)))) (node (node (node (node (lf 1597587) (lf 16912449564) (lf 1597587) (lf 1597587)) (node (lf 4228177935) (lf 738671706507608084) (lf 4228177935) (lf 4228177935)) (lf 1585320401457348688) (lf 3490077)) (node (node (lf 647183) (lf 9150666016837537234984) (lf 647183) (lf 647183)) (node (lf 12752183462) (lf 97867541135396) (lf 12752183462) (lf 12752183462)) (lf 9150666052579048063176) (lf 3228003)) (node (node (lf 1946378259) (lf 139651399532616) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 1071961177536184382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507192107241) (lf 12080021539)) (node (node (lf 31339370061833) (lf 81372987424776) (lf 31339370061833) (lf 31339370061833)) (lf 7583965257) (lf 8389615723) (lf 9297978751853001097240))) (node (node (node (lf 11074183301) (lf 1144024264971190300) (lf 11074183301) (lf 11074183301)) (node (lf 16174686377) (lf 882808890990297108) (lf 16174686377) (lf 16174686377)) (lf 1990851) (lf 3424567)) (node (node (lf 1225023082331226124) (lf 138550545711156) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 66524279119897) (lf 855787294433984550) (lf 66524279119897) (lf 66524279119897)) (lf 1941613) (lf 3441009)) (node (node (lf 15100813465) (lf 131956428636256) (lf 15100813465) (lf 15100813465)) (node (lf 12101424440460528091144) (lf 130857453863016) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16846315699) (lf 14228676692)) (node (node (lf 1044931881915957412) (lf 12617580552) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1098999269653250196) (lf 139104664527069) (lf 9150449835259330035736))) (node (node (node (lf 40134926082057) (lf 1144046255204073500) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 792727003643379754) (lf 29140480991253) (lf 29140480991253)) (lf 15906676933) (lf 3408201)) (node (node (lf 46731190509573) (lf 113261912113206) (lf 46731190509573) (lf 46731190509573)) (node (lf 8523358271) (lf 1044931877552980016) (lf 8523358271) (lf 8523358271)) (lf 1135039063399416036) (lf 3219847)) (node (node (lf 12148088997) (lf 9371900858127027437632) (lf 12148088997) (lf 12148088997)) (lf 59928820162573) (lf 139104664576181) (lf 1135030259721961507)) (node (node (lf 15906201741) (lf 93467883945996) (lf 15906201741) (lf 15906201741)) (lf 1007709) (lf 17114808510) (lf 864783491727163420))) (node (node (node (lf 9597722763) (lf 136350717116456) (lf 9597722763) (lf 9597722763)) (node (lf 846776247694688404) (lf 12751994942) (lf 846776247694688404) (lf 846776247694688404)) (lf 62129453998121) (lf 3473749)) (node (node (lf 3691175955) (lf 9372062982216054931510) (lf 3691175955) (lf 3691175955)) (node (lf 106115691421857) (lf 130853695766576) (lf 106115691421857) (lf 106115691421857)) (lf 1144046262788374758) (lf 810737553325326360)) (node (node (lf 26940786663461) (lf 1080987063388209228) (lf 26940786663461) (lf 26940786663461)) (lf 1712209) (lf 8121147447) (lf 6641584554839210524696)) (node (node (lf 3288686631) (lf 846773496498749454) (lf 3288686631) (lf 3288686631)) (lf 8389402717) (lf 3375377) (lf 12214255644))))) (node (node (node (node (node (lf 1138821) (lf 1116992771199516700) (lf 1138821) (lf 1138821)) (node (lf 3288653839) (lf 855787292823371790) (lf 3288653839) (lf 3288653839)) (lf 8389369933) (lf 3277077)) (node (node (lf 11476885643) (lf 8265006128515753967656) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 15973220462) (lf 1499191) (lf 1499191)) (lf 108807751456828358694338600) (lf 3359067)) (node (node (lf 1261021641035644936) (lf 116561118134336) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115624304800) (lf 12617924658) (lf 106115624304800) (lf 106115624304800)) (lf 1974385) (lf 1135014318682636312)) (node (node (lf 26940786663433) (lf 9372081032898448162936) (lf 26940786663433) (lf 26940786663433)) (lf 5436465225) (lf 66528440393833) (lf 9297915701458217795608))) (node (node (node (lf 2483134469) (lf 954868679756480540) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 846773496901402644) (lf 1450033) (lf 1450033)) (lf 106994141370981130044981282) (lf 3309861)) (node (node (lf 5435940877) (lf 7084369478396991160372) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558569) (lf 855787294299766820) (lf 35737953558569) (lf 35737953558569)) (lf 9150666052578913616040) (lf 3211625)) (node (node (lf 10478164980977407000588) (lf 16912449612) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 1044949475376562256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507057856689) (lf 12215148598)) (node (node (lf 89464347826477860678582280) (lf 747672308692598792) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 123159329751240) (lf 16980599019) (lf 116558433779736))) (node (node (node (lf 2617368583) (lf 139646433067036) (lf 2617368583) (lf 2617368583)) (node (lf 11289920812058490978322) (lf 114359142055956) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 7047258149) (lf 3375425)) (node (node (lf 3422740499) (lf 8265006135112823734324) (lf 3422740499) (lf 3422740499)) (node (lf 94298575369917379513745432) (lf 1098971775351849002) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 110016824881924623630630988) (lf 3277173)) (node (node (lf 352291) (lf 138554572243056) (lf 352291) (lf 352291)) (lf 128106595131529) (lf 68727597867093) (lf 16107724912)) (node (node (lf 1342130965958639626) (lf 8707908112678497615880) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1843413) (lf 1139548161054572732) (lf 1008889885857775640))) (node (node (node (lf 110512261111941) (lf 7084360464600666636328) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864341) (lf 96767761121328) (lf 64325255864341) (lf 64325255864341)) (lf 7449944167) (lf 3391821)) (node (node (lf 99516071190661) (lf 138550679928886) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325175) (lf 936852088397889584) (lf 17114325175) (lf 17114325175)) (lf 8523735147) (lf 3473789)) (node (node (lf 8412526037914533249156) (lf 9372062987713613070400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1695823) (lf 136905641074869) (lf 819738698689249304)) (node (node (lf 15906349233) (lf 9395699724) (lf 15906349233) (lf 15906349233)) (lf 1007643) (lf 3285391) (lf 1116985074618007580)))) (node (node (node (node (lf 1138823) (lf 13422362652) (lf 1138823) (lf 1138823)) (node (lf 7449485327) (lf 114358739402766) (lf 7449485327) (lf 7449485327)) (lf 16980386013) (lf 3473689)) (node (node (lf 1946263557) (lf 1008898681950797864) (lf 1946263557) (lf 1946263557)) (node (lf 93696104730989123407855654) (lf 8560036937906308562980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 136905372803301) (lf 3440993)) (node (node (lf 1261038683667202056) (lf 138551351017536) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 581699) (lf 12751192120) (lf 581699) (lf 581699)) (lf 62129722695761) (lf 1597468)) (node (node (lf 57727112241161) (lf 6493884492663606050824) (lf 57727112241161) (lf 57727112241161)) (lf 62127843418185) (lf 13872496543863466164280) (lf 8264952076524132401176))) (node (node (node (lf 9463472261) (lf 1135012667535654940) (lf 9463472261) (lf 9463472261)) (node (lf 7583834161) (lf 9002812830075578630164) (lf 7583834161) (lf 7583834161)) (lf 1876163) (lf 3457321)) (node (node (lf 3288440841) (lf 109963242962996) (lf 3288440841) (lf 3288440841)) (node (lf 66524279136297) (lf 93469628776486) (lf 66524279136297) (lf 66524279136297)) (lf 7315742763) (lf 3195245)) (node (node (lf 12819112079) (lf 136353267253326) (lf 12819112079) (lf 12819112079)) (node (lf 1646665) (lf 15973449838) (lf 1646665) (lf 1646665)) (lf 1085498367919587504) (lf 12886237248)) (node (node (lf 97318121824393) (lf 8560081958509419560968) (lf 97318121824393) (lf 97318121824393)) (lf 696403) (lf 14020088513050675347548) (lf 138548666662936))) (node (node (node (lf 91268995678343) (lf 1144030862041055260) (lf 91268995678343) (lf 91268995678343)) (node (lf 1089971177462849698) (lf 90170691354660) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 7852564549) (lf 3506497)) (node (node (lf 97866870849683) (lf 8265069185507607035956) (lf 97866870849683) (lf 97866870849683)) (node (lf 139101174472885) (lf 104465013653546) (lf 139101174472885) (lf 139101174472885)) (lf 13429788193594314358860) (lf 3408249)) (node (node (lf 1400995) (lf 139654889193596) (lf 1400995) (lf 1400995)) (lf 15638012041) (lf 68727329300565) (lf 17047249022)) (node (node (lf 11879669901) (lf 7674485122781442850828) (lf 11879669901) (lf 11879669901)) (lf 1843401) (lf 2089087) (lf 8855446045267516456984))) (node (node (node (lf 900812293645844612) (lf 9297978760649094119464) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460787) (lf 103366039699506) (lf 134702859460787) (lf 134702859460787)) (lf 15638257831) (lf 3539277)) (node (node (lf 954846693886673028) (lf 8265006136212335362102) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441187619047669808) (lf 12617908272) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140203907735787) (lf 3383707)) (node (node (lf 100616656707719) (lf 1080973869248512072) (lf 100616656707719) (lf 100616656707719)) (lf 100949364644900102929432590) (lf 9298276040563618513108) (lf 83567984214040)) (node (node (lf 15906152589) (lf 134149814779916) (lf 15906152589) (lf 15906152589)) (lf 1810587) (lf 3482023) (lf 12080021532)))) (node (node (node (node (lf 1335435) (lf 15033171996) (lf 1335435) (lf 1335435)) (node (lf 4228210703) (lf 1071944682177413140) (lf 4228210703) (lf 4228210703)) (lf 1040479) (lf 3391773)) (node (node (lf 1171471) (lf 9150593959243499175976) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 96768029491236) (lf 105015642841255) (lf 105015642841255)) (lf 136905372803241) (lf 3539297)) (node (node (lf 10805780617) (lf 131954818023496) (lf 10805780617) (lf 10805780617)) (node (lf 46734412161093) (lf 15838576696) (lf 46734412161093) (lf 46734412161093)) (lf 13577312605488510795824) (lf 139651063988252)) (node (node (lf 31338833158153) (lf 6493893499862860808200) (lf 31338833158153) (lf 31338833158153)) (lf 7583965261) (lf 2056315) (lf 7084369463003828371480))) (node (node (node (lf 10000375941) (lf 954873077803057180) (lf 10000375941) (lf 10000375941)) (node (lf 7583703081) (lf 1044916484390191124) (lf 7583703081) (lf 7583703081)) (lf 1990891) (lf 3326259)) (node (node (lf 1225005487863463944) (lf 123157382692916) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 66524816023605) (lf 96768163708966) (lf 66524816023605) (lf 66524816023605)) (lf 16040943787) (lf 3162479)) (node (node (lf 12751995022) (lf 136353669906516) (lf 12751995022) (lf 12751995022)) (node (lf 57729259970569) (lf 130855037943876) (lf 57729259970569) (lf 57729259970569)) (lf 1990771) (lf 1597516)) (node (node (lf 128104447385737) (lf 882808890184990728) (lf 128104447385737) (lf 128104447385737)) (lf 12544200348022960848916) (lf 14020088513050675347548) (lf 7600923333064909127704))) (node (node (node (lf 2751668233) (lf 1144037459110920220) (lf 2751668233) (lf 2751668233)) (node (lf 31339638579237) (lf 792724804620124198) (lf 31339638579237) (lf 31339638579237)) (lf 15638241477) (lf 3227973)) (node (node (lf 29139004497941) (lf 105565330604086) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 97868346441776) (lf 1564735) (lf 1564735)) (lf 16175177957) (lf 3506553)) (node (node (lf 10773348927599102173218) (lf 1135012667535753280) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 59928551710733) (lf 139104933028083) (lf 109956263641123)) (node (node (lf 15906201765) (lf 10738565132) (lf 15906201765) (lf 15906201765)) (lf 1646745) (lf 14093884494345342271550) (lf 9372080980121890029592))) (node (node (node (lf 1006739467) (lf 116559507521576) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460773) (lf 1310776) (lf 134702859460773) (lf 134702859460773)) (lf 66528037642341) (lf 3375445)) (node (node (lf 1677910035) (lf 9298167919530025418806) (lf 1677910035) (lf 1677910035)) (node (lf 1441187619047669808) (lf 114361021104176) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140203907735759) (lf 3506559)) (node (node (lf 1035920284480454790) (lf 9372081006510169096264) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114363102478478) (lf 9298262528114529304756) (lf 1116976278524887064)) (node (node (lf 1062952877965000844) (lf 1071944681774759950) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 137453719077018) (lf 3178765) (lf 1116991671687872540)))) (node (node (node (node (lf 7158066364012550996100) (lf 17046683676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600039) (lf 846766899831537684) (lf 7449600039) (lf 7449600039)) (lf 193520556818524) (lf 3522845)) (node (node (lf 13892706443) (lf 9372026945722454507560) (lf 13892706443) (lf 13892706443)) (node (lf 104465887019174) (lf 103365099323428) (lf 104465887019174) (lf 104465887019174)) (lf 9150666052579048063144) (lf 3260771)) (node (node (lf 1270030489893355530) (lf 14227767372) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 97926681115943859833552900) (lf 12752224318) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507192107217) (lf 12080144436)) (node (node (lf 57728186064937) (lf 792721504474628104) (lf 57728186064937) (lf 57728186064937)) (lf 7584096337) (lf 8523833459) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 113254932774940) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 1044938477575929876) (lf 16174817457) (lf 16174817457)) (lf 8929278100447367282850) (lf 3522871)) (node (node (lf 1225023082331226120) (lf 139650057355316) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35737953443865) (lf 12617826342) (lf 35737953443865) (lf 35737953443865)) (lf 68727060930667) (lf 3457393)) (node (node (lf 15101075617) (lf 136354475212896) (lf 15101075617) (lf 15101075617)) (node (lf 12101532530700077023240) (lf 130857722298476) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 137455330025650) (lf 15033720928)) (node (node (lf 8560081976655523119240) (lf 104462731952136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 974919) (lf 139104664527037) (lf 9298023787849274884120))) (node (node (node (lf 79791760605869319544422404) (lf 1135043453861691420) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987412517) (lf 93469226237994) (lf 64324987412517) (lf 64324987412517)) (lf 16443547845) (lf 3424585)) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 1098975073886732336) (lf 8523341879) (lf 8523341879)) (lf 1957999) (lf 3375485)) (node (node (lf 11342749829) (lf 8855446067257749012544) (lf 11342749829) (lf 11342749829)) (lf 59928551661581) (lf 139104933028069) (lf 1135030259721961539)) (node (node (lf 12685025445) (lf 846773496364531724) (lf 12685025445) (lf 12685025445)) (lf 761883) (lf 17114710206) (lf 900812289282998300))) (node (node (node (lf 10403029131) (lf 138549740404776) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319574692) (lf 13154648132) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 66527500509225) (lf 3490133)) (node (node (lf 3691175943) (lf 9372080996614564446262) (lf 3691175943) (lf 3691175943)) (node (lf 106115691323553) (lf 134152230699056) (lf 106115691323553) (lf 106115691323553)) (lf 1080995317913796814) (lf 819744752580083736)) (node (node (lf 31338833174565) (lf 1144050653250650188) (lf 31338833174565) (lf 31338833174565)) (lf 44535523156041) (lf 8523800691) (lf 6715371531134182948888)) (node (node (lf 4228259883) (lf 7674638246268285353998) (lf 4228259883) (lf 4228259883)) (lf 6510321693) (lf 3440913) (lf 864791188308672540))))) (node (node (node (node (node (lf 1204357) (lf 1135007169977434140) (lf 1204357) (lf 1204357)) (node (lf 7449485351) (lf 936852086116188174) (lf 7449485351) (lf 7449485351)) (lf 6241755165) (lf 3375385)) (node (node (lf 13624500363) (lf 8855301938875533361192) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 16375873652) (lf 31339772796967) (lf 31339772796967)) (lf 136905372803303) (lf 3318163)) (node (node (lf 1261038683667218452) (lf 123158187999296) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115624206496) (lf 134152364916786) (lf 106115624206496) (lf 106115624206496)) (lf 62129856946281) (lf 286748)) (node (node (lf 57727649128487) (lf 1540179) (lf 57727649128487) (lf 57727649128487)) (lf 6510223439) (lf 66528306077753) (lf 6715425574329711493144))) (node (node (node (lf 4630618117) (lf 1008911876090232860) (lf 4630618117) (lf 4630618117)) (node (lf 4362477609) (lf 8781442893991406600212) (lf 4362477609) (lf 4362477609)) (lf 1892581) (lf 3326245)) (node (node (lf 3288457225) (lf 8264961099116549947444) (lf 3288457225) (lf 3288457225)) (node (lf 35737953558553) (lf 1098981674178215972) (lf 35737953558553) (lf 35737953558553)) (lf 1925227) (lf 3309929)) (node (node (lf 1279072873654468628) (lf 17046683724) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1026937276495052932) (lf 13960183888) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507057660081) (lf 12214362166)) (node (node (lf 97318121824421) (lf 8560036922513145774088) (lf 97318121824421) (lf 97318121824421)) (lf 131956429430990) (lf 17114816755) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 1117005965339246620) (lf 9597689991) (lf 9597689991)) (node (lf 100617462112403) (lf 129752305074196) (lf 100617462112403) (lf 100617462112403)) (lf 7852630117) (lf 3408193)) (node (node (lf 10403094675) (lf 9150449850652492824628) (lf 10403094675) (lf 10403094675)) (node (lf 94300641436780481776877608) (lf 11408965674) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 13429788193594314408036) (lf 3342709)) (node (node (lf 417827) (lf 139654083887216) (lf 417827) (lf 417827)) (lf 15638077641) (lf 68727597867061) (lf 16644595832)) (node (node (lf 128654337392778) (lf 134149546344456) (lf 128654337392778) (lf 128654337392778)) (lf 1745097) (lf 1139548160517701820) (lf 1134990677303197720))) (node (node (node (lf 110512261243017) (lf 9150395800859894513704) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 936845490254381104) (lf 64324987297813) (lf 64324987297813)) (lf 7047274535) (lf 3440973)) (node (node (lf 117108257235077) (lf 139650191573046) (lf 117108257235077) (lf 117108257235077)) (node (lf 139650863194294) (lf 1044938479454978096) (lf 139650863194294) (lf 139650863194294)) (lf 8523735143) (lf 3506557)) (node (node (lf 1368103) (lf 9372081002112122585152) (lf 1368103) (lf 1368103)) (lf 100949364644900102929465414) (lf 139104664461525) (lf 10200776728)) (node (node (lf 15906250893) (lf 936852085981970444) (lf 15906250893) (lf 15906250893)) (lf 104576584825608356753915930) (lf 3293443) (lf 1134999473395925020)))) (node (node (node (node (lf 1204359) (lf 622620) (lf 1204359) (lf 1204359)) (node (lf 4228210727) (lf 87970862792724) (lf 4228210727) (lf 4228210727)) (lf 16980353237) (lf 3490073)) (node (node (lf 5167620109) (lf 1080956277062467624) (lf 5167620109) (lf 5167620109)) (node (lf 93696104730989123407855638) (lf 792723698129174564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 132506789388457) (lf 3473761)) (node (node (lf 88520954912905) (lf 139650862661696) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 13153894456) (lf 1614019) (lf 1614019)) (lf 62129722695729) (lf 109962102112284)) (node (node (lf 31339370061861) (lf 8559919828922833928200) (lf 31339370061861) (lf 31339370061861)) (lf 5436448841) (lf 1693419988264484920) (lf 8855247886883911794712))) (node (node (node (lf 10000343173) (lf 1144019866924613660) (lf 10000343173) (lf 10000343173)) (node (lf 925745) (lf 97866467393556) (lf 925745) (lf 925745)) (lf 1925351) (lf 3162411)) (node (node (lf 5435924489) (lf 12080218164) (lf 5435924489) (lf 5435924489)) (node (lf 66524279136281) (lf 792724797640802342) (lf 66524279136281) (lf 66524279136281)) (lf 7449960491) (lf 3244397)) (node (node (lf 10738679950) (lf 138552290541646) (lf 10738679950) (lf 10738679950)) (node (lf 57729259986953) (lf 16376103028) (lf 57729259986953) (lf 57729259986953)) (lf 1085498367919390896) (lf 12885450816)) (node (node (lf 128104984289447) (lf 96766150443016) (lf 128104984289447) (lf 128104984289447)) (lf 1744981) (lf 1711436586065756268) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 1080987063388209180) (lf 1122313) (lf 1122313)) (node (lf 1089970077883973778) (lf 103365100175396) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 6778560549) (lf 3522881)) (node (node (lf 1220629) (lf 8855364995867386429492) (lf 1220629) (lf 1220629)) (node (lf 16980123837) (lf 114360618450986) (lf 16980123837) (lf 16980123837)) (lf 16175177963) (lf 3424633)) (node (node (lf 1466531) (lf 7822320312737077985344) (lf 1466531) (lf 1466531)) (lf 5302231115) (lf 68727329169461) (lf 954870336271843392)) (node (node (lf 15906250923) (lf 78074720927756) (lf 15906250923) (lf 15906250923)) (lf 2040033) (lf 14093884496544902529118) (lf 9371954879332323426328))) (node (node (node (lf 7379454317793297612932) (lf 9371765736944066543656) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517816152213) (lf 11946688562) (lf 99517816152213) (lf 99517816152213)) (lf 16040911015) (lf 3359055)) (node (node (lf 954862087250813074) (lf 9150449851752004452406) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1441187619047669808) (lf 8707718983484380266544) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 132507192090831) (lf 3408255)) (node (node (lf 127005875314855) (lf 8855365006862502707272) (lf 127005875314855) (lf 127005875314855)) (lf 100949364644899552838074382) (lf 9298276040563618513076) (lf 954846689523630104)) (node (node (lf 846773498378748044) (lf 747685508603494414) (lf 846773498378748044) (lf 846773498378748044)) (lf 2056395) (lf 3514795) (lf 864790088797028380)))) (node (node (node (node (lf 1597579) (lf 16107044892) (lf 1597579) (lf 1597579)) (node (lf 7449600043) (lf 10738630676) (lf 7449600043) (lf 7449600043)) (lf 1843297) (lf 3440925)) (node (node (lf 122891) (lf 9298167911833444024360) (lf 122891) (lf 122891)) (node (lf 12752183474) (lf 801730897383931940) (lf 12752183474) (lf 12752183474)) (lf 132506789159081) (lf 3162467)) (node (node (lf 87971199090824) (lf 136352864600136) (lf 87971199090824) (lf 87971199090824)) (node (lf 46734412128261) (lf 16375513144) (lf 46734412128261) (lf 46734412128261)) (lf 13577312605488242360368) (lf 13087604776)) (node (node (lf 57728185999397) (lf 78074452492296) (lf 57728185999397) (lf 57728185999397)) (lf 62128917192777) (lf 8523849851) (lf 8264961083723387158552))) (node (node (node (lf 11074117765) (lf 1117002666804314140) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1098959680723943444) (lf 7583834161) (lf 7583834161)) (lf 1925315) (lf 3522869)) (node (node (lf 1225023080049508360) (lf 131953475846196) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339638497305) (lf 1044926379994841126) (lf 31339638497305) (lf 31339638497305)) (lf 16846250155) (lf 3285391)) (node (node (lf 12751945870) (lf 138552693194836) (lf 12751945870) (lf 12751945870)) (node (lf 57729796874249) (lf 130855843250256) (lf 57729796874249) (lf 57729796874249)) (lf 7852679219) (lf 13826023502)) (node (node (lf 128104984289417) (lf 936852085713534984) (lf 128104984289417) (lf 128104984289417)) (lf 12544308438262509879316) (lf 1711436585663037532) (lf 7822284261949826400280))) (node (node (node (lf 4899151881) (lf 1117024657037197340) (lf 4899151881) (lf 4899151881)) (node (lf 31339638579221) (lf 1071947981517602854) (lf 31339638579221) (lf 31339638579221)) (lf 15638241445) (lf 3293509)) (node (node (lf 46731190542357) (lf 109963377180726) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592311) (lf 103365904629808) (lf 4362592311) (lf 4362592311)) (lf 16980517101) (lf 3539321)) (node (node (lf 10773348921001831055364) (lf 9150539929242110165056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 59928820162629) (lf 136905641320629) (lf 1008916274136809539)) (node (node (lf 12684976269) (lf 90169349013516) (lf 12684976269) (lf 12684976269)) (lf 2039961) (lf 140204578824383) (lf 819747494782369820))) (node (node (node (lf 1812045835) (lf 123156577386536) (lf 1812045835) (lf 1812045835)) (node (lf 134702859460757) (lf 134153036365940) (lf 134702859460757) (lf 134702859460757)) (lf 66528037642313) (lf 3391829)) (node (node (lf 1677910023) (lf 9371954895824997842998) (lf 1677910023) (lf 1677910023)) (node (lf 175926222979120) (lf 127555160834096) (lf 175926222979120) (lf 175926222979120)) (lf 140203773485263) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 1080977167783411788) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 130855844044942) (lf 9298276040562678857908) (lf 1134990677302804504)) (node (node (lf 1062952877562298508) (lf 10738581518) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 6510321749) (lf 3244301) (lf 1135006070465789980)))) (node (node (node (node (lf 872488965) (lf 900825483422728220) (lf 872488965) (lf 872488965)) (node (lf 7449403407) (lf 9002749779680795328532) (lf 7449403407) (lf 7449403407)) (lf 193520556818512) (lf 3178789)) (node (node (lf 113259295359110) (lf 9372062974519473537064) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558581) (lf 1044925280483213348) (lf 35737953558581) (lf 35737953558581)) (lf 8855486620552901755048) (lf 3309923)) (node (node (lf 1269907) (lf 15033172044) (lf 1269907) (lf 1269907)) (node (lf 1026937276696404162) (lf 936856487249707076) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132507192074449) (lf 13087703092)) (node (node (lf 57727649128457) (lf 10738532360) (lf 57727649128457) (lf 57727649128457)) (lf 132505178595529) (lf 8523833451) (lf 109961363914776))) (node (node (node (lf 13221798021) (lf 116553870311452) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 1098981673104474132) (lf 132504104607913) (lf 132504104607913)) (lf 1876069) (lf 3178809)) (node (node (lf 1225023082331209736) (lf 7379562419573154644020) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 66524816023593) (lf 104464745218086) (lf 66524816023593) (lf 66524816023593)) (lf 62129722712141) (lf 3482023)) (node (node (lf 123158188531864) (lf 138553498501216) (lf 123158188531864) (lf 123158188531864)) (node (lf 12101532530700077006856) (lf 134156391448686) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2007157) (lf 15033983072)) (node (node (lf 1044928033423917192) (lf 8560172030501967134728) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 581655) (lf 139104664395965) (lf 9371810764144247308312))) (node (node (node (lf 92919001325703) (lf 1144050653250650140) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987412501) (lf 1071950180540858410) (lf 64324987412501) (lf 64324987412501)) (lf 16443547813) (lf 3457353)) (node (node (lf 83417800140907063963435012) (lf 123157516910646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953575607) (lf 11811618864) (lf 12953575607) (lf 12953575607)) (lf 7584211047) (lf 3391869)) (node (node (lf 15369314469) (lf 9150593972437638709312) (lf 15369314469) (lf 15369314469)) (lf 100344237589254090412032012) (lf 139104933028053) (lf 1144052852273938467)) (node (node (lf 11879620749) (lf 7674638245168773726220) (lf 11879620749) (lf 11879620749)) (lf 1007699) (lf 140204511707326) (lf 92364077334556))) (node (node (node (lf 11476770955) (lf 139649252048936) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574676) (lf 13959954512) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 108807751488355205487820872) (lf 3539285)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (node (lf 106115557105825) (lf 1098976173398360114) (lf 106115557105825) (lf 106115557105825)) (lf 1144046262788374734) (lf 10939990040)) (node (node (lf 22542605918217) (lf 1144052852273938508) (lf 22542605918217) (lf 22542605918217)) (lf 53331750412365) (lf 8523800679) (lf 92369177608216)) (node (node (lf 3288686607) (lf 96766553096206) (lf 3288686607) (lf 3288686607)) (lf 6241820749) (lf 3457297) (lf 900819985864507420))))))
set_option maxRecDepth 524288 in
private def p21168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4434686930da21b543058c8697eb10445fa4c238812308a643c2c300b611f464346178812185a649c41108393246156857b0b151b7e2bc85970812151c36f85b0991f0e5c28b4c8d8b4a168c21e465d8da21972645cbeb02191876328861c991301540864c8798de042a375c58f0d961bb420a86eb0ba131461528c50990b2e842c74c838ac2164a640c2ad18ff15ec2c74c7d845205a452a4c7b88fa016418a833e98f30b942ed43b5875a0ed263bc08f0251317662e82f698eb152c5d84c73880631c606b8bb098df0f042c74c6d857e0bd2635c66f0bf530be2038c2e98d3146436786d10d75185e06e86168bcf000434385e698cf01540854c65875a033c1db4c63894a1832627c407189d19f6349867c8c07194430145fd97d217f2337c6ed0cdd318601780688d7310542bc86b898930b7462446b989c2145c2ea8bc50d71317e1f283db024d31760838c5b97d2192262cc3ad01ba152c20183b698af023c1c080ba98ab1a54629c64f05ed314611382d705d930ae2088bf5179230aa35ec6bf0d79313e047812a989b11e42c74c4588223112625c22705b60bd24d1cab30342268a621c2bf18851a8621280c50d42190c31a4c4982d20a4a623c39f06ed31166098bf49887089c17a4c4181f20a440c6810a987f035c0934c278af2165c16d8bc08dbf162c61386de987b10241d680d70a8a0edc61dcc1d0b152f0620a8bc0987314fc2e24c378b2e30d2611c3ad01ae308a61ac547175930ce23b833c9863103c2e44c2f811e04925d1cb4f0a962e8a616c0e5003930ae15a82f0980b10441fd8597180930a606e84030a96185a613c6e10d99186e30d86930dcd30965fe8588984715141db4bf788220ff45fb841c98432e7c1794c1f87da04c260ecb650d99306e2a5858a976715e45d94bad88220fec5d64c19875a0c541d946398dda18e260bc6cd0b1530565e286ca8d031bb434083c298272f2417a464f8ca2193a379c6f30ce31afc3384c118b42176a607c0570215303616b82f09817035c0834c09811e2752603c5470b1530162e88bc7083903161468293018a0912601c4770b1d30061cb841897ff11b424f4bfd877a0cf25fdc05702092fe61cc841a97ef1a2437686eb09c217525fac3fd08392fce270851697e329c453b8263149d2fbe1f985c48c771b4431d4bed87fa10740838beb8d1a2fa6368860a977f0b645df8bc2973f2e7c37542ef8c8a0bba5f3c4f506e52f96171813107e6176a5f1c5a90b4e10f25f0c5a70a792f7e5348a5b042629525eec22d05ed2f6e349869080e70324125407180e2000c0394bd9881a17125ebc22b05e52f5615382f0975312345d445578aae158c21e4bd1845a0bd22aac5550aba16845e84bd381ae185e1d6861697a317645e7c4ed09e210f25d5c41517552ec61d68bb08c7b194431e4bcd969e2f2e1788bc98d221a4c3264bc78d122f1637686ea978710542c082d90ba12f062e88bbf8dd61bb432282f097570fec5d58b9c977b08b41794bbb8dc21b7a5dcc6e30cf20eda5dbc67d0d261b9c2d8465b8dc2196a33cc6d10cf12ed61d683b716ce2d3a5d9c4150b2e2e742e886df0dc21bba5d8c3b7020e19de33b86e10c11185e1db86790da2185c0934baf88d617625d6c5b1175710745aecb5d0dbd2ea6243843d0b5213b42ec4ba78aaa157421e46158dc218525d2c04f01792e8e2c58ba18d221a4c36a4b9f8dda19125cec5970b612e6e090813082af00ac0ab4b998582042a21cc4b509f5032e21a84390196093a5cbc6d50c1f1a4c3074b8988da2e22139c14f04e52e5623681af17012e4e23584fa84e70324139869a8caf1a1c32b4b918c52187a5b4c50716d12e3e03c8090971b053c217843502ee003c1284b8b829e00340098177086209425b4c4a9098d00f601e83b901e11b1e01e8b688bd717ac3634b89809605da5c3c2e109f52e1621a84fa8d571b243574611821617c62f886108b97109435586d90d2d170e2e183eb0b950c9e1878326970711ac24e46c58d6e1b125c0c04b02e92dfe0b88173001a10bc0e346b38bd61aca314c6d90c512df60a4803f08c205925bdc6ab099118ce21285eb0d4117962f2863296f30c3c01f846106452dde187803f08c20c92317c6d90c5d25de26580910bf31ac434385f892df17dc36486548c431abc0acc6c90c4100a6225802902b11a6e29c824e8beb17d4329809101ba0c722f1c5e30d3610924b4c53904e215ca1c4c977071225b41c0896e87130e541c4896892ef0e6c1c7838512ed2dd60e081b908ae126a5b9c08707e92dc604184b3038d197e2bc858f0bdf0bd436786d10c9117b621085d907de0dca084c6d30daa17b42f7865f0c1e0cf41df8108894b1afc32f44a3894a109c2514b6f896a13f25b6cb55026e2dae090801c96d30c3c1dc845d064d2d9e3458b658dc219da5b1c6790da2185a5b0c3fd024a106c5afc61516bb1b843454b5b869e0d7a339c5ef0ce52d6629d824e9347268c4d4818b1359140625a81c689ff140421784fe96af12b42634b55823e04da5a9c4530935134626884d908792d46157858a969f10441fb841c969b047c07548a9969a22a447782a1118d2d363dd8799053e1e42454c2b3054e22a25a5c3f907260d7a5a4c411073a107a5a3c3f908220e4c20c4b4580fa02041fa4b438282055a5a0c0350125) (ReplayFast.packedGroup 6 0xc541b14d758ae22a1a6b9c4010a8a2ede5db83b69ae305642fb4d6f83de2dc40fc4d6d89ae07e26b5c4d703e1305660a858e9ad30f6c6494d678baa2f1e5e3841a9a87114c6a14d6581f2041a6b1cbeb192535862a583ff19f1357e18a83b49abb162c6adcba1083535662bc857b11ed355e3438be90b1e0f040834d3f880234fa68dc3151a3535561d084229aa708e40fc46f78c7a1bda6a8c39d0835353e2b485c29a73035469c4d4d97d2302a6a5c2c3191103ce06b8a3881df03cc00380ee8d530e4c04786a88d6b035c35a4d498a8a162a69fc0f90a9e34fa64fc5db193e17726a3c46d02ed3516002806a8cb3035415086b48003023c04583190cb200025f9c22f17e5350e22885c29a830b8c60840518c6601440004d3f85422ec269ec2bb174534ee1668561060634d669a85c29a730a840834c678586319a69bc53f0d0e2d42303c6390c0d34d6292859299f7151c67d4d33847e0c0a698c6951a5f180c05e4d2d87ee106a643c581190d34ae2358be29a53015c23b8b969a4f08bc56f4d258af2162a309c6130cae0c62691c68d17d21a2431c80f9020e042c067804f04fe07041218167052134860c88ade9a3f01543644af38cb2189a27ccaf3076228a227bc4f909ee10f268ec45b064532ee06e8a4086c70ecc65d83629a370ffc5ad8cbb076534661d98c1d983a16222b7c4310add345e22e831e9a2b1b54689cbdb19253446151858a996718545dd8cb29a1f0f841b04d0d97b6106a190c0390641342e24a8c828dc30ca43704cb987ee0e2c18a8cb89a13012c0bb4c8188fa32021b4c09b06d12dee3418b7a8b97172c2654cc18b0232d2248c4910879118632e868719810c9e23083269a0f15ec5d14d0589ba1772338c6710d1d340e16a84dd0bbd340602481ba86bf1824047835e99ff03e41578c0a99fb0b940984cfb8576162a67ccc3b076d2fe602b8bf899ef12542c94cf5880203642a783b6999b0b9414b433f8a7e0eec189833f199a0cea679c2e50bbd33c604a813699df0d84334861899db011c0354ceb801e03aa632c53f18c933a62cb85ce99cf0aec0838ce58782162a1afc4070c2a199409283e306bd19de33b810c99c731642a58c3a8a7b092429e4ce187c2173a66fc35109de0dca66ec2bb0dbd336e25484410906132434b86a49987330c5994cd98b2e335e2bc85ce972f33245cb8c7e99ab00bc0354cd385ba1742668c01301d5333e6648b9716a133361df858702152fe623b833f067a0c4c1df83bd020a16240678bf8999715e42e84c7f855e31fa505c4e30136282a664c0f9055e042a663c5791809331619483688bd312042f486a4998700cc1904cc18a8a309623b8c24997f08bc05e4cbd87ee15145a78b6796ce0eca65dc6690cf532e61da8b650d16106a339c6730d8132de2bc8cb58b2e1742659cc5f0b6132c62618514995f1b8c2d84cad88ba0c8a2bbc53f097616d22b8c577085615c2655c5450802305e1db8bb116ca0f0460b4ca988362d9c1db4ca788de05da64ec2d5026d179e2f3861298df13842ea4c4997d21a1c6378c0a988305b414d4bed97da16225bfc68716fe2f9c1898bf98a7e0eea5e9c10b17d22f4a5f6c3bd06712f9e23b859097a71a341224bb58d1209125bfc65d0d0e11dc19c83bd0b1d2da627a8b618b421762376cc970bb11b861a783668db70ff420d46d989c2173a368c4e105ba1752367c455063d1b261558c9c8d7f1a3420d46b7855631022fac30b0be91ad62088bec8d5b100c5e946a988222d8234fc58118911a761fb8bb48d330e7c5f3469388222fe20abc44f02ad19460a68b7e883f11045b44029828200a2122c411083d07160a38244828b05140e2431986160c6218dc30b06350c76185831c82ab05040aa436988260da21dbc3ad076d0ece1d683b28ba310542e845d3882a174a2e7c4150b9d0dbe209836e86db104c1b6436788260d9a1b5c41306d5054e0a081528c6f194431b46018d261802330c6930cc1178636485e08bd31b6c2f446978db61ab2334c6bf0cd117fe35f85fe8c5b1afc31643c38da20f0a315c6d10c551a1e36886ce8ccb1b8433243e78dda0f9a318c6ed0c61190e32186a88cb3190c32c411d8d0e04722f9c6870be5190635b86408c0b1adc30246838db21a0a342c6d90d69109634e84248d071a5c21246138d3e10922f4c69908490f9e34283e687871a0c1e1411d8c260472000c5e9000117862f08000994b119c0b5c14302d530062088c008837104420d45d5882a17525a8c57b16a101ce0a780729713052c5c44b8182962e025b8c14d16e125a622f89688d37053c34d4b59829e2d62280c14d0a0105960a48164863f0c3c18f4325861e0c920bbc14b02ed05d60a5817482e7052c0b94171829605c2190c30f06410c8e1878322838f05340e3424f829e093a128c14f04a1092e0a7824a849b053c1264ca385c230425cac14b172931ee1c78c7a994311c42c94c9f8b52169c2788ba90aae164a64ec0f9083310440858beb0831326e5a786118c221a5264cc0f90525325e2b38559179d32562d08c7898eb036463a4c8785ba301254ec26504ce2a72305c54f0c151aae11a85168cab1aac32a46178a9e185a335c6e70d2619aa305c3ad0812182a5dcc53f0b25196e1948b5b0676196c332469188ae127a305c5b101ba2ee220ec411083a)) (q (ReplayFast.packedGroup 6 0xa760a7814b05393a7e323861518bd374e6e985169d3b11e41198516909b1fe406c884c986315ac6184e9b86520df419d4e99806a03b230dc61b0b653a5e36a8bdb1d0539d62008e74871b15141c64e9588ee1daa749cd69199517ae5c88ca48aa718d42f585528d871a0c3614e91873202fa747c0cf1aad3a365438a810b0e29d2745c7a90f4e0e443d0467389c619ca2f6c5ed09ea38d61d086e987d20dca30cc4c30812023c1ca81290c32187433486e91c691b861be86e09d13029c17b4e878a8a22ca742cbc91d070fec64946738a2e19cc1b64c5398a61b5a740c2e91cff0b4c53c467b94d6267c0c88a50871b0e3433d4cef811e33bc63b478785520ad4160878698d311dc2bd8c6887670c541d94e7d8c0619fa33dc3ff062a11dc33d487390e611e448a43b387fe0eca73dc9e1135e02844ff445b857e0aa4435431f88b60c7a73cc3ff062a0ecc2c3833897db02240f7467b876619ec5b284a50d9a2fb22f7c5ef0b1539de1c08b5a9c3b151470e4e3b88ee31fa452c2bb055e22926aace3b0d9917b627a85ed1aa939d606c8bb69ce715ec154858a9ce3114424d4e6f8a8a16c2736c57b0c8a192431c868717d20a3c5a8825f020d39ae23b838d0a2d386601b84688adf109c2b744db884e136a219c1b91712070a193c433086e0c4470c403f807e0c9a734c3150f4937466e8831e8bfb17f405e4e6780760592732c15b050537366e6827c9cc7032412740619a0201840e146b988ee1ae2730cbc50da1021e04381c6829b05240a681ee8d7308bc35c4b9780aa11e45cb4d5382b6354a26dc42f09b512ce25981c69cbf08f41844e5d808e01a270ec5971c39396e17085da9cb306ec72081c29caf165c4a34e1d9c3a32da72ac5471c85394e1bf8db488d3117c0b24425851e0a4c0e2846908493946157857b0d0e18ec5a8828f0a7e090c13f4e4f97d2319a726c5a10b8d360e0f885a51b05358615d8d609a0334040e14e4b80ae235a724c23d0605391e267843c9a0334040354e458a7e3852721cc930d1a1a1c5f48ce69a2315ec6884b67862a2cca1c5c38b062a2d9c20d4c75857631d2720c04902ed364e2148d929c7f152c1db4e3d8216163c0278471038138ee5dd8e398a8e16c263acd61078231d271bc22d0af2138416d8b9e9b0f0e542718d870ce612426c3c4e31b0d31a6634858e9c6b16cc687c3db1a1d31d61ff8c749c67130c2d749598582163a464c489091e2f8a461c8c90a8e151446148c99192152c4ac4e3182b606e2717c40f0b422d12575cb0f162a0d744f24ae395c62bac1d88a249c5b2c5c51c83b1161d1796023802d00d910962f284249c571bcc6c34e29850609ec29c82509c4f101418a8c3a9ac303646b04415882a2f1434083df1995357e1ff8d5e9b37064c6cd4dbd8af636f263bc40718ed34e607c8d389b870b2c6e146d18b021b42654c3f719510a36132828c9c4b0b3470f4e238b2e2f0a0abc14102ad388609e8be48c2f1a3c35e851886cf0e0c19483668b1b15ec157858c8c17185c1f2860a997f015c65f4e1f8ac2170a5dbc54f176d38763778bbb0b59386e1658308943f286451b8255143d386627d83789c2f0fcc2e34e1589ae0b442e14db987ee36e46964d3d82b608e40e14cb18582041a2dbc5791a7912461ca8cb08917122c24845af8b5e0f6c2db4e13809e02fa708c04900d12e7e17a8b9f0ba9383e62a8b4e9c1b11b40b94e0b8a6e0712704c6270d66131a703c46f02e5381602581709c0712a42644e01809205d26ffc04902e137f60248dfb88da05d20a2c4ad00f205126fcc1ad1bef01246fac46f02e937ce021816a9b37111428584651b3605526f8c50b1bdf11942414aa788de2e02146c261154d0a2e14683c1051537b60108b429bd7112c6f28de98c4213226f3c465088a366c6f2c0251685378e1a18b789bc300b46d74ddf942e29441308a749bbb13cc1b94ddb89ba0de26ecc3830835375e5e58c92864700cc22a8345064523ce15088f29bab071c0f74da59b4a09126e9c6bd0d1d36966d2868e9ba3116c22e85c29b9f001c0494dcd8506372e06482509b93001400980ec9b8f000c00780ec9b0307e425a8d809b7708f46dd4dc5859e34ca6e1c239060537063018694826304e40984dbf811e02fa6dec2ad145936ee16783029b732d7c0944d5b84aa2942684cd5b0b1d2bfe0b48ab89533018c54bc05f003928b623c8c85192528ae00980f0943328ac5168a9904ca2862516c26304c228b2515caff1456099c54b43dd806a03c2095c46f1a11048e09183dd025536de3d585470f59159e20784d30ace17021ecc36b07b2106a6dac3f9083536ce1fc8391083536c601c8daf80f6024a6d6c07f012536ae1cc8057048a2fac6644da98a660dc42964da7886610dc27e46ed8dda17126d2c6bd0a29368e1fd841a9b43000c0494d9f840a295a376c5a10dd9367603d809e9b37120c6ccc6430c4d365e04185009b2b2d445d08bf49b2710d42b94d918b0230126c7c11f026136362a7869c97632bcc18c40cd823e0332046c0d51761000604680009b170dc41d34d8986fe361e1a7836a9b0b07c46c1c1f91b0301fc0e34d7f89ae171a5d8c403176135f62bd8579101135ee17185da9877151461d4d7981ae285a638c40301f231c26bbc057199130ee61d83b29a7f036469f436387fe) (q (ReplayFast.packedGroup 6 0x354e1728f06943704fc09a4a1985ca3c1463c471980ae015438c425b84b6286412c825d143518363448e52894b03e41538c0f00ae0c5430684a51d352a8616d8cca943f0b2c6a9425b9432287c12b825b154118860da8ee8898f12a422584c70c4237b270bc3ed1c2d3de66e08eb299e304646784e4789aa391a7bbc303025a0c227bac0a314113ad623b8eb49b4301ec6d08d9c9ee7125429645778b2615dc2964d478372351c0e14b7582ee2dd232cc0f90cb13dc61538ed29edf08b47b24f6d8de22fa45fd4f6b8c923b4a339c3290ce50d8e04783629ed32f1476a4b538b422d4a7a9c0ef14713d2629f85c08dab015c23b839b18061b4c36a84a50c1e3d22794c0d508063ca2361c0571ea505f60be8ada8a7b156c29e444d9d5e3cfc22686c29ecf117c5424f5d9eba2d1a5afc08f168e2d7c09145cb8a2a16742cf85ca98370ad460d4f659842174a7b1c2c119553d862bc8b9e9ea70acc7a9468185ca177233ac6810cea0eca2fec0f90bf939f606b80571abe39f46df4f5f9df204ba7aecb5f18ed3af607c8ebc849f10c41274f5b80f62d027acc0570652026c1c280bd18d60db27abcab703262aba695c5dd1a56176a085c05b02153d5618a865a8c0336fc30082ec9ea7036433b48a581f222927a8ce070bb93d3e7038b609e9b0e7c1b94e3f8862128268fc3931a3d17ee06c8e3e87b301541148387013602f42fd85ff0cde1a3c1ec46ed881e168437645fd80ae303c115809b0bf9382e5f58d6497ff06bc5ff40c18182382a7a5c3b114f934760198d1c9e930cf46074e6d81f239b25ccc335173132ae06b8caa8637113c18d8af395e6055a029c04b013d014602980509e8f33f41f98cf29e8b015c1c280b69bb30ca41c2836c99c33a8417a453d8b4614f21b3cdd909d21a243378bc519c20d9a7a1c2a91e830b5c7644f3f81ae0ed2335c66b0b65395620480d51ca93abe2018eae995f19e41f28cae9e7b316c0864f3b805a01ac73bc00d0125049620180d702490cfe203808f1ced040619f80cf021a04142c381009e73103c1fa4d1b8a8a346a79bcbf5057e315279aceef08353cce04a80a3026e0b541794f31876216c2748c0571d211806300864c88bf0dc427f427988be09e2797c5790ba92b06560821f14193cb65968acb04262af2795c2bd01ae016c33b4c8b9916324a794c54b057633e2355c4790d553b265e58bf492df3b244a44673813619ca4abc96f0121230e461896312ae153c4634c1b8af2306a793c49f07a61272792cb0b155205f455e4d4f85be0942584cb2f0b0e2ca254eca31153a2c22269c4d31a9d2e460108df317222d0a791c44b1bc93c862a38b169e3f0b745864f1d85aa332a730ce610d11387e26b8e1e9e3715e476a4f199a260bca78bc2a918193c561548ed29e270b0471b4f1185a62c2a787c0f9055e041a5dfc2a7177d3c362bc82c11781158e2b18f0388a2164a309c30b0c25367e5088a7704ca29c2534c35706660c624fac3451e0527be4f78a691b3e27d24f7c9ef041a087c52a49ef93e2081c4f74f0b801a00140364f0994f229ec17c8a6a9e0f177c782c3f3026d35961538d649e07115425046778cee357a780c0d90cee33d2517ca2f04c2096c5804a2f9472095451740df8182037a77fcaa91482096c5824efd93760cd45914efb87a60f3c1d54ef9801e004c04f4ef7825611bc6d384ff09fa31e42148be2967b142c2878b3c9deb0d746f5483f87ee0fe41fe883e9de711e443a4ef1968e3bbe6e080ba9ddb11dc6008ba10b113bae09c8be49dd300c4773c45702c93b9621d824f849e0a5a733c539049909e613c8e669dc7020c0e34ee198b2037433f861d02453b7e023806b000a027a19ec3bf067904061df810106793b463378bc51da13b7616f8304953f064c6f2406f809206a40374a8f951e2a7c0c38a8a9437286c12f8aa097b316845ec42938b020a4a70fc2d11c3d3b6e1a7838101360dac6358c569db3103c2d085c09daf292c58b826115553b5616d8c6e997f0e6c65f4eb387323aca769c2d717a13b461b6836b077a33825cfc4e905b608ac5cf4ecf803e11041ae833506313b365e386d09d97033c081833e971b0a7c17640878972021a5c5c29517162e340e345f5804e17d232dc37d0cb53b262a789349d8f11bc21c4ec587320912761c0d919512ede1fd8bb69d83165c2d949fd892a070a4e6c9cd015a27f2361c6c30aa13afe2cb85d29d7b0aac34f48a580aa229275dc39d1a3d1b2602d86c8914b0aac0854795914a1e2c15187949c2702247094e3f87ee38fa75cc2c10f252d765ae85b29d1f16542e44c07856a301a5e9c39900ae2f4a5bfc4771a2a0e5c3468e8f16fd28b61618a2c9d6f013c69e4c2580ae309275ac5450b113ace02b80bc9d630b842ee4c1d983a0eda64bc5a10ace325c5f0cbe1179d3abe06b83b69d5b0b447324eab857629d21ddc3bb078e2de2754c3f701b2152c721486590ca1e0415c878a90cb0aec16188649c132f0474f82f0975f0ad445a41559c1205525a9cbaf1ce22d4c2e04ea5872e3a92753c2b505821d8a752c40f16fd3a4e16087669a2b0e5c12246cb8d963a4c36a4c8f88ee323a689cd130c991bae2bc86eb0b1e0f6c68a46eb8af21baa734ce690f411dee15a82bf05821dea751c2a9056a1faa750c6450c9a3a4e5e28bdb1d25) (ReplayFast.packedGroup 6 0x69c5dd846516162a942d885b30b0e11141eb85370a0e1c842f448cd95662abc53c8a5707de04b4504809b06f22332557ce8514912a4e1e8878780361e1c5478ab3155e006c5478ab30f0e168417482d3114e1fac5498bf4955f1fb43c488b5054e3b223c3ca8f0b420ba41698aaf0f0e2c2a559c2d711452abe00d83cf11712a3e5578a8f003622e2557c3f319fa006c2ca8aaf02760f2c45a8e8717592abe1f98cfd05d204fc547801b0b420ba416983c50ae23a1c5974a9d80361fb2549cbc914930bc452482f2951f0f5c1f98cfd079e2a3a545cb05161625be12b8a4080370ba400d85a11cfd006e54582e900360f3c09f401b95160ba400d83c5027d006e00d85a105d20b4c2b88b2f0a8e25ba547c2e9027d2a2e00d85a105d20b4c54583d7079615c45974a8b87ae151c2d083cb12dd29a60958abc94bf00ec7734a498b520bac52b8b2d040208345248aca940b2c6c100820d1409295e2eb8b1c80370ba452f8a57082e006c09f456f954e177200dc5a914d20b941f98137053a168417482d30b4e15bc14d829702de2d64731801b087a0f5c1e5857102be0a322b7c5a70b420a6c14b804b02ea2d647318427000e05941eb856f0519295e53482e514be295c2d082e905a6169c49f813b0f5a0acc06a82971cc628c2544c5a1127d29a652f8a570b4229a416a8a89151624fc09d87ad01aa08ac5c686470c2a048c546c08f12492a2e52b841714be29a416a82e9027e30ac2d083d712912a262d088e494d3168417482d311ca0b5c58e4a5f8b423a0252bc5a11035294e10f8213140b28147718ac89493071c0418a08948703bc65d4029889637a40144a3f88de05d450ec00d0a0128062828240936311140c08467090526b628f8d8a9353304c5a749a7835a37f2433c2bd10cd2696213842909f525b61cc839d12d925ae1ca839d12d5268e1c78b66851b2a741468a1d04c628fa432c0c901d91dee12283fb16b91d461fd8bc719b11d3604a8eb28e9708ac117875080a701ec1b880528e6f148c6c5473582963bda372c22f0dc9104e2008c3a805700ac209473388123b0238fc3f91a3d0c6e015831a87171124534431d87f20e2a12fc44f0639030612f80c080df00c40374327864e0042212c3bf08491c5e07c8e5080030c2c00046f3854639b2030c00300c11b9604d8d86882b15e420a46758ef62192334c40d1afd0c76015831c8c37173c3798dd88a070e4c77844f9880e13e41f183e10c3631da27cc407011e0d84677866907ca1b942d944378c9a10b65ed8d508827113c5d88156833b2a1454185071501063627c8afc82fb05f40c689a3033a066c4d3418d82fa2694557819f156d05f60be818d030a061c4d8418d82fa26a40c68ada82fb060c0c58189135905ee0be817b151e060c0c58a9282fb05f47ab818f032e2aca0beca8b15120674546417b82f606040be43ed889637b204ec46b096a0b8c28085030242027409743838706295c1008a528707081c0fd8a5e867f0eb420983290ce9004619f87010e1a004439f83c50e76035c005801b01da0c3c52183cd1a990dae2a280d714950d9e59f8a4916690cfe00883d10e7d00461b58383067e00447c0433f82720cfc2bc8be50e9900461c181390e6e005c008809f0e1a04d41fe82e306ce1d321c1c33f07da1c0439983831b561ca21c1c73707da1ccc1c1833f0e1a1b6c344866f086e15e421644378e6e0fb439983830e1a1b6c344866f07fa0d9c216c4370e990fb638083ed0859161606b869c885b16146d3869c87db1c041e3873b1b4e1cec5a7868d17d20cfc2a2874b0a961c7c16687011e1e1ca429f83ed17de0b7c00b801108590fb616f801700220fb4216c09f026d0dae19f8737085a0dac2c287310e021cdc19f836b0e6a0b0438b8c930d1a2fa43448bc50a8a1d2c3868c0b19fe0f043948c950e6236cc3a64735867e0b0438b8c930d1a1a1c67283c70e7631cc386471787fa1c322c2c3c70e750dae39987310e1a1c041c1824505821cd41a7836a885b1cdc19f87311ee21d343868bf50d1219bc21682a90e520f5439984378e6e005c008809f01363df46a9442d8e6e0cfc3988f710e9a1c345fa868d0d0e160c21b843b002e10b400885850b2239cc39483cb07aa1ccc23b847d0e8a1c5c64a823b0ada071c04f8a01158a07fc56e45858e6e0cfc3988f710e9a1c345fa868d0d0e16142c7857b0e520f2c39d8545192a1d2a2c2c53f0b0a3e0c38f8ba307961cea7c1cbf50d1a1a1c21d83cb0e7635243a582d11f061c5c0ad8c951b993e0e23e8f8187aa1cca7b8c70d0af22fd43448bc51b6713a416d85d494930ec4524436b8d2a193c344866f1d920bdc105820906d5353639983150e690cfe19f873f079e1d1a505cd4d0c911b867b88bc91b651836370866f0c1902de34a8603016d0cfe3a3833f0e96282c1e4873b0e6a0fe439b838707ae1c0420d868b0c2a387c38f80d9189e1c32505ca0b07a61cca19fc73707f61cd47c1868b0c2a19945dd870d011e0cfc63b812307ca16c41d88f80977312545dc4da781ae1c32505c4170e6e0e1c19683a90e8a1cdc00b8011013e369c5054f83870e34b47c0c3c90e753dfe15386b49e830a9c7a04f7d89ba376261fc3fd187d3dee04481249e0f0b8c0984ee989ba3ac274dc2a905e9394e1608bdc86d30df41a7832906d1)))) (q (q (ReplayFast.packedGroup 6 0x138454289a51512054c1e28423079e29fc20683cd170615b41cd8e8d1115054e0a98868813b08f411c809d113a21bc44c839d14fe067653a825905960c1411e823902a62a140ce8a591c0a19444fb821914c10676542821f042627dc53081cf1dc60674214842f068e127a0a9ca891c0e117c52c89f7050e08445378a611a9e004c280409d84b20b2c1828253047a08e453d88e110d613844fb8a850132381c52c821114c207240e6809d14a2275454080250bd6054a53dc239047a29ec270887894f709641658305047208f453a8a851512381c52c828714de353c08f812f08be29fc53d888f112529ee11c839d10ed29de1ce8d31169129b61ce8eef1691295e14d8f47154e04d2527c4dd1e8d28462718eda85f32b0459b42718026373a12cca5705f208e4431825904e22fc41398a7a84e309c412cca7114da095412c825714ee293c13c8a10951310c45c24a7b94e2293c1308a10911f0e741c9888e84e329ec6cf869b000e09c253dc03b1cc610ac0b24a57847229ec51d8a3d14a7363c09a829b049e2e02524c01b1cb521ae470886b10de0e742708f6714fd28f643482dd10fd28ee00d85da888f111c5bd46af8d5e132236fc2a30dbd281616e8cc686c30e54261836084672fd434786bd057e08cc74e8d03188927c654c8116816f02dc696499d872634b406e868b0c2a313a4c9cf31169525e674282f28e2f2fa438b80cf1e1d195611582db184232da265c4490bae1954265492f927a2d3c49a48cd84aa0964555486581de219413e48b18916164a3dbc40919651c861538d6517d23daa35fcb631abd19ae0238371013d09c613884688cb3141c70145d78892009c18c45b58a0e336a04fc083013d16ce2d989c313e6029c53345b38b6602ac05989928b67267405489f08aeb11140cc8b4286c30f8c1f2866b06c1153e6f089ba895f0e5c7658b7e88bb169c5e785dc885b2bb4504820515790efe0018cea876f2a8c12b8a9a87533c241008a8486db05bc14d436b81ba03543db4107800a334200dc107003616541b588ab06da242c61a890707a20dac00d859511560db44858107186a241c1e688ff0f3a0aec02b8f01078a24121b6c01b06d61cc42d3872d075224245d485d71156168416983d307ae164c47f879d07920f3c29f857501aa2414077890708ba28f451d83311d850dae1d485d7020e0fcc1b5836d1c4224ec78387a901aa39544a183d307922454499854f073232a21b6ce2106da0edc1b5810707ae1e9c1df88df1a7e0f24498436d876e175c1b582e306da13d42ee436d885a03544978e2106da237c78786090c2a048c047891e885b23344bc43b7820e0dac1db85b3095e10b22d9c36b020e175c72a83b70b660efc47145b386d619642eb43b787920eda216c3f31e0e1eaa1dbc5d706d6041c1db842d06d6041c2eb840905c60efc2ee88dd09ea34e44948be9070e1afa216c0d5081216542a78cf51a7e3b0c33f86790c3a1b8c09185b506b60efc46c43b78b2a30d4204842d0a9e03741db8ca90cfe19e430e86e3024616d41ad8eeb0f4110b649a83d70f490dae1f9836b1e0e1e221b5c3a9116e175c1f9836b1166388445a8bf50d1219bc17183c70bba04dc45684dd09ea02546ec88b086d703fc21685d7020e16841d7836a885b388445a83a9116e0f5c3c485d7079222cc06b82e30bba137427a88b107b20e1c4318bb919510ea639083c90752006c4558e21116a175c3908eeb0f122fd434786bd05c6177426e88b30b0a14fc1ce822f1942145a1d4c42d075216cc3908eeb0f4e041c2ca83c91cea24c22d9ce21085b0ea4390801b079e241a1d4c1070bae102400d859507520e7420d868b177616cc26189008753041c2ca85d70e423bac216854f05c6177420b850507e60f2407787a501aa0e741d48a4506e204da216c4090b6210b43734721820e175c204801b0b2a1c8448588ab0a8e16c4373867d18b224141e28c35120d1c861f98f070e4222e40838e21116a175c1f5878917ea1a2c3468b650d0e19745f48c2311660f1c456839717f10dae3c488b901de15c41b588b28e43041c2eb83f31e0e1c842048595125e151c2d886e70dc6183c343897901aa339a4bcce210f4d24be710893c8e4310242ca84af17ea1a2c5dd85b30986248a2ebc7210bae1d9c466c3f31e0d1e1e2a38e971a21175e39087870bae1fb408383d307922034409854f07323b0a1d4c3a91489175e2eb87210f0f388440a47218036202a2f4c0d91049175e3f68107103212be2a3859517590efe75884f506db0b841f98297026e3be45ac41078b42206c1f981071e0e0db2083c01b0b4224341df8e21003612bc0838a890b4224345fa868d17d234e475888e4877f16843d641078b42041c3d685d706da0fcc098436d8036168448641078b42041c49f801b1c422432083c4af020e175c7824107812a168408384f506da1b6c34a89450c0608bc54680ba86db0e744a2410789ba16840838387072625e2083c0d50b421b6c344868d125e19bc5f48dd906da24641df83d3020e0aec4a444af8b4222ea126cf7907fa1a4a00dc5a10036093445d43a987a60ea221bc3fd086e2f5a126c787151e006c2d082e905a62a4c54e84091566295c2d3824d0b520fcc2ca88cd16062c6c5028137028e294c5708ee3157629245648b891c0a191c2578b1902f2) (ReplayFast.packedGroup 6 0x35c757867f16ca17c43458d651d06237a00cc3af0b2633dc00c848d1a5603b616a80ed179a0a043c982bd10d10a0615382a50efd03b646f87a701ae1ad443b4019829e002400c814901da0a0235acd6518b63142325c28714c504ce1eb81328c0303746c64133879e04ca2ffc2a71aca2fa43248c0c826704cc174813f157e17fc3d3413385d204fc55f8132886f0a9c53a413381ae192c3008bf50d161a3434a861517d2180c61f8d65023208b421b82d50266025475983d311ad192e47080f9054e1ad449d45ff8f52100c64986950c9e17fc3c9460191be035c39045ff845a0b5c17945538efe11ec3cf453781f23dfa1c8c3910a29109616d85971e19105649a87a5018228ac20a82c104560bdc3268bdb17ea24c220ac4150bda0b04115892905ee026c32585ff18ae247205ec057070a02f220ac7a505822b2420a8ec91261105656482c1079a08ac4888057123a0e3c300428f97ea1a345f486870d122f1431c857905ba03e41578d951a7231fc7878ccb051e105429b844301a2167c212450389d20e047158cd8818324cc49a80c107a228ac281893117ea1a543278f1511b9140e51580c11262247411b8bf5011e140c04a868f0d7a1a245e28f1b1272354c26e83d514722442060c9330f4a24d454e8a2b119a16ac2bd82a701f23b4c11682d70c8a192437985ef0c721a1c5f4828f12b232c4060853708ea154a54ec7a5126a28ac46688dd192a3c4c49c4a39845a39aa508c22f142128ae0988904919b247449984f9126d04c609888128ea312540ad8e588833056c50f8dad03e104c620c813102721dec3a848b38dea2f6c5a34751926e10641e889310ea223747758c8712711d4620c83d10ea224c23bdc2cf1cbd1d4648e841905be04e409a8095080e0c1c112808f07263cd239dc8cd122104c649984190e760f446a0813107ae24d2098c93112722c5c34586150d122f1448e808f080e04c4094473b923a10641e8893712620e4439d893909c20f5c3a889348e7724c41c88139080e0b8c09a8095011e08bc79a44198832204a39cc0031ced106620c813d079a1e94488891d011e015c4ea8f3b133d1b260478502874f0de41d344f989860e5427c45ad998e082c66c45578112287a20cc8130f4a24c420c891d0aae16b40778ab3116516b66a0893917ea1a2c3328689178a38945ac84bb11ba023c1c985811a1e334a2abc9310832247449b8557127216b44598a2b16bd16b648e8597153a1e945fa868b17760b2c34a8603080e0b7c55d89330ef60e4c35484c3019e16b429f828302b62cfc43a45578f4a1cec39c891d080e2a941718d7b147217741f985a90b4e0f4c499855712220e446e188dd0d9221d25acc2df0ac52d0e1f483ef0b8928e61718c9e8c0f22943038ebc945b024c001802d1a8d106640987a5126a106407788b314560aec51c44199262204c3d28419126e350449c8bf5126a28b446e8d950a7e398470a8932945b106449b82cd102624c43d28bf50d2a180c48e8a2d16360e4c112823f1b7e015443a4a2d883224dc49a893110261e946a089390af22fd434786bd0d2a180c48e83f912660e44516887517e608bc2388eb71b7d2cfe11a80551b7d2a7664388dc8833204c49885ab153a106459a87a5126a23745fa868d0d0e2fa463f8cc908e2013c11e82cb1a7a21d40cf8aec966b08f454dc2cb1635106648e840515362cd446e87a5126a24cc07c82af0af60e446de84191a1221d402784711a791dee1f289330722130c3bd4b35926a24cc5fa839109861a3c35e82cb1636089411c8ef30a31155e14d8557026d2c6e16f830288bb11742ed4b1995da0bf458e46b987361ae255fcabf19f92c5e1fe8d50960f12f43194b038af228b2464c2c31615123e24788c9179e177a580c06303712bce15a82f686df0ef4104836e95bb2e847394adb873a1aaa569c37900212b3611582f695930b6c49c4ac598ce0f045164abf87e631e255dc2cb1c912ade15b8c88956703541678a408ac70b342b14aaf8af60abc71e43db85b20bc41ed8bbe955b39845a44aab873a3b32552c2e314752a7649b8a9b90261e9449a8e551165158e69d85611c4a164c181829b07a6158c5ff43db87b6344a458cb4917922f422abc46f154e155c4584a99993e28ea30dc4e90c3517a61658d8484bf2bcc12f436b86d617a43b449af93762aa40cc8b28918f2e9c2e147838f061e42433cac70422280a3c1c67505660ac43c147918cea1e4443388c68407080c5808a9b04c62c1a4d0c295076d25be2158e3e919b1834494425d92de2c12101c8cd1546097458b419b83362afc0fe8aac833707ec1018acc831f063c5518a95033626820c7ca991366063c4d74a99832a3482549c7a10f4a30643cf4a8f9cd21e7a546c52f08d614ca512cab903f62b1a12bcad7144a095c5694a7b87de37746464a2f801e000c0784a2b81ba03543d24a21810a04ba098c11907ca3c7409849a581de35e2448c1390ecd222e13289e490d712c428d8b928bd70b7445143b7945e0edc510456d800a28aa24fc10f005e03aa243c487174d099e76b825984b2098c1328a2084b328e41338aa2833b089405980a71399054e35e86aa813b0964165830505c60964165830505be08f411c809d113a21bc0ce8a7f072a224204ec23d047221e453a809d04b20b2c182823d0472)) (q (ReplayFast.packedGroup 6 0x265a37ec2c11ec111366358f44803311340a480190dfa1c061e884148dfb0f14226c149003224d41e5844c8d6b0d3c35a46fb83fe2b2a247c2e5053a123a27ec31115a5113627e86fb17ea1a543278149089a252a27ec1490f561bec1748149027e08ac5fa86950c9e13f455f86fc89fb0a1415384fd05e91bfe16884d118611bf60a488e28df7052449e46f99166388a35ac37d1989150e30c892682930f3c0a444379df22d520a4c14900320f24498891d09ca2d1a1f1c2db0a85052600c8149079224e41eb8c1105ca237421b891d0d6a0f8a21bc2e9027e10dc3e541498792052229bc4f50bb1052600c8939003205241b08537119a237229bc3d70a6d19c65e58b4686c3247404783fd168e1a2c30a8129126e0d84499437f86fe19c46c446bf84561b2230cc08f06c21862338c67108351ad65b48b6109ba0f4c39d45379e821e921f1c7a50dc224ca1c8c21115950bce1088abc82ef0dd40084149803224c206ec4c30721006629b83d101ba006416d814907c61eaa0a4c0dd117205241e88536829303743d58149003214dc06e80d705a20bcc43d815b0d5a05dc4a146ad89ae19a411d8d8282ef05dc00c42f3857a015479e8c4a829303743d586ad00320b6c11582f30292191a356c0dd12911a4e1c78e7c82930374201861516ca2eec0a48f3f1d820d7449146018c0209f229bc0190a6e037449e4019803203744a54223811e088a06ec3d701b918de72381f28aef08ec3a8432b91ee05a444c40dd879e0372134c6e70cfa2a4a111c6bf024503761118019065609a42bb8b4f0d162d941e98403075e2a3c1da80dd1c3e1e222bbc7a704d3100c1d780d704d215dc5a7868b0c2a2d9479f84d71c3e03bc523812306ba0b6c1f188ae8c630af4625457784d2035c1e985768bc7016c0868be90d1a1a4a134c0d71282387c13483d319ee247c4898f2b10ed09a629f8eaf0cfe193c31b85f1116a0b6c1598269021a0bb46448151009e08944fe88768bc3035c520432b80320cac29b801906561e9c16d83d3122617843238bd68bc3035c5b28d5f123d0cae4a687af01ae2504741868b0d2a185432783d3187e048c48d81191e6608ac12640fd8bc2178c07e832b0785150e11589788617138457d4223879e0c2c00c8223128e14de5a784e58d2a193c226c2db17ad0f8e15980d71c120bc41e08a0a861724ec111c3d7044508de1f28c2e8447088c00c8403046e0c2c1f187a6861700641118177046f1ebc4a08b4f0d2a08b432782f7056622f2111c253046e16ac00c840309ca14dc06b8543169e1a24345868d0c622f1430a8b6517d23cfc18582db045a138476a85d3078215fc2be83e50b3e041422681250286028411145438a6e08ac1e98913073639f448f45378f4e2d3c34a864f05b62ef2272c2e9027e1ebc06b84031282354434a860309ca0464354892689cb04bc04a8cbf07a6246a223c0dd01ae1e3a1edc2a707b508de11b8945046e00641eb8e57128e1d043a187a90456035c2ff82db1eca0bcc2a184e709ca191c30a8bbb02461ccc0478446846f08dc1eb80190f5a25340bbc0d702ed08de29b801907ae08dc3d783d312360e6c73e89268c03319413d45ff88061ab46578eae8aef246c65c892682ef08b416d81771d3e0bca29bc4e105b6165c7b743e3845a0b6c78c417789c20b6c7b740bd96be248a00cc0bd07a2006464a81768033006420183af127a24bc49189490aee1a2c5af808f07c60f943328bbb132505de05e8537003204ec1158a6b14f2248c0f18c088007135c168815b047635ac6b68d8500fe024c217800302ee2c022bbc393011e36e229bc01909fa0ebc11582f30c9a2f6c49744fd85ae238a175cb1d05d62c2a05ec0190f5614dc05e8275803631e205ec53709fa09d42f6801905ca31e434083f309ba0f3409b8095122e24b41158dd918d602f227ec53704ea0b9406b801909fa31e434083f3026e09dc39a83cd06e2250c48b839b148913f629b827505ca0ebc6e3827718f21a041f985a908de04dc27e83cd06e20a5c66a824704d63a6459389e90aab02bc4dd453780321eac00c88e301ae17fa13ac0190f560064174840301ae09d449e8c930d1618540938119027e33f213ac01904ea238a246c53f0b090d8e09f8abe854b0acc62a4281835e09de172829a84eb14dc49e41498246035c3d54133805a3c2c049401987ae0062076c5011b2e288205bc1f11c3207d200cc3cf02660064174813f157e0ba400d85d909ea0ebc077813f0c0215542c9848d0292092c08f8f5e805304fc53a401982660ba409f8abf0502141405b8701003200a407686fd054a1be2014c25314e209d413b8a4d141e08ac53281cb03c6079452e89d314e612b40478028816f04cc174813f157e1c841e98281080633dc24a853f14f209d411d80610ea2351c278804f0bb214c4296859507e60dec25d812f012a0d8c20d80b70d16023c5dd85770f8d0d8e3e183630f890a0609983d305d204fc39082810a7e33dc00c80710e32267a140c2810d6a0a9c4724601875e26922aac01b0bb213d40088a3b05aa180437f85548c030ba416986fb0f1a1e24300829f0f351e363c6829f0f2d1bee1d780ef146203745e6878c829313d40088be10292096c37d48cd85ca0a743408a9909ea0042390ce1f02651ad61408c7111c903b60768c9e8503) (q (ReplayFast.packedGroup 6 0x6f62048bb282df0a8c6714155827a29e2079c0ef01e5052628081f48053056c11d81bc80332cb45348a08800709a4174800301fe00641608028828f15ec154858e818b1a543278bd68007000c06284e517e903ee18a8b4a819b11942cf835e818b000c1948269028e03140a482db003203ec15f8253045621dc168815b019a07142d5850509ae08ec5778a911b0a112c2538154819b1cf439f80cd02de071649d86b90ced05be0ad82d109ae08ec0fc8d6b00fe05ba066c0e1048e03320b7c15b08060a540b68c2d04f5052600c82690caa24fa0a3c01904d22ebc07dc0190af209a416d82f11782191c1f2861502dd031600c82690292031413482db0b9a006417482e71c6e08ac56c823b12750316119825304d20b6c00c822b08b60314168887711be38dc49d84d705ea19243438c810c8a2f14665859d0b3e165479784dd0c7215e45cf84e70d3e05a407d8ce50516197c29f8443028e07142e4863507d218cc3ab8f4d0eb1031616d845b05ea19145e28ccb0b3a167c7978cb70c921a1c31c8579112e23d43ad875d0d3e05a427380c484670064134866d05b608ac17a86450c8e2f1430a8ccb07ca05be63b891e818b0314672865f0c6a110c31941498552237a001c14909e20ca40018c950456000c5fa868f0d7a1a2c5dd801907fa05bc1e5868106c2137463c859507aa39bc4a28c8f123105be331800304660b9414d816f18820a5c124829d02b608ec3408c7909ea0fcc371813684672fd43458bbb00320ff41e5865b10fa21d4737811b8b2a31e2001c66317ea1a54327801904561e5c33385a1000623841ce823310d2046c16a84f7019e236435f8cf10d51046e1fe8bf50d162d941688797079623740ad86010456311408d83d51d5a235c29f831d11b1046e1ce87970e4e1c8c1158bf50d1e1af43458b6500320ff40678dcb19520ed429a85490b0e236428c85170d7e12fc354831709be025c04c811b0bcd13de470839d0e4a1ca41ea8ead0b6215a42ad84f70bb9000e608800305aa310c43446678f2e2fd434a864f0d162eec00c83fd11ca2f5c16a83cb11ba39bc2ca85da8cc7006c63c8bf50d2a193c00c822b0f2e2bcc45144f189e20522201c15b080638c2278c4f1012a1afc49344f184560ff478c82d5026e04647ae89268293199c0a48c950cc505261948667029219e433184f1079603041ea8269003224fc489893b071a247a278c2e5052e092414e82770d0231e427884f509da0fcc0b181371b2e2a9c025823b0d411b8e6cb86a18022367431b46798cce09d433146678cc609a446f866706520064154857b04d208ac16b82f50c921a1c49d8c030cef0f54489467387960302333c0190ce60aa4333467384d2237a333c6670ce6385429f801905ae08ac3804673865209a400c8f170c921a1c2bd893f1a920f2c498466784d20064333866d856a0aa4453466784d2237c3338b0b05ae08ac336823b15bd19b67a78b0d14ea2b7c55c812d0396219a333c2e91e21198e134894088072c0454b435f840e1674350432980320ca42bc840306be2fd47b4868888070d7c3d48bf50d2a193c34586650d122f1400c83290af20b6c6638743199636cc62187ad0f120f842ca87a30efe0b4426b815b047630c46c28d6d0e6a02245478b4b0f410ca619487af04d2100a32dc2270f1d100e174836286bf09a43d3432984d200643d38bf50d2a193c78b879284d31c841e8801904d23c4c13483cd0f8d09a61948269079a2452194c3c50292105400c83290582035c13485790daa015c33b892086530cb413487c70f5109a6194835f04d20f140a4841508060f343cf435f879a1b8c456432986be09a41e28149082a0ca4201ce450ce50ca61e683c50292105420180190f4239a4047838f06420e843d18329069e196c5ad86630cce19b4337865d0cf2193c6628e791d110c86599832113d50d7e1e28149082a00643718749062a1e2406b82c106bd1d2637188ae8e431c841e887488ebf07947a4474984d2325400c874904560f140a4841504d21684206875f0a7e2f642e081e515bd1d7e00c86730f951d261548eb88e430f441e28149082a08ac49387af0d260f3448d4673880619cc00c47018af60aa42f7426987a209a41e28149082a08ac3a442698e4209a2230c39b08c109a6380826904560f443a4c7ad0e922092339c0d70582305a134c75f0e020f4413445b191ae236c23b867284d31e3400c854508060f144598c790b2a0f3413485b091671e3400c854504561f2e3c9857b05521f2a3afc3d10ebd1f2e629858a8ebf1c043e5875f0faa08ac412c0190582035c2018c5d05ee0f0407a80f70c8e192467c861516ca2fa4624854902460e2c086833500011f2e3c687ae8e030f140a487008dc7006415a83c502921b8c2bc8ce30e011b8e1e88019078a052420a840318b230a4770867f0cf20f9404785f10dc6249c71c89250f4234e464a88d886bf015c1c7835f02191f1e00c82db0d721e7a3e2c56b1c291f0e0bf8b908f070ba43c14659888219623d2c2e514ad1e5e7a180188f1f3cdc00c4575804215d22ebc35d0bad1e367b180188717100c79f402380460e2a3a8c445153d1d0e61580188e7704c44124735873e337a0a4c583029113b627884ed09ea004421e4733873630921bec37d1a3516d623285b48e43195400c47198146) (ReplayFast.packedGroup 6 0x2e5439e8b288047008c6f08a09005a19e4576402395da008c0e9803700722b2a0c8c4e7154e037e2048aec80730804049402393762cac5768aa903220fb431386430c4a195c0fe841703e201fc0498035007229045918023164e037c59682c51652143c77e89b1014e2af40298a08858b26b40538a0881bf26ec0c883ed0c4e190c31186410c0a112c103820d157a282406f8b291dfa1cf206fc19100422e241428b0b04c2040c16280df05d62e2c58247578e0228223aac1fb1579076e0ed8aec840301ec27341db882e076c5658201165a14746c584e68d232bb420b80a714121a44596820103b62b2a1cac75116520bce0cb8b0a82af0734565844b0ea22ca4179832d06862c8c1ca8157165a189c321873c85e700b40e68acb075608ec2f2806d1412012417947518a520d2c1d5474395da074c565874309cd00ae1ab802a8e930e4c4b6474395da074c56581fb157a014c20444eb955213ac4dd473d8a0e37ba392c5050a52148c5948b2d066a37ba358caa9137613ac22589bb07da189c3598393073a073403bc077099102461c980908aab028450440c39376030c55489bb065a07f420b8555164e0d0459489af0142282439b8b2d0a0e379a1aacacb06aa2824348840886ab08141008abd06aa2cb2342caed13d202c459345d7865a1b3422485d70cae02c418c80a30d622c9c03c8a090d0a2b2a03ac5d70cae1ac422481fd082e0c6432c8075165a1cdc50446bf88920c6403c86a783922b2a0c9c7510326189c32180a31be2282459686918a3a362a1cac7371bf20e5218cc02712ae0c62342c34b0cd62ca432c8b2c8ca71c944dd461383fa105c0508a090e6e073c53c8b2d159604b435f44eb832a2c2a0bfcaa913760d7401589af02fe2af40508b95141113164f48aed03fa105c058847f87562c9a1f3caed03fa105c1d28f750062011c6d481b500d90d560d48df6865f11ac0da8690823b27a4061c0ad15d901de2568aca803f14144dd81fd082e02bc59385290a462cb400f83650749007e2548b2908ca11044dd81fd130e262400f8b2316f22aa44d783ed1bd6131c6f3861f0c4a189c1fc83551b460cbc34286430d121a3427584810af2165c1e183e7018601dc08e401f89521194220801f06ba0cd476787550ca6195c30986850d621a9c27584c5090611fc2bc83fb034215046ae418983122c2a394c079039e2b2a393c41707561c960578b268e470834596472186b60d645958d1d164514962928b288e03086459646ef88122b2a373c12d04162c72371c21715951b361ad835d164e0d0c59146bf842e2c7235cc76100ae1f72354c24105fa3c9404e46a19646008c593469f959606c40d681f7157a378432ac21114110e561798a0886e30dc45b741fd872a205434f8aed14f204f432a812d163a198c32f86811b2e07f456546558d3e2bb453c813b14121a8405380a30ca91a8634f8aed0746146628c8b268d3f29e409d813d0d3e04b458e86630cbe17b434085230a420f345938b291dbe26ec19b8833070220c234fca79027628241e6823b00e226ec04d80a1015227a459381df074214a44d787e08cfb1dac02c87608cf3024c03f86fa8cef04b453c466d943a329a1cac3951029199e405881d05b21fea1cac395102d197e32f880a872b0e5453c46639016108616d881c872b203c1ca8421164d197e16b87fa8cb71034726465593763cec4f444b7896e3b8a31ac201159518ce3d880590f01146605880ab01661462304ce950ee9179e0968a088bc3086450445cd862a20322d8c85b09c621222c7cdf9157900660fd81ff040200622b4c82b0a8a1cea2adc2af1615153e2a288128a93101476045199412153c4f444f796162aa479281951bf226ea204c2011659101e00184070812255226fc9051216151448643f3805a3402173cb1914f1071606483dc837b000c481415582aa06f417383f3116a05540de82e707e603fc16781c509be0f2416f82cf16160c0c15b82bb0472225226fc2cf01fe137c278c3c90389137e26f84e489cf07fc50444e5859e2c2a26fc2bb11e50fce16783c501fe0fca173c31702aa0b9c14a44a780ae015444042e7894e0f3c173430b845e0c2a173c2bb05cd129e06a80ff078a3d4a201c08f12010d861e48904837b05540de8361116a05540de8361127e100c0aa81bd06c2129a25fcd971659129e4a085971cea116e1e48130880705540de8361127e250466e893c87e704c407785e08447035c11143b589c213a446740f381e604c21b0c13d01fe0f144d28130837b06f41e7829486bf000c482432997d234e20dec155062e0b9c0de8cdd051506f600188cb12ce25942a380d50f6e1b343048ce682ab06f40aa832907ae1e9a194c1bd02aa0ca41af813906c20b7c16783010472294a1b0c3cb127a356409888b502de237a1afc1bd02aa0a52194c1bd0f4e05561e88233059e0552145c003121906f60de828b0f4e0a5409c82df14a608e4183428b87a20a2a18bc00311550b9e001890a857f000c487428b8f1208cc3d787ad079e1eac2048547173a1b9c33e8c59051506f60de87a711be250449f88b508120b7466086ef17762e742a383d712790a560018906837b0f440de428b878a04c20dec7af037a09a61e787aa837b1e4c3c485831b6e1eb416e81bc848f000c484423380061e720e2ca430261))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec0fb80a1141202bc5938043165a087433b8b1c8123064c55e405d87ea0214280404388d60dc2019c13f01fe017419683aa8057010c5958abd15da00ac5948187006601dc018809113d207d43428205141219ac0a28b2d065a1b342da409195da05fc03bcaed03e201d61028207097e2822019caed030e119c0198207165a05fc048403396562bb428782888057010c55e807515da2cac00f800300ee00cc4dd802b013e221c7bb8156813f14442848b27023a2cb2015c03313762cac5768077155207e40158b27069604ca015c141065a0d140158b22806701d4576809f02fe00ca04fcaed03e2081c0538b2d016628242358371164d01d65768b2b0a0a027c2c18183165214cc29684670882061c102848114121a8c314821b0cd601d210dcaed030e119c4dd82891be60a1400c8acb03a7074c019418395da124c0c189bb04360d0c048c09103e90d0e57681418bca055a04fcaed028214cc296834306921d0c04f81f486932bb404f81f0868714140a08b2908ce2bb40c38289137600cc164c17f15d90a264dd8b2b08822bb455485750c4e07e405386431412120c6d88efc82832bb40a081831376086c1028a09003e3ddc28f8b27165611ac4fa8b2306ae000c441421b95da14bc1a58205141205142f2803103f1060e1038b2d0a3e020a0bfc1d300e90506576807783062c2a021c07702822af410d80770086160c0a0801f000605fc4f48abd16562aa479186230c8209043548b1d16160a2416482c701fe094c27840778a0a010c2c1814102fe27a455e8b2b06922aa41a18b2908ce110424086a50d2e110400f808f039201da1a4c5050b06007c0018319165208f42948493110a2c9c1cc8880808705041aa8043157a086e11281c9159609041a4809c80872af40a0817f13d22cac55481f71e46187c31486250cae0d5402189bb0d522c7410e8b2d043628243358b2706b6223c44640439552112c55e80430d522c74585821d05122cb43e18ca50436118c5948a09093a0dc422a86a086ab05fc4f48141003e000c11e808f1105050655e81411e4a08940e48acb14f209041a4c20f163105067928abd0686050459443438a420724796434187920f4c5bb41fd86d61e2a0bfc1cd02fd06064ae8003109d05fe0c08abd1596077c354817e830307340ef8f2d0a42148c5958abd15962aa45948b27030207f41088b231b62282219bc3d300e10cce1cd896a86630cc4590833713690cc6198833313710cbe33a8783056e1eea18cc467088a12046cc8de48017002c18c43238ef2015c41d4319802e024a0f3c22f03cd0bce11582290fb50bae235845709410b161f981c2840300c470841fd866200aa0f3c22b1051062610881891411076e26485f9171d075656582151639064e0e68acb0caa0734565818994f204b40bfc20f163900960128d711bc900960128b8e82b32e542f04145808e01b208ec34b0239027e3358156812308146cb8a08810702cc593407583f62b2a011c7551595007e00f807503c2020c593809f065a2aa400f802300ea079c4f480250e5207f404885f702b205145918323165211141798de4828b113c1ac8318813f007c011807503ce27a40fe8d1d0e422c8c4188397066214944204083804607f420b8075003e149c1a483aa80eb2bb428c802300ea007c57681fd082e07541aa407595da14645548aed0046007c0fe841703b627a403a832d06962ca4222819280eb07f400f81db13d22bb4262851d165a028c50486e714f1008e4dd8075164e008c05789e88047008c0f3801e80eb26ec011801f03ce184c4f4402393762bb40118033815a27a2011caed003e07f428c86911375007e595802313d2007c593835b013e00cc03a81b1006207f41cc80a50d7e28245918e5d079600fa03ac023165627a400f8b2706b607dc0fe8399014a0e741c388311412210441e80830e6a071a019c02313d2194c00fc09f004627a459581fd082e007c3a88b2900662aa40d880311bc62c8c1ae87df028a0cb403a414580da012455e814183162c2a019c1fd082e027c00f87511652008c4f48b2b00660cb4366834300ea2c8a019c4170ea22ca41bd83ab0a0a148c59682f308ca12a40a08441009e3c8c6f38deb1dea187c3138b230d66190c6da8033195a107c240868d165e19742a0833b061a1a0a00fc02313d226ec2aa89bb02fe2ca400f80c383422c2a00fc01f02fe027c0fe84170e6e2cb40618b2916561104196873d0d4618bc04f802313d22cac0e481451595007e04f802313d22cac0fe8417003e0eaa0bfc0c31376027c01189e9165607f40d98529172a1c9c55e834116460d740c487de8187008c4f489bb013e2cac0fe80c3003e1c9a061c09f004627a4595832d018605fc5914157840a282208ec51f065d027e5768519013e26ec576802313d22cac0fe841703f2378c59185d707ce0eaa04fc02302390206025809e8047008c59581fd082e07340ef8acb155200e46f0802d0d3e024c0408041164e055c1008b290302163c3ab4201964e07f41918b2306ea0d5c1c3883c82af0e4c3ef4041872a055a01cc1df155207345658225082e26ec3588021164e13ac1f686250be600e45048041042a0864596852307560cb402e80ff14f22c6409f403983be2aa41f686270c86112c0e68acb1b621cdc5918b2d0e4a084c1d58abd065a) (ReplayFast.packedGroup 6 0x64e50b8f4b150d028e40c83d101460b3c0c981a78146105c16581548327028c0988193034e15c4430854501de1de44268a4a834f0b2c0514193814604c40c9857901460b2c0d38545027a35d20d3c7f71ac21dda0c9c0a3082e203c0d3880f123a249400f87a081470f44051890b01461e740c980a3082e0b440aa880a8327028c48683c50325028e0bf80030ece028c168811d078a04cc00183cd032e1b0c40940a3832a000c051881c8363000c75341ad882a212a0c9c033003e064a0d5c85d0006258a046c8e9117e253c07c82a10119069e1668154833f11c42954197800620320c9c19310550656001881a813f100404f4193905e165c39d80210dba2f143318cb68323000c40841898f2a22a20c3c8c30ae203bc51b4109873611dc02b81091805060e2bd8c988303000c751417f800620620bbc0030ece000c0bb8e53103105de00186490d0e20643fd82c10af635241e2881282d7000c3238bbb1032203c71983c50a9d0566135829682af000c40e4145855231a20a1c4c30a91050600184208267000c3f6411d8006203a06fc003102d030e1ff8f548163165c2bc8d55180d028e2128076813f101448e408380061fea03bc0030ecd01b605580b11315010e05789c88067105439d4021880239ba00fc5450bfd006600c823d003208940218021003e073c5658033154e2e540f08b2d135e01da019c0210032073c5658a090e02007c0218021096228fc03681d4803f08e400cc019165a028c00f401980322bb44dd80210a3a020a00fc9bb1412029c576401995da010c4dd801f00420064594819f013e00cc5538b2d0a16224c1fe80ad016627a4593841b03da0eac6d8868b1df62aa41968b2316ca226c6cd8c590635027e0198aed1376006405689e900f6024c01b81c280672bb4504872315da28240218021096211bc10481ff09f6027c58e401980860064596803301472bb40108b710c6900ce5968033141100665768021060621ac170866d00322b2a04fcacb05c219b2021c09f0042073c0218aca813f027c55e8aed004207ec5b88aca813f2af42168a090042073c1c840458662011204cc3d7066d01d61eb83d3058901b62378b871c0d014e4b0800310ad011659289b7066a2c7a01cc0450072014a035c31102ed011602289ca80a727ec0528ae4808b277405589e6808300346a240398162028c503402b87ae0f4c035402388b23c0a010c023004200ac0e48aed007206a40e989ba8073008c0108a3f004600ac0108b2d007228245c0842f1dc500e60e48033841a2bb2015c021005636040158aed165a082c1068b1d0cee2822015caa90056008401981cd13d2008c0d689bb1b2e1552019c239004606bc5948b2b165a141c0d689bb02f2008400f8003047625740e689e91bce0cb4393402b8046008451f802115522cac00f8b2d095201040198b290a0e00aa019c02300422e544d38a091376073404f402b839a27a40478dea80432cac011802b0a0a00840198aed0a1e2ca40d5806c80670084015850515962cac0118225034e00cc5968df9154e26ec0368a09165200e4061809d042a2c6201cc1a7048100ce0d385050a0e01b4594402183e200e411c8aa9004600e40d689bb165606bc59485750c4a17cc0158507165a1434593802102f214140fb8053141202640198a78807308940118045007202740fb8b190dc601d45964041955201040114045940200aa01cc03909ee2cb201ccacb165600ac011850702b22ca2015cacb005600e411c8aed06120c0c09684e6807300e4565802303222bb201cc039004601146fc8aa7137628240ef809f814227a2022c023159600ac01c823d165a027c585806d1652068402289ba80db115c036403983e22b2c554802b01be2cb427b802b15962cac55480df165a008c6fc823d112600e40fb40df8046010404fc22500ef027410b8b1880832c2c0ca8197008100ae56580230056027c0d381a915da26ec03b81f51412037c0298082813f00ac595801f0006008c0fb81f1035a08ec01c895c80572b2c011802b15da027c55384e6813f00ac3778aec80832ca46fe89ba80570104011809f08de37e45538a09161626ec00f80030266221c015811c826726ec29180a9164d027e04f8aca823b0684594409f965a29e410b82190bce2c72020c02303ee010403ac46f0e7205d2020caa903e207dc5858241003e000c59580230e7237ec594852b032e010401c888480db11b479340458062012410083d500d900ae22b8f2680472af40158aed00ea00ac0118aec80872af4112820f05cd00ae02182390055010e55e804515da010c03a81f48087011455e82c9008601140dd802a808b2cac0218b2908822af42338143003e000c0158179013e27a408e81b115522c2c791861f0c46189c11d81f70c521b1409985070a1a2cb4593866b141201140b58285050e2c1428080130496094412985350a722cbc2c98b090ea62c1c2a841339e46189c3598441063206042c3808f1bd613342558bac823b2af44dd811d03121a9a08ec09f13d2010c594801f165600ac0bc8aa91e46189c0fb86b3014228246cb8b2d011e196204fc0430056027c0e6869e813f077c0df40778df62bb2021c02b00862bb403b89e903f206d405689ba812304fc53c407780862af416480771579010e55e802b036606dc4dd809113d2)) (q (ReplayFast.packedGroup 6 0x4c207bc3c7026103d61fe8aab0f310376117818c817f13841fe839d162e3b34347879902a61df2000c0bf128a02fc0008225153623846438946817f08bc000c0bf0002251205ac01f019e035c05a8282800302fc00040b58aca04c2000c7a9128e000406e801f05be370c4a188c910f1000606e8bf50d1a2fa432e8181003e0b7c14d800107a608e40ad816d122a0a0c66a80570732033c0e1810508e20cf2000c7410b2e2fd434a86030d1a2fa43458b650d122f1443c83c900aa04c41c580d70b0a153408283c101ee03d460285cf0442093400080b481bb321c47040bf81ba1eb400f8bf50d1a1a5434786030d7a02fc1ce81591b8608e40ad82d5031a06940e989ff11fa087c10c8717156a2b0c4c28b8b030209f20acc15910da06c447e40bf97ea1a3c35e868d17d20ff416f80bf1b8607544c28ac5114107564a4887d073a11e45f941d3873a2fd434786bd0d2a180c3448bc5003e138436881b110da073611c815b031906c65fa839d0d122f1436886950c0601546df88f0817f007c16f87ad17ea060434a868f0c061af405f839d03620f4c11c815b188225d4141818d19aa093402b8221135506c61ce8bf50d2a180c45080551b7e25fa05fc4e1073a2fcc28a84bb07a6246402b847b017e155c43e40dd83622fd434786bd0d122f1406e83fd0a8503762708cd901ba248a0d8c01f07a60e7423f41a5812a2e94219418d8a2e145423884bb0386384c0fc41818a7e15940bbc585026105661fe815917ea1a245e286d11d7622820accaab0fa9048e00f8edc8117000c409401f85a2022c001801f1035037e1558ab88117007c165890c803f007c165808a803f007c0ac83e30302165c165812303020b2c485857902ee165c60282d51d062eb4346865d17d21e74008813f183e0f1c06f88fe8313321c47141878f5628143c94181879205de0c085970596048c0bb418187ae0b2c0bbc79d120a202c06b8b5f1201022e0088295011505be123881682d7138466b415982ae007c165890e82532d3c0984123975a0f2c26f411b879604c2081c2c31899007e08d80030116007c1eb801f0236000c1748011027e1c2440d870d0ece0fec64986950c06048c1728a99026a0f4c04a81e70205048e64986950c9e000c174865f17aa1fea00fc11b0006007c40c411b8596046c1eb812882370b2c08d8123002204fc3d2413b85562bfa091c2cb024604a409d8ccd04da164a09dc12305ca33341408159053a09b41248c790b5204a467b83c909160c3c3a7874b031904a600f890a82470b2c08dc011120e0b2c405801f0596242c3ce88d517ea03e43468be90792241406b83d317f623fa045c0111029007e0458011003e000c40a40fd855a320423e80590da618b40d2408b8596007c0088906803f022c00f819481b70aa45e6408b8596243400fce830d2a193c00f80031e2e022c3458bbb0ff60f2c409811b0041022e74186950c9e007c001876705822b3200fc2cb10160b2c045801f0246235200fc2cb01161e7400f890517ea1a345f48d7701a70f1c47f408b8b060b2c04588d50796137c08d8bac81170b2c2bd8e830d1a1a1c3458bbb0c2a1cac39783fb0822160c1e584df120a2eb434e85af0b120eb41f285990b36036c0698441025231dc1ea808b11fe03f475a86ae824700441b141039d66203206fc05707320402051c4af02062ff4776408d8af605ba008c0a31c420f3c1e883c502460044051801b18f2000c0c4808d081a014c06080ef036e05ac1e68b53146a04ec0c0817701bd060647088e908ee23ba09dc00302761e2a0bbc0030a9631c43ce416b8006062446087b312a623ac2a58c7081bf000c3dd822312a1023602980110006101c06f828b0c322422029c0a31c420f440b580df0022028c02983cf011a0f140d6416b8022000c2c1814b0b06037c0088053014602361d780ef036e006c0018c790312061c20683cd09ae170429f8d1714660c5404687b080a7014c091c3cf07a20044001812302970f1401941238022000c3ce82d1075e004400184df024504ee001822311fd037e0d38010810313747ac401180220f3c40c40118022014e71080a28023202c00882d307a206c40518c950b06014c20681e70cbe0bb404083cd16a6205c58984770c121bcc3ff408180220b4c1e881b101463254029865f03ce0bb43248687081a006c3f5876316a21d7c56f4053901e0f342f6880b192a06044088c950cbe07341a7822b01360bbc3378cc51019004616883cf0276037c1e2880f01463884008882b105a1cec414838d079a207a008c0a3157e206c008805307a21dd2029c81b07a20202008c0a31c4203fc008817700a504ee06f80a31c422afc1e685ed078a203c1e8813b105620b43b487fd0e7615a4411881f01f215ec19f413b8ece028c55f83cd0bda0f140ca880f010220144258847094a20da06fc2d1079e037c0518e211015037e40d813b1032020603b80118582020406f83c5002102060b58bdc80230b0440783cd00221fec2bd88130b9a104a008c0a30bda004413b8c790d0228640a5846f009602045c085a71b3a056c11d8636837f06fc33e41239d5e19fc30e80d70006100c09141cf9a2e1b3c2c941cd871e0e0441941c98e3226420dfc0ff00aa1ae2051c3cf014506de1d7800301ae07f20d3c0031201028e1e281a70145) (q (ReplayFast.packedGroup 6 0x184098899d0f41049e27984ef118d04665fa868d0652235200cc0d507fa000c00c8cf707a621c447f82b70bc50066001853f0abe0062048c001062d01fe0938c5f023232742e9404b97ea1a245e2804b11450186000878880971b4445e402b800621c200cc5851209000600f841701220004025823f003e056c00c8d6d1ad62a6c03f8a2c8033058c000804b047e00640158187030100ae0ad823f000b007c24a85771a7a0184217802b00ea00146ea4187849a25220b1cb35000103d612482968097000411e80f502c6350470f8e15153614fc2b581310f5e035c757804b0cfe17c467f8d4b10dd058e07a8001047a00640b1818715760b7c17188a111fa1c7c4bf418997d222920c3c7d50e061c14171845c82c7007c214816302c313546c240f581ea000470a8161000203d411e8a9b1b760b5470a8e1f0a7e1eac3bf87930d96324207ac019030e0b7c07a8180830f2aec000418180321eb20a8cb09161504a61718302820b08a456f40f591ca181c43e40c1968e3704082404b913e23ec38f897c8033000400f801900960b8c699404b81ea000400c823f17ea1a243468bc5009604a4060812504da239c66c85ad04421b2446c4129830233da092c189129503d6000801900961ebc3c9858105ba32d437a8bdb030e33dc2b281288097000400c823f15350066000801905c62aea00cc04b01ea2fd4344868d178a1a1c3158be9024a00640608189147a15e466c82c31a9601542c580cf0a7e08242d6821d02a2068a00cc001003e105c0c0859309260062092c87f114a239a060c0c111ce074c4a540c1998e0622025c0f517ea1a54301804b10fe08a402a8105124d012e07a800105be2fd43448bc50b2e030466c8ccb0b5a087400f8bad047a2b5c1438ab10b0e012c6fd8ae681832fd434a8603082e030443d822900aa248c082c3931b7d03d620b80c10f563a0c3448bc50f5e331c2d68cd904420a02060c01f01770f4c00c400180020b8c6e180c101762fd43468be901ea2384452887881831ea405dc22f00020b8c60880c1017608e4092801f02b62c5c34a86030d1e1af43d6839d034a0634082824d84da2392082c001162e1a345f4827b020904961718b170d1e1af434a860302b608e414140bb818209ec1ce800105c630441fe80f501761b6c3468be9024a229443e40bb81761e6a07ac27700010306117800105c609ec12680f504720e746d1868b0512056c34786bd0d2a180c3468be916ca007c0d2818d020a308c13680c1048236fc46c4241878e392a082c15b05c62d5412080cf09ba238c07c84e3020a2fec496804f122e0ddc1a38d3c8513056c1ce8da30d1e1af434a86030507007c117839d031a13742ef8d530b5202547718bed14d903d6126839d1b461a345f4827b0002007c1fe827701ea21ec2ad886884ef0b8c13b856f14310936000824d04720a0c117815b04720e746d1868f0d7a1a5430182e3003e06340d2828795c208844fd428382b60e746d1868f0d7a1a54301801f01ba08bc26e8d53012a0a0636487a0849b0e746d1868f0d7a09ec00083fd049a1dfc3d58ee90d5509ee1ce8001079204c4696868f0d7a007c1718303044a177426e8dc304f6145c1e9855284ff10f413ecbe30bbe12d425881f084f72fd434786bd05c6007c2ee8181060613742c983d3044a11c43a4851684db2fd42bd8d950a7e07b2135c0f9155d094629f80cf041100660388018849b1e4c3d58dbd0efd07b63468687055e31fc23881ec8003105c000424b82f20cba123c01f1b99090600f8e2883070abc0c1421f803e399210dc01f09a508560088668841b007c13f4209803e0a0a103c01f04f9081600f827a8403007c16941fd80222f620f6c01f1a45079e00f841883a7007c38b41cd803e1802029c0530d5906c61fc837e82ef026c28141618a7e15ac0bb412591f22b1443640f5914a2b1447140bf803e0584141803503dd02ee3e88dbd0f09000600080bf01ea2fd43468be9017623840d88125130636ac67f80f712e506c64708e250976251c5fa868b0cca1a245e2858105ba24842e8808f0726343a05dcb5905be370c05d889d13062fd43468be907fa10746a581b112e502ee14e853d17ea1a54301868b0c2a1a245e2801f128615e43a281d310f20db40ad823909a207342f481f1143e17442e784b9096a022410584e9044202ec495837b06e5074e5fa868d17d20ff420e8d4b122a06c606b80f6824b2fd43468581082203e43448bc505ba17441ef83c3061a1d04147894281eb1ea405fc001017e2fd4346868717d203d409281d317ea1a345f483fd05be370c562887e81eb03d40f6894a81eb2fd434786bd036213846418e2508e212ec1ce8512817f03d43d785830af2079c05f8dc305aa2fda0f3c4e105be2fd46e1868f0d7a2b6c3bf40f58002079c07a87d303db08bc6418e25073a2c5c23884bb0c2d03d61fe80f509c2320c712847109763a2c2898d0d0d81079e5ac87aa83a7239c71d8cff01ee246a06ec39d01b907362ca83e50dfe13440988f7b143d04965fa8689178a138466b859f0b2a0f941178bf50d1e1af43458b650c2a16ac00f8c8f073a369425d8c310262035c1c58125185e132a0d8cbf509c21a3c35e86950c06007c117839d0362073443d41b197ea0e7411786950c0601546df892282b3123409841539e72) (ReplayFast.packedGroup 6 0x1fb208cc22902322ad2091c2dd1281047e16e881c82372154429880301aa1dc208cc6511c0e38145618afb043227fa089c393073a2102070c85d07f603843ba410d8ef221242d883d88213138442740e5938e27041d8899a81c3201475d885681ab3af416e86f71981034e40388610c0e1dda060c5790181034644a80010fc9032e401884f172e1dc2060ce9719f5028e214842f04f902361cb847701462dfa03fc2351bb600ea000c00107aa00041e58023000623fc060890b07fa324c346865d0d162d944828c591156240463d831d197221c429f806f819e087a031c4e11acd00ee600839708f6374a011c0011dd600ec00081390ef6008a026cd5b14dd008e065802300fe01bc011800100c60134046811a80ff000401183d700fd032e0008139003e29e203fc125129101be45e88e70f0e2532031c8bb0bd6331a026c8e5186e228a01dc001027201bc01d822505aa3c2201dc0010076013c06080cb009a01fc07088b7023602344a1404d81960004026813907aa030401d806300463904213843102260f2c09883250ae6064a01dc001009a04e41e5811707ae01bc1ea8023019628bc2b68d4716ea00ec21780f1038e047c09780d3038211ac06840d382560b541d48a6081970004048c1391c3501be026823900de0002026c023000204e4060804d013a039453a80cb1bfe034a026c04d0182008c000813901220352070c02300fe238206ac11707aa0f2c03984a3145e05c406a404d8182008c000813907fa0f2c098804d1bfe038404e80e594ea29640c580cb1501038601183fd0002030409c83cb02620134048cdff009e0242026c13907aa128c026809d14ea034e4cf81a11501013609c83d50946045c0678417169e1a74345853f16ca013413780d301ab05f443c822f10d229943258a5481a738141d585b2809b045c07080e5039a091c0a78431086a10ec5448173009a3b8c068c38317bd032e1ea84a281830f5c000409180fe238463e887880ff000409c8b17073a08bc34a8d2f012a29544f7821101da296a037c139060d0136097804d16d5018604383f480a33b944f84023800204e400cc2df026a363c0918307049e0a6c11c8b8080030184000806f00a10006000841700460d8a000c02300060144000806101aa0ff448582bb1d52322c20a805701a50006011800100a2000c0308019121a182c1b0400180c2105c0118001000604fc0288eab121501be0018023023100061e48417004604fc001806100a2242400082bf09c20e745fa868b0c2a1a245e280d507fa03bc5098a1508be01fa030c02304650146048802380022a94011404b806e024a011c02300de018400083fd17ea1a345f4804b01aa34e447382cf09e2238c2db82bb02620904645404b80c22fd43468be9004600040258051018233dc1e4815881832fd43468be910c6229445140bd84d6059c0c1404b8002008c02540519172228c6d58cff01ee22b2025c04b116d008e03780bd00a2018406a82df07fa2fd4011868d17d20b3c69984d70b8614fc7218ab710f502f6030805101aa01bc5fa80230d1a02f44a3894b05763aa46ab813108ee0f1c48d40bd85be0184028806f00460ff400080d517ea1a3416780c1053a08e41b6868f0d7a1a543018be90d0e034420780bd0576339c6ab8c8b0a7e11c402781c302ba0eec07580c9052d02f620789430e8e1384117839d0a2a037425d815f02ba323405e85c90ab210f41a88f39169a032c12b40d197ea1a2c5b2813101de16142fd838b0a7e250c189822f15c503065fa868d17d2035455b887f10f221ec2db82bb0af2355c0848131078e21ca028c06f05be01446e2800100c201bc02882df059e135c11e85c31c2e14fc05b81370b0a12dc043815280a301840378023000222f45fa868f0d7a1a2c30a8689178a16ac45b839d00a2138445c871d0e360432028c39d17ea1a3c35e8689178a16ac06884e1045e2fcc45c871d0e3611cc23a8cd7030206342cf859d012e0144060402385be0f2414d8131059e161458d853f1a6a170c2c9802307a62ffa0a1c055046a29da086ccd7046e063205ec4ff086e03ac513406f817a2534000806117ea1a345f488bb01aa01bc4a485b7057604c40868057078e2462037c06117ea1a345f48d3911ca0b7c06a800107a60f2448c829b026203bc02b8585133601bc12c40bd80c200040a180bd117a39544a540bd82d6035472a80bc82d72fd43448bc51172331c2d68cd904421b2445741438286061c0308001079204c407780d70b0a14fc11e8a2919ee08a4431414380c205ac06a814316be24820a1c143129a13e4493414382d601845fa868f0d7a050c270822f034625240ea82bb04722b7a0d1cbf501aa1a54301868b0c2a1a245e283fd07a62464759809500fd050e0308bf502d61a2c5dd8e550286248c0b581878c16116a0b5c001116e00040c388bd11762fd43448bc50b2e05ac45c41878002018422d88bd1176035c5fa868d17d21a245e284e119d20f045fd83d3115906065fa868f0d7a1a245e2839d045e1b240c641639bf6164a030c001154a1ebc0b181810f2601840c387ab0dbe0a8c27287ac830f0f240b1418180c20f243d58c370f5a06043d482df1b7506061e487ab17ea1a245e28579030e06020c6cbf309c208bc23a84730b96335a0c3c3e50db106067ae87a082c7)))) (q (q (ReplayFast.packedGroup 6 0x29b404a8378817f008c16f8dbb102e008c16780bf0fda2d2434786bd0d1a1a1c3448bc5073a0aec7548d25026214fc20784e1045e145466b84bb1d1d02fe0118ca3103902f627080dc8123024405ac13d00d1024604888df00461fea053c8f700462022051c7cf00461de2048c069027a024403ac075127902460348091012e001416782af0146029c03480b512760abc69382fd1e3d02d61578981045e2e5c56f82391131028e04882af00d2001416780a3014f08f426b8dbb15be170c096853f1406029c66740a38046028c55688168147008c04882af012e0014167815d014608e43f440a3855e006456b409181221e9c04ec0230ecd02663e680230ee5025e6a08004812304e4034407580462062034c005059e0c1416a8309044a0b9a032cd93038d018e3a4833312e20e3c4bd4051873a018a024c3b304a232e2003ce7b0392029c05689ce800b001c0028171103500ee0ad8239041202646e488651d3202fc2598a1e800b0014003c011000e08e409e8308803308bc42d400580320014003823900762a6c0aa4005800e01440ad80490472024400280070032012402880910076056c03a84991a7a019403440758002237c09189410f4e244c66080b501f23db2034c00702b608e424c8e5909b6079a024c0070472014400f8b1b0032000449e80690032000402880070472237c4a0809100921e9a034c019000224f4028801f000e08e417183010272006400080cb11be24ec3d3857b1a520abc4898c3d01ed014600c8aa502a9012616e8cc10de21a1c5f4863b0179006600382390032014400f815b00d2125469e81bb009201d454d8ca680eb08e424a852d099e0f4c1eb807500823752034c069000e08e454d805080d3205404e806900a2001c11c80970ff6160408f8c04813b001c02880918472024204bc80910be025c3bc4051902a001c00c805119ee14fc0348bab1039014640a80690146049416f8069000e2e6c6c780c1079604c440e859700a2033c5db8d730fe9014614e8050813308240648206812f3a0c2bd868d1a6e07b200cc8150132001c11c809d0032205c1ce83d70b06001c142817905d208bc40e84e11d061a2434686950d1e2f1432e8be90c061af46748bf30922145438587070ece0f041de857f0afa12f426086830c7e1a8c2428cbf00ae3a445e98bfb012e0cec2fa82c68033006454d80a38272030204ec099000e027438880a314910276003809904720fec04e801f02b63a0c34a868f0c061af405180d30e25028e17080f502b6007c1b6829d188208e4051827f0bd211642288209038600bc5b68de11add034e1ce80dd045e13746a980951ade022479a409d9492026640a80690ff6047c04c8d9110b502661fd8aab103901a6003803b85c6370c51d4007813a04f4003803b004621da01dc7d9000f027401d801f05f6001c51d8154800f00ec008809d013203fc17d82ff003e035402a80d3052e037c34d800f000e11a4034818e81bf0f241e9813101de01c40c7834101c9034e07f80d281ab00ec00f809901fa027417f810481a704ac40a4099813a00ec17d801f14760554448403b813a04f407080d505be0a6c14b803b013a04e41e4813101a6035c02a80991336371c139816281ab00ec04e8109004624fc011813901a6015446f82ab136637fc06a80de821300ec011809d02720b8c7a888df02761e9a06fc7cf0656037c47b40e180760384011893c81c300ec011893f0076027409c80d300aa0b0c65589b302620f1c03840d3804601fe09c87a68077027409e803b02c2034c16f8e49102a206c03f83c902622d3c34786bd0452205c2708491101d01fe03f877710a6216442e82c3029901fe03f8771109e042442882c308f233642bc8c1480ff0fec40c87671606205a01dc0d302c20b7c01d886110aa0fec741868d17d239243bc885b021a050c562809510be04dc1f8807f07a620ea069c0d3027a0272069c7fb0076058408d80d3047a0462069c0d30452038440488e109c22d240b4868e81c3038406a83fb15561dca070c86107f604d201dc2771c42058417180cb0076201c3bb885302b22162065c23d025100ee06585dd09ba0f241148131080220545a7868d17d2038445288e107a600ec3ff40e18ee60f4c01d876a819703840658e8307f6054c34688e102d61d920b0c139013b006404e40fd85860adc3fa409d813a00440b0809d01fa0f14098817302fa035c02a8a17133e371c630417d8f2629d4156826882e71fec0b98766813b05f443b8001013a05f43f387d7190e1fa204ec17d013a0b8c183417d81fa05f40c088de82fb060c07e817c830703f40c0c001025505f653a82ab0f4d05ce1558a74802b0b0c00a416b97d22b12070c0e110a103f61eb80fc82d31af4248880081fb00641e880fd02d61f6207ec1730002237c0b98001127a05cc000822902d20f5407e891282e71fec40c822902d203f41ea880c82c3027418440d981b2322a0afc42902be058208cc169023100565a480150d1a0f047274155800205520b8c001127d046e08d87e282d7000443b415d90aa217c42d8d7d002905664528beb169105362bc801588f232145a44009802a0024049814c818320643b3881d01821fb20a9c3fb1d0636f434681890ee504d63bc8d63114904ae3b3881b0ff622945f58e82824b206440d87fb0f0e) (q (ReplayFast.packedGroup 6 0x1e658a8ac713ca01e425681390d8e2c3a012c09d02f202a4073800501e22a8c58a8ac713ca112c01286c715d503c613980fd0532040a073c0bb0152027407e801f04060324731842b086210d429d85c1081e03bc2b681c501e200bc0e381f30222039a08bc0fd0022005408640e787aa045c11d849a81c7039c071413d813a2a8c587825f16822baa054c0fd04ce001407e801f0022114c05485390ae60f2c09f8dde822f0f5408b896f1cc502165a2808503e504ee1ea83c701dd02de05b882b05761da2081c10310560a8c3fe4139804e11241ae8976816702cc0d5405d8b7e16e4043805c810b02145b9413584ce03f2099c88500061f8a098ceff040a03da086c10d110903661fb80d8825f004432d412b86ba203a094c209051a03da093c1330fdd03de00280f680ab13a402a412585b20bd4322864d178a2f6c6b48bc28247382c74140cb89e613bc065410b857a042a08fc4d704763dca08cce831792037a084c23b02bd040e15a8108817f053c29c80be81a7168404880d30ace14e427640dd879e00fe1e680030022047c1d080a301ba1dbc3b6876b062a0e3c1908b3301120c7c01f40dd823e0e841e6800300220464081880f058215e41d083cd00060044091870f107220d42068c750fe2086c16d822b01ba30e42f74123871e2c42081c00305d206ac0d68843020637444d14119823e0e841e682e9024610940d681190205048e00184251085047e0c880030ece0ba437e8022807f00fc0fb40a5814a000c0df410382062542089c7bf0f6a1ec42cb85790c350296253863280db02941e7806c814b0e84089406d800a0f1405183d101de00cc2b888c300da0dac525406d8fde06dc52540438086270c03680a51329046e1d083768233015c1c783151986270a051c3a10146044e66f8ee306ea0fbc10a40a3879e0f441748023032a000c0518e93184d028e2f681568087028c02140b181621e4205ec0bd0e75043600087da80db01b40ce89c28213000c14f8804820b20ac000895e80db067403640f391da00043fe40b780060ad415987748163094c12580b08157004405540b38b5602ea026c04d14e902ae087813e81530edc07e409d813a135c05d40a5815602944c640a3815203ca021c9cd0166010a04ec0bb03b207ac0f280fd003e00142de82670406398c218809d0146099c088800a814703f42de820304ce0324051801f01de0efc07583c7005e39c40e180b702ea289200ac0030029038e071801c8207000c41b40fd800a007c07bc3170fd903ce0ce89cd0142277a072c2d7120d038614a8814817b20ac41680bd105d02d640b816f000202d449d40df85ae3a6a03ec07d025d01d603a848e81bb01d453d40d580ea1bb2069c075192d032e03a8ba6818301d45b640bf80ea10f200ec075003902f62008e1c80e7080c03982668177001410040b781d6092c01781c3016319d43c18888814f2a5456f825515a9028e54a8adf04c62bf2005ca750016294204ec3c907ae03ba04cc3fb0161025e1598dd681230244001870881230014396407580ea0014398407f85b632da03ac0030e1901ae48288ff062a2402034cadd1d05018e15e83f719261a5432786890c720b6407c829305ea061464d4055870e3b445da402b80561f6201dc8c505722212011c17f121500660018001120d005e0aa87d8802b0ac415a87e48017098c543400983f62ae2002c069027a001400a8069059e0024005823d04720bf42b1829b052e0f4c00b85930d36003c00981751bea10bc0e383ab00c62cc459b8217159d005e6a18bfe8017002400282cf1635002603480090472001400a82cf027202ea004c00500d20b3c181812d0032135c00480170016052427e4009800a0b3c00a8069060604b400c80090046135c2e1803b0b8e0fa41e983a5024e0de201dc55d0b4a323424383d30a5a13cc1d2402389ae170c70f852f00d62a3429988c7092a12d405b401980d2025c0028015059e0c0c09c812d003215847128c83168621ac1e483a7007638341e9806305f100660028069012e005409c83c901de04c400c8055004616ec2c9886b07a63bec18581cf00c6238404c8e2d054201fa011c005002a0b3c0348139079204c407785c31cce2a2c0118efb00fd008e45a8023022501560028015012e0b3c181806902720f2400c80ef001204b402a84d91df604c407780751cce2a2c1e9806300ff2bd4522822f088e1fca03ac3270b262d0c2e2886b191a0f4c1bc846d039e0e24560836680ab170c2e38e6707de2a2c1e983ab06ea13fc1da8389166d006605180a70032015415080f280ab006400088d280331de400c88090ff20a8456f401580d204f403a801501220b7c0028dbb1276024400a82df053a0014651809d0a7a01541b6822f059e36ec11c815b12821cfc27084d103e210e4574405580fe0054034813900aa0b0c43b405590ee015423c89b316260d34038409d80fe024400a8005194620544a0809d017a0aec45a40bd928215e436a83c7122502762bc81311e5222d203fc01500fe01a200ac0910046001416f8dbb00d204e404e80bf102e00141678b490d1a1a5434786870c061af400a857902061f6411c815b017900565a4868f0d7a1a5430180050a7a0a746dd8ca3059e1c5400c80150fd208e41b6815b09a2361406e81f903e212d42d88089010e) (ReplayFast.packedGroup 6 0x8c400d4073800a23fa016c2db04563382015c22b02310076002813e803700140154013800a04fc0094017879e007407b801b07ae005c15987a68037006c29b84f507de17741bc812d0025006e00d801d07a60f5c1e480f70bb2176c26e82d5005a20fc48e80970f8218343e4402d8bb60b5400e83d307ae0f2407b83f7012e073c547802c803b03dc1e483d7000a03bc1b5801c8053059c0144045800a0382003c00700890196003813080c7001c6b64061800e042201cc0070071017600381f4809b001c06a403d800e07e201dc0071ba100d60038d84805f001c0f7402d800e2c8a013c0070b8d007e00381f0803b001c5204017800e2c2a009c00714f1004632f800300020394079400d800e26ea005c3ef19e500262e18007800a007c008800b02aa20540038011027e0f5c07e8009001a0ad401140098012003600f800b005d00260068009044a0bdc3268bdb168e0472004c0090025002e00f8007002209d4005800d027e07741eb800901fa0064081801395be279405689b2801708040318011102a001c008801f04ea04fc1eb80fd020600340058225013a006c0098ed90a7e197c40582f70c921a1c00b88b11a22238406985d8802f0f5c011401381fa040c0088013003a0412009ce0f0115001e05d800d13aa00244cf8007014227da003c5ab0012267c00689d5000e07740568a6a800f02745418009133e001c530800d001629440098a850012267c00689d500221cdc0578a7e8027084c52c8b951502066428384c6801b0024003801103d2003405d81e3013a16ac530899f14a229ac33d8a8307da112c31386b303fe2d5c4fb850f0a1214445408a85135a29fa006c00d01fa007c13880130d360eda009c111002500360f18013000a00441eb8009003e024439c8271026a0f7401a8f5b168200340c78017018238bc0e18133021a034416a81170049005e00480fd002200340c781c3004e018479080d080270014008813f002607a46ef80fc8027007c0838b408013001400480130156005c03d807c802f00245a08013802603f413380bb0b7203f40098267013a00240f1802d0b7e0214049401383d200260028009000e007c4ed89e5002e0774018862113c207ec4ec81a908d227b42c980130162043c4ea40178012279407e801f13ae098412a89d113c6032424f89d48017001c00b4009800a002407e800b076e02ac026400b800a004401e800a804f001407e8117057202ca005c00b001201e2005c005001203f413380ab0015005e04e81f28013007c00b803108d202240ee80050c42009c2c98009022a02c2013c05d03ba007c3108031013a005c5be8165087e00ec5358a83150229f4256850f004e0d740ed403b802e001400f803a80bb001c00f8031002e11a456881dd0112001407e8a610156288c1328008802f001c00b8a61000a004401ec115027d005e0ee81a9002e2ad410889ff041e2bc40968a6a802f07ec0d4800703fe066c4fc812d14b10026003801f15be2b1c04e81f3006200240b2842703f6380455c400983520022009c0fd11162742003c013000e005c01e83d703a2072c006817b1bee02a2009c007002e07440e5818e800f00f41eb81d1001a004c0e881d7039602a46cb81bb08de39040034013807a0f5c02e81d1013a075c0e580fd003e00340dd80a9038614040768ec70026127c4d08064802f017400f801680bb01740e88073003e09d202ec0bb00ba14042d081d1013a072c2df808480bb2d8405d403d817600f42d085d90176007c01e8275016e074407e8501020e017412d403d800a007c00881550cc600f4070876701fa025c1fc811c807b001401e40a9813a072c29680a9016902de0e8801f1cce01ca054c0a916762ce42848af680e703f400f807281532cf457c85070a1e2bea01dc06300062c2c05480b101ee00ec05b8b2f04ca290452f8b2902a222240d089bb021e29e205bc279079625a412e403b81522c2c07b8aa904c200ec52040a980022c2c00183cf118a04cc15b83d70f7100ee5548b0b000602c4000803b165e098c1e888c480772c2c0588273160a0f4412a803b11a1029e09a812880f303f41398dde80cb07cc29685011b2e048409b406380220062030c7e70002225a02ac09b00a9017e7418bad0d121a3434a83e10cde1a1c327858b05ee0dbc178403d803e00be0aa880a804b000c33882f11d42211200ec0fd00221cec4138d070ff9005631e880f07f20014405881d050a199c383870b024e007401180150df2206a00ec58105521bac3658c931ce604942218689178a174406685d4802b001440583c91026003c1eb8d0b0ece018c3ec400f902e001440582d7018a2d22006c0a9001a02ec07385bf0b722d145a0400d8152039c07e82730022001400c80150396029c0128015001a072c05480bb01ce16e42df809d003e02440dc802f010a003c00e805f01d5003e2dc85bf018e0182006c0fd0152039c13981cb014e004400f8005003200940bc800d007a0ee4007403d8ada0192007c0fd015202ec07385b90b7e02740028091075e021407180b7027900360bc8011003e03f400280a901ce0064006800f145e05b401e83af020604f2012c00505e5005607384530152027400f81f3002a11b40d7813b0941005600880fd000a02ec05480e7003216ac04e802500f2045c00a82b90209))) (q (ReplayFast.packedGroup 6 0x14010800b003200c40048001001e011407f83f919261a5432786310036007411583930476299a015c009001e0114017809306ee137427a8019028200c41fc8c930d122f147978ebf0055004e0098010805f000407f800f008a007404d838713e5003e1e780090102006403e800f1e260002007c3c5016a020400c800101fe03740044001805e00041e88044800300bc0078019007a000402b808707ae01f42bc8007005a331c00d82b5002203dc1e5815b002a0fdc5a780510d121a2c05a8bc50cca08ec0318aa10386022401883e101f600da00fc005003e008201ec03d0796005201ec00100ae0f5c03e8b4f0d161a345b28687001e006460d80f7000e006c033802982b600960248030801f003c20b801e801f105c0078020802f00f400b8140802b0274409400f800a0022003c00700ae089c00c80871d4231b2004c00700ad0016004800507ae01f2002c00f000a0a1400180450552005400880230122009200ac045055200140048e830f0e01a434a80f70a7e193c07482f7043e01e2007c00f008900260178005008a0a9c07c803f07b60064006802300fa00442bd8e83024600243c380690d121a34067804f01ee14fc31c868717d208340a3824308e200a2002c003102601140028041179a2d3c006829f002a1a52020c0031026001402280db00f900161428004801f000c007403f816a1b84018403d845a02d201dc15b009200ca01cc39f00e500de24b8072806b0f1c039403387a601ca018c11d008500be03b80408043020c023401982ae00da004ce8301f20a9c30840078012024c00c83d100320f3400380b500e600641178003079e0f1420a80410d26010a00fc021157e0f5400e4009803202841e780090102004403e83650006007c039809b011e00c40bb837d014a0f2c036401f8142002400f83a306ca00ba00fc0110dca02d2004c009003602841e6809b011e08a400f4009879e00cc05a84d7042a018402980090b46056c1e28572803f0e0400f8073017231ac35a403394220282015c02b002100c6047808a805f026c1c0808f13d6368450640298d6e0a44014801a8057004c03e402787f6025a008c81b000600c2005c02109ea002c34c400d87a60082003c007079a01ca003c00d005e001c1e8832d1e7601c411d803c801b0f34008823b003e0032008c011000e00bc27780348023004401380730e6a3b8c6234027802238d401383c507420f3c05183d1006601f400385ed007215e401d809f0a8a067c0154027800e009c25b811a807700ec035822300b900e601c804b0446249a015cd19183a0c5403280d7007d007e015807280230f34039802f000e007c11d801b00b20032002c0050021029600281128033001400c40a1800a069a04ec00506bd0246002865e810f0014331406d800a256a035c00512a9019600287b280bb00143de404b800a1efa023c00511a9010e0028900808300143ce403f800a208201dc005105900e6002882e806f00144874031800a2432017c03703be00dc1e68b79005e0f3c003823b078a01cc00d805900fa11f41e88071137e27144c78031025500de01783a1000e14ca017c3a1079e0f34017803706a600e40da81b30096010a01cc2eb06ed00de1d08374805f00bc1e683a1079e01b404384571bba056c250402f805e0f34003805d03660f440388005014a0032017c0371b5d001e1d080070a3600bc1bb812d0742001c28d83cd06ee11441e88cdf0072011c0388cd5091206d405380bf00c900e61e883cf079a0f142f6800500e612ec26b80310cc602f401f8323137900c60028415034e088c119402f8dd2108a003c3a1005e0f3403983c5063e001a017c03b07420f3401883d1008201c411d85310a0200ba018c3a1079a07841e8803119da00e201dc3d1079a3cea009c3d70026001404884d70012157c70f83d701de03dc1e6803b00e2029404e836b00d6266204ec0170006037440e409189ae08ec0488009023e032c24a8533079e0f4c1d24093800a06f4408406780ce01ca045c09b089a0da2040c3cd004101d61f58c7880af0014405404d85ca08ec0ad81c301ea01d2011c0910099008600280230126000c01080731036020402b80e08103000c0408811070a32543fd83d1055217f43b34081800a000c115805701c217b464a812f102e1fec25d839b0289015e11580030732091434a864f01be32543fd4023804201cc002890d1016000407083cf192a07f401188d50a7e0f443ce80571aee24242f884770dae1632010c00500e6008407083cf00460204405809d0f3a015c4848d2911aa0b94682808a80af00143ce805710160f3c2f689011206023c061814a813b0014039809d0bda240448183c5011e0df4482409d800a01cc1e7890912020e343394081800a00840708073013a001400183cf00460f44115876700ae0b04040881707361b541e083bd181e318c61940818bda20440408680813b001401080e1079e008c00180730ff615ec154880f078a389c409408b80ae0e6c23b822f0a2e1b0435d860f0cc21a1c23087330066102c080402b80b2006a010c0050002105c039880b01263b14015868b0d2a08ac1728c791776180c045859500420f2c409402b800600ac3fd4093810a01f2045c00514361d343b34085879e0f5c009407d800a008a03dc2a51d0501ce0cb807280f3) (q (ReplayFast.packedGroup 4 0x24159802c8017004c03e80010012003407b82b3001e001401080450022009c03d80990a8e082c00c805f0016024a009c00d002e004a006c007003a003c022800d00fa387c00883c91d0600543458b65005100360078009000e007400080450582003400883fb1d061a343438be9003e14fc012804f00de322a012c00f008a00340088e830d122f140048007000a0084026807f0031007e1608ce5181d006e741868d17d21a1c1608d490a8a32f41e08b990b2100360078007003a01140ad802b19261a2c5b287c5004a0052003c00f008a006c006801f000e01f200fc001001e0114004801d003600bc05a801f001a006470f80111d061a543278630805f016c68a839708f61a3432e8be9067a042a00fc0010012006c15e801d00b6003c02280f701b2005400f83c900f9005e07b8009001e01140008027002e01ea00fc00f003a0004022801f08390036000801d001e0114015841d001a01f2015c00f008a007e1fc8030803b0024001801d010e003c00f8008803b007405a8009045a003c0228001006600d403e8015058226a200ec00f001200140108045000203fc015803900620074049809b00aa06c452780188057003c022802f012600ac02a80188057003c022802f012600ac04a8009000a008434084dd036200c2017c00f0012) (ReplayFast.packedGroup 3 0x800f008a00240028021003a002c05a8d150d1a1a1c32e8be9000600441fd808500fa0b0460184770036355c2bc8015011a01d400c4003801a01f41e48003000e003c004800d00fa011400e800b016a34543458b650002005400982b301ee00ec0184003801e011400e800b016a34543448bc5001200140108003078232540438c6f0031004e0078045003a002c05a8d150d1a2fa46078000801b003c022801d001602d468a868d0cba1a1c1cb800900020b04601847717ce0ef46ab8339019e0ec475280148017004c03e800f008a003407b80011d52005400580230032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21168 : (runProg 6 (evenMask 217) (s21168,get4 s21168 0) p21168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h78 h79 h86 h87 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21168 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5130 u78 78) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1152 23),(R Z7135 u92 92),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 Z2335 45),Z3397⟩,⟨⟨(R u65 Z227 65),Z5373,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1357 u92 92),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2650,Z3716⟩,⟨⟨Z573,(R (R (R Z5709 u29 29) u93 93) u102 102),Z573,Z573⟩,⟨(R Z1672 u92 92),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R Z2838 u87 87),(R (R Z4080 u29 29) u93 93)⟩,⟨⟨Z993,Z5865,Z993,Z993⟩,(R u8 Z2053 8),(R u43 Z3018 43),Z4942⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5149 u78 78) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1168 23),(R (R Z7201 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u108 Z2479 108),Z3491⟩,⟨⟨(R u8 Z354 8),Z5417,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1416,(R Z7451 u92 92),Z1416,Z1416⟩,Z2678,Z3774⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R (R Z5728 u29 29) u93 93) u102 102),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1779 u102 102),(R Z7777 u30 30),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2873,Z4459⟩,⟨⟨Z1009,(R (R Z6792 u64 64) u128 128),Z1009,Z1009⟩,Z2083,(R u109 Z3134 109),(R (R (R Z5004 u29 29) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5168 u78 78) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u49 Z2523 49),Z3585⟩,⟨⟨(R u1 Z414 1),(R Z5609 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,(R (R Z7556 u64 64) u128 128),Z1432,Z1432⟩,Z2745,Z3831⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5746 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1875,Z2947,(R (R Z4537 u29 29) u93 93)⟩,⟨⟨(R Z1040 u92 92),(R (R Z6868 u64 64) u128 128),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u43 Z2224 43),(R Z3205 u128 128),Z5023⟩⟩,⟨⟨⟨Z177,(R Z5192 u78 78),Z177,Z177⟩,⟨Z1321,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1321,Z1321⟩,(R u113 Z2558 113),Z3658⟩,⟨⟨Z488,(R (R Z5659 u29 29) u93 93),Z488,Z488⟩,⟨Z1605,(R Z7652 u30 30),Z1605,Z1605⟩,(R u23 Z2796 23),Z3875⟩,⟨⟨(R u86 Z926 86),Z5783,(R u86 Z926 86),(R u86 Z926 86)⟩,Z1967,Z2985,(R Z4905 u78 78)⟩,⟨⟨(R u86 Z1134 86),(R (R Z6981 u64 64) u128 128),(R u86 Z1134 86),(R u86 Z1134 86)⟩,(R u45 Z2309 45),Z3321,(R Z5081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5137 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1156 23),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u45 Z2339 45),Z3433⟩,⟨⟨Z247,Z5379,Z247,Z247⟩,⟨Z1365,Z7399,Z1365,Z1365⟩,Z2661,Z3758⟩,⟨⟨(R Z589 u44 44),(R (R Z5713 u29 29) u93 93),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z7739 u30 30) u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2844,(R (R (R Z4146 u29 29) u78 78) u93 93)⟩,⟨⟨Z997,(R (R (R Z6599 u30 30) u64 64) u128 128),Z997,Z997⟩,(R u8 Z2059 8),(R (R Z3073 u44 44) u64 64),(R (R Z4980 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5153 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R (R Z7237 u64 64) u128 128),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨(R u8 Z360 8),Z5595,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1420,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1420,Z1420⟩,(R u49 Z2682 49),Z3800⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5732 u29 29) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2885,(R (R Z4472 u29 29) u93 93)⟩,⟨⟨Z1018,(R Z6819 u92 92),Z1018,Z1018⟩,(R Z2100 u72 72),(R u109 Z3145 109),(R (R Z5008 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5177 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1284,(R (R Z7291 u64 64) u128 128),Z1284,Z1284⟩,(R u49 Z2528 49),Z3616⟩,⟨⟨(R u65 Z440 65),Z5615,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1438,(R Z7597 u30 30),Z1438,Z1438⟩,(R Z2757 u22 22),Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5750 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u108 Z1881 108),Z2960,(R (R Z4545 u29 29) u93 93)⟩,⟨⟨(R u86 Z1122 86),Z6889,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u108 (R u107 Z2271 107) 108),Z3209,Z5036⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5352 u29 29) u93 93),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1333 u30 30),(R Z7340 u16 16),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u49 Z2591 49),Z3675⟩,⟨⟨Z501,Z5663,Z501,Z501⟩,⟨Z1625,(R Z7657 u30 30),Z1625,Z1625⟩,(R u23 Z2807 23),Z3879⟩,⟨⟨(R u23 Z941 23),(R Z5789 u102 102),(R u23 Z941 23),(R u23 Z941 23)⟩,Z2018,Z2990,(R Z4911 u78 78)⟩,⟨⟨(R u86 Z1138 86),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R u109 Z2315 109),Z3327,(R Z5087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1160 23),(R (R Z7179 u16 16) u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3439⟩,⟨⟨(R Z272 u22 22),(R Z5396 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1384,Z7426,Z1384,Z1384⟩,Z2669,Z3762⟩,⟨⟨(R u108 Z604 108),(R (R Z5719 u29 29) u93 93),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2856,(R Z4172 u78 78)⟩,⟨⟨Z1001,(R (R Z6730 u64 64) u128 128),Z1001,Z1001⟩,Z2063,(R (R Z3078 u44 44) u64 64),Z4988⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5157 u78 78) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1218 8),(R (R Z7248 u30 30) u92 92),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u113 Z2512 113),Z3536⟩,⟨⟨(R u8 Z369 8),(R (R Z5601 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1424,(R Z7503 u30 30),Z1424,Z1424⟩,(R u113 Z2708 113),Z3816⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R Z5738 u29 29) u93 93),(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R u79 (R Z773 u75 75) 79) u111 111)⟩,⟨Z1849,(R (R Z7807 u64 64) u128 128),Z1849,Z1849⟩,(R Z2891 u128 128),(R (R Z4516 u29 29) u93 93)⟩,⟨⟨Z1027,(R Z6843 u92 92),Z1027,Z1027⟩,Z2175,(R (R Z3181 u30 30) u64 64),Z5012⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5184 u78 78),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1306 u93 93),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u113 Z2549 113),Z3620⟩,⟨⟨Z460,Z5644,Z460,Z460⟩,⟨(R u86 Z1563 86),(R (R Z7632 u64 64) u128 128),(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u86 Z2769 86),Z3861⟩,⟨⟨Z883,Z5758,Z883,Z883⟩,(R u109 Z1930 109),Z2968,Z4576⟩,⟨⟨(R u86 Z1126 86),(R (R Z6916 u64 64) u128 128),(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R u108 (R u107 Z2275 107) 108),(R Z3234 u64 64),Z5054⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5363 u29 29) u93 93),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1342,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1342,Z1342⟩,Z2628,Z3684⟩,⟨⟨(R Z510 u78 78),(R Z5685 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7666 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2818,Z3883⟩,⟨⟨(R Z983 u87 87),Z5807,(R Z983 u87 87),(R Z983 u87 87)⟩,Z2032,Z2995,(R Z4916 u78 78)⟩,⟨⟨(R u86 Z1143 86),(R Z7056 u16 16),(R u86 Z1143 86),(R u86 Z1143 86)⟩,(R u109 Z2326 109),Z3339,(R Z5118 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1164 23),Z7191,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R (R Z2456 u44 44) u64 64),Z3455⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z5411,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),Z7442,(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,Z2674,Z3767⟩,⟨⟨Z618,(R (R Z5723 u29 29) u93 93),Z618,Z618⟩,⟨Z1754,(R Z7771 u30 30),Z1754,Z1754⟩,(R Z2866 u64 64),Z4280⟩,⟨⟨Z1005,Z6757,Z1005,Z1005⟩,(R u8 Z2067 8),(R u45 Z3111 45),Z4999⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5163 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1238 86),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u113 Z2517 113),Z3572⟩,⟨⟨(R u8 Z376 8),(R (R Z5605 u29 29) u93 93),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1428,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1428,Z1428⟩,(R u113 Z2726 113),Z3826⟩,⟨⟨(R u79 Z809 79),(R (R Z5742 u29 29) u93 93),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R Z1858 u44 44),(R (R Z7845 u64 64) u128 128),(R Z1858 u44 44),(R Z1858 u44 44)⟩,(R u113 Z2928 113),(R (R Z4530 u29 29) u93 93)⟩,⟨⟨(R Z1036 u92 92),(R Z6851 u30 30),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2201,Z3191,Z5016⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5188 u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1311,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1311,Z1311⟩,(R u113 Z2553 113),Z3641⟩,⟨⟨Z475,(R (R (R Z5655 u29 29) u93 93) u102 102),Z475,Z475⟩,⟨Z1579,(R Z7644 u92 92),Z1579,Z1579⟩,(R u86 Z2778 86),Z3866⟩,⟨⟨(R Z908 u22 22),Z5777,(R Z908 u22 22),(R Z908 u22 22)⟩,Z1956,Z2978,Z4655⟩,⟨⟨(R u86 Z1130 86),(R (R Z6958 u64 64) u128 128),(R u86 Z1130 86),(R u86 Z1130 86)⟩,(R u45 Z2299 45),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z5077 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5369 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1353,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1353,Z1353⟩,Z2646,Z3710⟩,⟨⟨(R u43 Z522 43),Z5705,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1653,(R (R Z7684 u64 64) u128 128),Z1653,Z1653⟩,Z2830,Z4058⟩,⟨⟨Z989,(R Z5821 u102 102),Z989,Z989⟩,(R (R Z2048 u99 99) u111 111),(R u43 Z3005 43),(R Z4920 u78 78)⟩,⟨⟨(R u86 Z1147 86),(R (R Z7094 u64 64) u128 128),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R u45 Z2331 45),Z3378,(R Z5126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5133 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1153 23),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u45 Z2336 45),Z3399⟩,⟨⟨(R u65 Z232 65),(R Z5374 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1359 u92 92),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2651,Z3719⟩,⟨⟨Z579,(R (R Z5710 u29 29) u93 93),Z579,Z579⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7697 u30 30),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R Z2839 u87 87),Z4114⟩,⟨⟨Z994,Z5870,Z994,Z994⟩,Z2054,Z3052,Z4949⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5150 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1173 23),(R (R Z7226 u64 64) u128 128),(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R (R Z2485 u111 111) u128 128),Z3493⟩,⟨⟨(R u8 Z356 8),(R (R Z5587 u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1417,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1417,Z1417⟩,Z2679,Z3793⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5729 u29 29) u93 93) u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1780 u102 102),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2876,(R (R Z4469 u29 29) u93 93)⟩,⟨⟨Z1010,Z6794,Z1010,Z1010⟩,Z2092,(R u109 Z3137 109),(R (R Z5005 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5169 u78 78) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R (R Z7277 u64 64) u128 128),Z1254,Z1254⟩,(R u49 Z2524 49),Z3613⟩,⟨⟨(R u1 Z417 1),Z5611,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1433,(R (R Z7577 u64 64) u128 128),Z1433,Z1433⟩,Z2748,Z3842⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5747 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1876,Z2952,(R (R Z4539 u29 29) u93 93)⟩,⟨⟨(R Z1041 u92 92),(R (R Z6873 u64 64) u128 128),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R (R u43 Z2225 43) u44 44),(R Z3206 u128 128),Z5024⟩⟩,⟨⟨⟨Z181,(R (R Z5341 u29 29) u93 93),Z181,Z181⟩,⟨Z1322,(R Z7332 u16 16),Z1322,Z1322⟩,Z2575,Z3671⟩,⟨⟨Z489,(R (R Z5660 u29 29) u93 93),Z489,Z489⟩,⟨(R u79 Z1608 79),(R Z7653 u30 30),(R u79 Z1608 79),(R u79 Z1608 79)⟩,(R u23 Z2797 23),Z3876⟩,⟨⟨(R u86 Z927 86),Z5786,(R u86 Z927 86),(R u86 Z927 86)⟩,Z1969,Z2987,(R Z4908 u78 78)⟩,⟨⟨(R u86 Z1135 86),(R (R Z6991 u64 64) u128 128),(R u86 Z1135 86),(R u86 Z1135 86)⟩,(R u45 Z2310 45),Z3322,(R Z5083 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1157 23),Z7160,(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u109 Z2356 109),Z3434⟩,⟨⟨(R u8 Z249 8),Z5387,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1381,(R Z7401 u92 92),Z1381,Z1381⟩,Z2663,Z3759⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5714 u29 29) u93 93),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2847,(R (R (R Z4147 u29 29) u78 78) u93 93)⟩,⟨⟨Z998,Z6713,Z998,Z998⟩,Z2060,(R (R Z3075 u44 44) u64 64),Z4981⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5154 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z7238 u92 92),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,(R u113 Z2508 113),Z3510⟩,⟨⟨(R u8 Z363 8),(R (R Z5598 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1421,(R (R Z7488 u64 64) u128 128),Z1421,Z1421⟩,(R u49 Z2686 49),Z3810⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5734 u29 29) u93 93),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1804 43),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R Z2887 u128 128),(R (R Z4513 u29 29) u93 93)⟩,⟨⟨Z1019,Z6821,Z1019,Z1019⟩,(R (R Z2101 u72 72) u102 102),Z3158,(R (R Z5009 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5180 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1301 u93 93),(R (R Z7292 u64 64) u128 128),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u49 Z2529 49),Z3617⟩,⟨⟨(R u65 Z449 65),Z5616,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1556 86),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u86 Z1556 86),(R u86 Z1556 86)⟩,(R Z2759 u22 22),Z3858⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5751 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1882,Z2962,(R (R Z4548 u29 29) u93 93)⟩,⟨⟨(R u86 Z1123 86),(R Z6892 u30 30),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R u108 (R u107 Z2272 107) 108),(R Z3210 u128 128),Z5042⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5358,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1339,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1339,Z1339⟩,(R u113 Z2602 113),Z3677⟩,⟨⟨(R Z506 u78 78),(R Z5664 u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1630,(R Z7658 u30 30),Z1630,Z1630⟩,Z2808,Z3880⟩,⟨⟨Z960,(R Z5791 u102 102),Z960,Z960⟩,Z2020,Z2991,(R Z4912 u78 78)⟩,⟨⟨(R u86 Z1139 86),(R (R Z7026 u64 64) u128 128),(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u109 Z2316 109),Z3328,(R Z5115 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1161 23),(R Z7182 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3447⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5408,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1385,Z7429,Z1385,Z1385⟩,Z2671,Z3763⟩,⟨⟨(R u108 Z606 108),(R (R Z5720 u29 29) u93 93),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1731,(R (R (R Z7762 u64 64) u92 92) u128 128),Z1731,Z1731⟩,(R Z2861 u64 64),(R Z4176 u78 78)⟩,⟨⟨Z1002,(R Z6732 u16 16),Z1002,Z1002⟩,(R u8 Z2064 8),(R (R (R Z3100 u92 92) u123 123) u128 128),(R (R Z4991 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5158 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1219,(R Z7250 u92 92),Z1219,Z1219⟩,(R u113 Z2513 113),Z3559⟩,⟨⟨(R u8 Z372 8),(R (R Z5602 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1425,Z7507,Z1425,Z1425⟩,(R u113 Z2714 113),Z3817⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R (R Z5739 u29 29) u93 93),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1850,(R (R Z7822 u64 64) u128 128),Z1850,Z1850⟩,(R Z2892 u128 128),(R (R Z4520 u29 29) u93 93)⟩,⟨⟨Z1028,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1028,Z1028⟩,(R Z2176 u44 44),(R (R Z3182 u30 30) u64 64),(R Z5013 u102 102)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5185 u78 78),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1307,(R Z7307 u16 16),Z1307,Z1307⟩,(R u113 Z2550 113),Z3632⟩,⟨⟨Z466,Z5646,Z466,Z466⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7634 u30 30),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,Z2771,Z3862⟩,⟨⟨(R Z904 u22 22),(R Z5765 u102 102),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u109 Z1931 109),Z2971,Z4579⟩,⟨⟨(R u86 Z1127 86),(R (R Z6922 u16 16) u92 92),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u108 (R u107 Z2276 107) 108),(R Z3235 u64 64),Z5055⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5364 u29 29) u93 93),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1343,(R (R Z7358 u16 16) u92 92),Z1343,Z1343⟩,Z2633,Z3686⟩,⟨⟨(R Z511 u78 78),Z5699,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7672 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2819,Z3884⟩,⟨⟨(R Z984 u87 87),Z5813,(R Z984 u87 87),(R Z984 u87 87)⟩,(R (R Z2043 u99 99) u111 111),Z2996,(R Z4917 u78 78)⟩,⟨⟨(R u86 Z1144 86),(R Z7062 u16 16),(R u86 Z1144 86),(R u86 Z1144 86)⟩,(R u109 Z2327 109),Z3357,(R Z5123 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1165 23),(R Z7192 u92 92),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R (R Z2457 u16 16) u44 44),Z3456⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z5412,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R Z7443 u64 64) u128 128),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,Z2675,Z3769⟩,⟨⟨(R u45 Z625 45),(R (R Z5724 u29 29) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1755,(R Z7773 u30 30),Z1755,Z1755⟩,Z2867,(R (R Z4425 u29 29) u93 93)⟩,⟨⟨Z1006,(R (R Z6763 u64 64) u128 128),Z1006,Z1006⟩,(R u8 Z2068 8),(R u45 Z3113 45),Z5000⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5164 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1240 86),(R Z7258 u30 30),(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R u113 Z2518 113),Z3575⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5606 u29 29) u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1429,(R Z7531 u30 30),Z1429,Z1429⟩,Z2734,Z3828⟩,⟨⟨(R u79 Z810 79),(R (R Z5743 u29 29) u93 93),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R Z1859 u44 44),(R (R Z7847 u64 64) u128 128),(R Z1859 u44 44),(R Z1859 u44 44)⟩,(R u113 Z2937 113),(R (R Z4532 u29 29) u93 93)⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z2206 u105 105),Z3201,Z5018⟩⟩,⟨⟨⟨Z161,(R Z5189 u78 78),Z161,Z161⟩,⟨Z1315,(R Z7320 u16 16),Z1315,Z1315⟩,(R u113 Z2554 113),Z3653⟩,⟨⟨Z477,(R (R Z5656 u29 29) u93 93),Z477,Z477⟩,⟨(R u23 Z1581 23),(R Z7647 u92 92),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R Z2781 u102 102),Z3868⟩,⟨⟨(R u86 Z920 86),Z5778,(R u86 Z920 86),(R u86 Z920 86)⟩,Z1959,Z2979,Z4701⟩,⟨⟨(R u86 Z1131 86),(R (R Z6970 u64 64) u128 128),(R u86 Z1131 86),(R u86 Z1131 86)⟩,(R u45 Z2300 45),(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5370 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2647,Z3712⟩,⟨⟨(R u43 Z528 43),Z5706,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1654,(R (R Z7686 u64 64) u128 128),Z1654,Z1654⟩,(R Z2835 u87 87),Z4070⟩,⟨⟨Z990,(R Z5828 u102 102),Z990,Z990⟩,Z2049,(R u43 Z3009 43),Z4939⟩,⟨⟨(R u23 Z1149 23),(R Z7109 u30 30),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u45 Z2332 45),Z3392,(R (R (R Z5127 u29 29) u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5135 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1154 23),(R Z7137 u30 30),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u45 Z2337 45),Z3417⟩,⟨⟨(R u65 Z237 65),Z5377,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1360,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1360,Z1360⟩,Z2652,Z3733⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5711 u29 29) u93 93),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2840,Z4116⟩,⟨⟨Z995,Z5872,Z995,Z995⟩,(R u8 Z2056 8),Z3054,Z4950⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5151 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z7229 u30 30),Z1201,Z1201⟩,(R u49 Z2505 49),Z3495⟩,⟨⟨(R u8 Z357 8),Z5588,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1418,(R Z7453 u30 30),Z1418,Z1418⟩,Z2680,Z3794⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5730 u29 29) u93 93) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R Z7782 u30 30),Z1781,Z1781⟩,Z2879,(R (R Z4470 u29 29) u93 93)⟩,⟨⟨Z1014,(R Z6796 u92 92),Z1014,Z1014⟩,(R (R Z2097 u72 72) u102 102),(R u109 Z3139 109),(R (R Z5006 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5171 u78 78) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1279 u29 29),(R (R Z7282 u64 64) u128 128),(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u49 Z2526 49),Z3614⟩,⟨⟨(R u1 Z420 1),Z5612,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1434,(R Z7595 u92 92),Z1434,Z1434⟩,Z2755,Z3847⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5748 u29 29) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1879,Z2958,(R (R Z4540 u29 29) u93 93)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z6874,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u108 (R u107 Z2269 107) 108),(R Z3207 u128 128),(R Z5031 u102 102)⟩⟩,⟨⟨⟨Z183,Z5342,Z183,Z183⟩,⟨Z1323,(R (R Z7333 u16 16) u92 92),Z1323,Z1323⟩,(R u49 Z2576 49),Z3672⟩,⟨⟨Z499,(R (R Z5661 u29 29) u93 93),Z499,Z499⟩,⟨(R u79 Z1617 79),(R Z7654 u30 30),(R u79 Z1617 79),(R u79 Z1617 79)⟩,(R u23 Z2802 23),Z3877⟩,⟨⟨Z933,Z5787,Z933,Z933⟩,Z1996,Z2988,(R Z4909 u78 78)⟩,⟨⟨(R u86 Z1136 86),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u86 Z1136 86),(R u86 Z1136 86)⟩,(R u45 Z2311 45),Z3324,(R Z5085 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1158 23),(R (R Z7162 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 Z2358 109),Z3436⟩,⟨⟨(R u8 Z258 8),(R Z5392 u102 102),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1382,Z7406,Z1382,Z1382⟩,Z2665,Z3760⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5715 u29 29) u93 93),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2852,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩,⟨⟨Z999,Z6719,Z999,Z999⟩,Z2061,(R Z3076 u44 44),Z4986⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5155 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1210 23),Z7246,(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u113 Z2509 113),Z3512⟩,⟨⟨(R u8 Z365 8),(R (R Z5599 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1422,(R (R Z7500 u64 64) u128 128),Z1422,Z1422⟩,(R u49 Z2688 49),Z3811⟩,⟨⟨(R u79 Z758 79),(R (R Z5735 u29 29) u93 93),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1837,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1837,Z1837⟩,(R Z2888 u128 128),(R (R Z4514 u29 29) u93 93)⟩,⟨⟨Z1021,Z6824,Z1021,Z1021⟩,(R u45 (R u43 Z2103 43) 45),(R Z3179 u64 64),(R (R Z5010 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z5182 u78 78),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R Z1302 u93 93),(R (R Z7297 u16 16) u92 92),(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u49 Z2530 49),Z3618⟩,⟨⟨(R (R Z455 u75 75) u105 105),Z5633,(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1558,(R (R Z7611 u64 64) u128 128),Z1558,Z1558⟩,(R Z2760 u22 22),Z3859⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5752 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u108 Z1883 108),Z2963,(R (R Z4552 u29 29) u93 93)⟩,⟨⟨(R u86 Z1124 86),Z6895,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R u108 (R u107 Z2273 107) 108),Z3211,Z5047⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5361,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1340,(R (R Z7344 u16 16) u30 30),Z1340,Z1340⟩,(R u113 Z2605 113),Z3679⟩,⟨⟨(R Z507 u78 78),Z5667,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2815,Z3881⟩,⟨⟨Z970,(R Z5792 u102 102),Z970,Z970⟩,Z2021,Z2993,(R (R Z4913 u78 78) u102 102)⟩,⟨⟨(R u86 Z1140 86),(R (R Z7036 u64 64) u128 128),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u109 Z2317 109),Z3335,(R (R (R Z5116 u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1162 23),(R Z7185 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3452⟩,⟨⟨Z300,Z5409,Z300,Z300⟩,⟨Z1397,(R (R Z7433 u64 64) u128 128),Z1397,Z1397⟩,Z2672,Z3764⟩,⟨⟨(R u108 Z609 108),(R (R Z5721 u29 29) u93 93),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1742,(R (R (R Z7765 u64 64) u92 92) u128 128),Z1742,Z1742⟩,(R Z2864 u64 64),(R Z4188 u78 78)⟩,⟨⟨Z1003,Z6736,Z1003,Z1003⟩,(R u8 Z2065 8),Z3105,Z4992⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5159 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1220 8),(R Z7252 u92 92),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u113 Z2515 113),Z3561⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5603 u29 29) u93 93),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1426,(R (R Z7511 u64 64) u128 128),Z1426,Z1426⟩,(R u113 Z2720 113),Z3818⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R Z5740 u29 29) u93 93),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨Z1853,(R (R Z7831 u64 64) u128 128),Z1853,Z1853⟩,Z2893,(R (R (R Z4524 u29 29) u93 93) u102 102)⟩,⟨⟨Z1031,(R Z6849 u30 30),Z1031,Z1031⟩,(R Z2177 u44 44),(R Z3183 u30 30),Z5014⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5186 u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1309,(R Z7308 u16 16),Z1309,Z1309⟩,(R u113 Z2551 113),Z3635⟩,⟨⟨Z471,(R (R Z5653 u29 29) u93 93),Z471,Z471⟩,⟨Z1572,(R (R Z7642 u64 64) u128 128),Z1572,Z1572⟩,(R u86 Z2773 86),Z3863⟩,⟨⟨(R Z905 u22 22),(R Z5766 u102 102),(R Z905 u22 22),(R Z905 u22 22)⟩,Z1953,Z2973,(R Z4589 u102 102)⟩,⟨⟨(R u86 Z1128 86),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u108 (R u107 Z2277 107) 108),(R Z3236 u64 64),Z5056⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5367 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1351,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1351,Z1351⟩,Z2639,Z3707⟩,⟨⟨(R u43 Z516 43),Z5700,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2821,Z3885⟩,⟨⟨(R Z985 u87 87),Z5816,(R Z985 u87 87),(R Z985 u87 87)⟩,(R (R Z2044 u99 99) u111 111),Z2997,(R Z4918 u78 78)⟩,⟨⟨(R u86 Z1145 86),(R Z7065 u16 16),(R u86 Z1145 86),(R u86 Z1145 86)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3372,(R Z5124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1166 23),(R Z7193 u30 30),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3458⟩,⟨⟨(R u79 Z341 79),Z5414,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R Z7444 u30 30) u92 92),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,Z2676,Z3771⟩,⟨⟨(R (R Z639 u15 15) u29 29),(R (R (R Z5726 u29 29) u93 93) u102 102),(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨Z1756,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1756,Z1756⟩,Z2869,(R (R Z4427 u29 29) u93 93)⟩,⟨⟨Z1007,(R Z6767 u16 16),Z1007,Z1007⟩,(R u8 Z2069 8),(R u45 Z3117 45),(R (R Z5002 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5165 u78 78) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1242 86),(R Z7260 u30 30),(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u113 Z2521 113),Z3579⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5607 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1430,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1430,Z1430⟩,Z2736,Z3829⟩,⟨⟨(R u79 Z813 79),(R (R Z5744 u29 29) u93 93),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R Z1862 u44 44),(R (R Z7850 u64 64) u128 128),(R Z1862 u44 44),(R Z1862 u44 44)⟩,(R (R Z2942 u105 105) u123 123),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨Z1038,(R (R Z6862 u64 64) u128 128),Z1038,Z1038⟩,(R u43 Z2222 43),Z3202,Z5019⟩⟩,⟨⟨⟨Z165,(R Z5190 u78 78),Z165,Z165⟩,⟨Z1316,(R (R Z7322 u16 16) u92 92),Z1316,Z1316⟩,(R u113 Z2556 113),Z3654⟩,⟨⟨Z478,(R (R Z5657 u29 29) u93 93),Z478,Z478⟩,⟨(R u23 Z1590 23),(R Z7650 u92 92),(R u23 Z1590 23),(R u23 Z1590 23)⟩,Z2787,Z3873⟩,⟨⟨(R u86 Z921 86),Z5779,(R u86 Z921 86),(R u86 Z921 86)⟩,Z1962,Z2983,Z4703⟩,⟨⟨(R u86 Z1132 86),(R Z6973 u30 30),(R u86 Z1132 86),(R u86 Z1132 86)⟩,(R u45 Z2301 45),(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z5079 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5371 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2648,Z3713⟩,⟨⟨(R u43 Z532 43),Z5707,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1659,(R (R Z7687 u64 64) u128 128),Z1659,Z1659⟩,(R Z2836 u87 87),Z4074⟩,⟨⟨Z991,(R Z5836 u102 102),Z991,Z991⟩,Z2050,(R u43 Z3011 43),Z4940⟩,⟨⟨(R u23 Z1150 23),Z7112,(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u45 Z2333 45),Z3394,(R Z5128 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5136 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1155 23),(R Z7139 u30 30),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u45 Z2338 45),Z3432⟩,⟨⟨(R u65 Z239 65),Z5378,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1362,Z1362⟩,Z2659,Z3756⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5712 u29 29) u93 93),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z7732 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2841,(R (R (R Z4145 u29 29) u78 78) u93 93)⟩,⟨⟨Z996,(R (R (R Z6597 u30 30) u64 64) u128 128),Z996,Z996⟩,(R u8 Z2058 8),Z3067,Z4979⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5152 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1206 23),Z7235,(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u113 Z2506 113),Z3496⟩,⟨⟨(R u8 Z359 8),Z5593,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1419,(R Z7459 u30 30),Z1419,Z1419⟩,Z2681,Z3799⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5731 u29 29) u93 93) u102 102),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1782 u102 102),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2882,(R (R Z4471 u29 29) u93 93)⟩,⟨⟨Z1016,Z6801,Z1016,Z1016⟩,(R (R Z2099 u72 72) u102 102),(R u109 Z3143 109),(R (R Z5007 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5175 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,(R (R Z7289 u64 64) u128 128),Z1283,Z1283⟩,(R u49 Z2527 49),Z3615⟩,⟨⟨(R u65 Z437 65),Z5614,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1435,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1435,Z1435⟩,(R Z2756 u22 22),Z3849⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5749 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u108 Z1880 108),Z2959,(R (R Z4544 u29 29) u93 93)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z6883 u64 64) u128 128),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u108 (R u107 Z2270 107) 108),(R Z3208 u128 128),(R Z5034 u102 102)⟩⟩,⟨⟨⟨Z187,Z5349,Z187,Z187⟩,⟨Z1327,(R Z7337 u16 16),Z1327,Z1327⟩,(R u49 Z2579 49),Z3674⟩,⟨⟨Z500,(R (R Z5662 u29 29) u93 93),Z500,Z500⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z7655 u30 30),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u23 Z2805 23),Z3878⟩,⟨⟨Z936,Z5788,Z936,Z936⟩,Z2017,Z2989,(R (R (R Z4910 u29 29) u78 78) u93 93)⟩,⟨⟨(R u86 Z1137 86),(R Z7003 u30 30),(R u86 Z1137 86),(R u86 Z1137 86)⟩,(R u45 Z2312 45),Z3325,(R Z5086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1159 23),(R (R Z7178 u16 16) u92 92),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 Z2361 109),Z3437⟩,⟨⟨(R u8 Z262 8),(R Z5393 u102 102),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1383,(R Z7424 u92 92),Z1383,Z1383⟩,Z2667,Z3761⟩,⟨⟨Z602,(R (R Z5716 u29 29) u93 93),Z602,Z602⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2853,(R Z4154 u78 78)⟩,⟨⟨Z1000,Z6726,Z1000,Z1000⟩,(R u8 Z2062 8),(R (R Z3077 u44 44) u64 64),Z4987⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5156 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R Z7247 u64 64) u128 128),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,(R u113 Z2511 113),Z3517⟩,⟨⟨(R u8 Z366 8),(R (R (R Z5600 u29 29) u93 93) u102 102),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1423,(R Z7502 u92 92),Z1423,Z1423⟩,(R u49 Z2694 49),Z3813⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R Z5736 u29 29) u93 93),(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨Z1847,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1847,Z1847⟩,(R Z2890 u128 128),(R (R Z4515 u29 29) u93 93)⟩,⟨⟨Z1022,(R (R Z6828 u64 64) u128 128),Z1022,Z1022⟩,Z2155,(R (R Z3180 u30 30) u64 64),(R (R Z5011 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5183 u78 78),Z141,Z141⟩,⟨(R Z1305 u93 93),(R (R Z7298 u16 16) u30 30),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u49 Z2532 49),Z3619⟩,⟨⟨Z459,Z5634,Z459,Z459⟩,⟨(R u86 Z1560 86),(R (R Z7622 u64 64) u128 128),(R u86 Z1560 86),(R u86 Z1560 86)⟩,(R u86 Z2764 86),Z3860⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5755,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z1892 45),Z2965,Z4568⟩,⟨⟨(R u86 Z1125 86),(R (R Z6900 u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u108 (R u107 Z2274 107) 108),(R Z3232 u64 64),Z5050⟩⟩,⟨⟨⟨Z191,Z5362,Z191,Z191⟩,⟨Z1341,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1341,Z1341⟩,(R u113 Z2614 113),Z3680⟩,⟨⟨(R Z508 u78 78),Z5669,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7663,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2816,Z3882⟩,⟨⟨Z971,Z5798,Z971,Z971⟩,Z2022,Z2994,(R Z4915 u78 78)⟩,⟨⟨(R u86 Z1142 86),(R Z7054 u16 16),(R u86 Z1142 86),(R u86 Z1142 86)⟩,(R u109 Z2325 109),Z3337,(R Z5117 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1163 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2435,Z3454⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z5410,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z7434 u92 92),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,Z2673,Z3765⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R (R Z5722 u29 29) u93 93),(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,⟨Z1749,(R (R (R Z7768 u64 64) u92 92) u128 128),Z1749,Z1749⟩,(R Z2865 u64 64),(R (R Z4272 u29 29) u93 93)⟩,⟨⟨Z1004,(R (R Z6747 u64 64) u128 128),Z1004,Z1004⟩,Z2066,(R u45 Z3108 45),Z4997⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5162 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),(R Z7255 u92 92),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2516 113),Z3570⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5604 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1427,(R Z7526 u92 92),Z1427,Z1427⟩,(R u113 Z2725 113),Z3823⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R Z5741 u29 29) u93 93),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨Z1856,(R (R Z7841 u64 64) u128 128),Z1856,Z1856⟩,(R u49 Z2902 49),(R (R Z4528 u29 29) u93 93)⟩,⟨⟨Z1034,(R Z6850 u30 30),Z1034,Z1034⟩,(R Z2178 u44 44),(R (R Z3184 u30 30) u64 64),Z5015⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5187 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1310,(R Z7317 u16 16),Z1310,Z1310⟩,(R u113 Z2552 113),Z3639⟩,⟨⟨Z472,(R (R Z5654 u29 29) u93 93),Z472,Z472⟩,⟨(R u23 Z1577 23),(R (R Z7643 u30 30) u92 92),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u86 Z2775 86),Z3864⟩,⟨⟨(R Z906 u22 22),Z5776,(R Z906 u22 22),(R Z906 u22 22)⟩,Z1955,Z2976,Z4603⟩,⟨⟨(R u86 Z1129 86),(R (R Z6945 u64 64) u128 128),(R u86 Z1129 86),(R u86 Z1129 86)⟩,(R u108 (R u107 Z2278 107) 108),Z3252,(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5368 u29 29) u93 93),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1352,(R (R Z7368 u16 16) u30 30),Z1352,Z1352⟩,Z2645,Z3708⟩,⟨⟨(R u43 Z521 43),Z5701,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7681 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2827,Z3886⟩,⟨⟨(R Z988 u87 87),(R Z5819 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R Z2047 u99 99) u111 111),Z2998,(R Z4919 u78 78)⟩,⟨⟨(R u86 Z1146 86),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u86 Z1146 86),(R u86 Z1146 86)⟩,(R u45 Z2330 45),Z3375,(R Z5125 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5148 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1167 23),Z7200,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3488⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5416,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1414,(R Z7448 u92 92),Z1414,Z1414⟩,Z2677,Z3773⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R (R Z5727 u29 29) u93 93) u102 102),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R Z1778 u102 102),(R Z7776 u30 30),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2872,(R (R Z4428 u29 29) u93 93)⟩,⟨⟨Z1008,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1008,Z1008⟩,Z2081,(R u45 Z3119 45),(R (R Z5003 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5166 u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1245,(R Z7263 u30 30),Z1245,Z1245⟩,Z2522,Z3581⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5608,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1431,(R (R Z7545 u64 64) u128 128),Z1431,Z1431⟩,Z2737,Z3830⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5745 u29 29) u93 93),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1863 u44 44),(R (R Z7852 u64 64) u128 128),(R Z1863 u44 44),(R Z1863 u44 44)⟩,Z2946,(R (R Z4536 u29 29) u93 93)⟩,⟨⟨(R Z1039 u92 92),Z6864,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2223 43),Z3203,Z5020⟩⟩,⟨⟨⟨Z175,(R Z5191 u78 78),Z175,Z175⟩,⟨Z1317,(R Z7329 u16 16),Z1317,Z1317⟩,(R u113 Z2557 113),Z3656⟩,⟨⟨Z480,(R (R Z5658 u29 29) u93 93),Z480,Z480⟩,⟨(R u79 Z1604 79),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u79 Z1604 79),(R u79 Z1604 79)⟩,(R u23 Z2794 23),Z3874⟩,⟨⟨(R u86 Z922 86),Z5780,(R u86 Z922 86),(R u86 Z922 86)⟩,Z1965,Z2984,Z4729⟩,⟨⟨(R u86 Z1133 86),Z6976,(R u86 Z1133 86),(R u86 Z1133 86)⟩,(R u45 Z2307 45),(R (R Z3263 u111 111) u123 123),(R (R Z5080 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5372 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1356 u92 92),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2649,Z3715⟩,⟨⟨Z565,(R (R Z5708 u29 29) u93 93),Z565,Z565⟩,⟨Z1665,(R Z7695 u92 92),Z1665,Z1665⟩,(R Z2837 u87 87),(R (R Z4078 u29 29) u93 93)⟩,⟨⟨Z992,(R Z5837 u102 102),Z992,Z992⟩,Z2051,(R u43 Z3016 43),(R (R Z4941 u29 29) u93 93)⟩,⟨⟨(R u23 Z1151 23),(R (R Z7117 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u45 Z2334 45),Z3395,(R Z5129 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21168 ok21168)
