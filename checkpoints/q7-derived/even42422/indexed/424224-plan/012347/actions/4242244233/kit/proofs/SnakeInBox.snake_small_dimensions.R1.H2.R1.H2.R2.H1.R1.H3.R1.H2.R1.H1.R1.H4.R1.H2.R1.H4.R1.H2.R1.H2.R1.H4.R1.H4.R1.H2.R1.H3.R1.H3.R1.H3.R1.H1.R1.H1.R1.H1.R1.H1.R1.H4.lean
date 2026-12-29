import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26710 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 42810398) (lf 3589) (lf 3589)) (node (lf 31587130027) (lf 21237878814) (lf 31587130027) (lf 31587130027)) (node (lf 5984022775292528652) (lf 14526160865322) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 8953355324476590)) (node (node (lf 27017941637) (lf 21244165136) (lf 27017941637) (lf 27017941637)) (node (lf 15717393957) (lf 27405621288) (lf 15717393957) (lf 15717393957)) (node (lf 8600133718083732) (lf 16797534316612) (lf 8600133718083732) (lf 8600133718083732)) (lf 33355323)) (node (node (lf 10884489741) (lf 33864349726) (lf 10884489741) (lf 10884489741)) (node (lf 8740173365) (lf 16520107300936) (lf 8740173365) (lf 8740173365)) (node (lf 32815693) (lf 17614509198372) (lf 32815693) (lf 32815693)) (lf 206101)) (node (node (lf 10069198377858070) (lf 47771702) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 102083) (lf 15347299144724) (lf 102083) (lf 102083)) (node (lf 62770855) (lf 14318905096240) (lf 62770855) (lf 62770855)) (lf 211277))) (node (node (node (lf 83595) (lf 52512328) (lf 83595) (lf 83595)) (node (lf 14911036971) (lf 7471477617092638) (lf 14911036971) (lf 14911036971)) (node (lf 62759631) (lf 25523158064) (lf 62759631) (lf 62759631)) (lf 30729779)) (node (node (lf 104075) (lf 34129116176) (lf 104075) (lf 104075)) (node (lf 64322229) (lf 14042977572916) (lf 64322229) (lf 64322229)) (node (lf 126675) (lf 5851894024521736) (lf 126675) (lf 126675)) (lf 66448093)) (node (node (lf 7400970914441363) (lf 66649128) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8740697655) (lf 14522125405192) (lf 8740697655) (lf 8740697655)) (node (lf 58981) (lf 17617730436132) (lf 58981) (lf 58981)) (lf 202023)) (node (node (lf 20003) (lf 28504533056) (lf 20003) (lf 20003)) (node (lf 101959) (lf 14522132745252) (lf 101959) (lf 101959)) (node (lf 32273452232) (lf 17617734106162) (lf 32273452232) (lf 32273452232)) (lf 212315))) (node (node (node (lf 39129733) (lf 66160252) (lf 39129733) (lf 39129733)) (node (lf 32128196263) (lf 17475986551838) (lf 32128196263) (lf 32128196263)) (node (lf 11828556983210000) (lf 14525357653042) (lf 11828556983210000) (lf 11828556983210000)) (lf 34021435093)) (node (node (lf 27560057477) (lf 39895064) (lf 27560057477) (lf 27560057477)) (node (lf 50163379) (lf 27425566796) (lf 50163379) (lf 50163379)) (node (lf 31765065) (lf 6697968228399112) (lf 31765065) (lf 31765065)) (lf 34291441343)) (node (node (lf 7471476828873860) (lf 24473267246) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8470158879) (lf 16385201724424) (lf 8470158879) (lf 8470158879)) (node (lf 124611) (lf 6626916315456550) (lf 124611) (lf 124611)) (lf 202035)) (node (node (lf 15691169481860) (lf 53526604) (lf 15691169481860) (lf 15691169481860)) (node (lf 5912387943877872648) (lf 16385209064484) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66442925) (lf 8601367288536124) (lf 66442925) (lf 66442925)) (lf 205711))) (node (node (node (lf 85639) (lf 23396675630) (lf 85639) (lf 85639)) (node (lf 5514450355327091730) (lf 12530312829992) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 109267) (lf 15972898492476) (lf 109267) (lf 109267)) (lf 66973427)) (node (node (lf 45956747) (lf 20432601112) (lf 45956747) (lf 45956747)) (node (lf 50686617) (lf 12531119189044) (lf 50686617) (lf 50686617)) (node (lf 113307) (lf 6626089265810452) (lf 113307) (lf 113307)) (lf 34560139456)) (node (node (lf 48049799) (lf 27427641396) (lf 48049799) (lf 48049799)) (node (lf 17480567057566) (lf 14525347691532) (lf 17480567057566) (lf 17480567057566)) (node (lf 117413) (lf 12942094393386) (lf 117413) (lf 117413)) (lf 205117)) (node (node (lf 5513169417) (lf 122976) (lf 5513169417) (lf 5513169417)) (node (lf 7614145052117128) (lf 15352404156454) (lf 7614145052117128) (lf 7614145052117128)) (lf 17074802223) (lf 213919)))) (node (node (node (node (lf 9735) (lf 88227) (lf 9735) (lf 9735)) (node (lf 16103756350602) (lf 23126929438) (lf 16103756350602) (lf 16103756350602)) (node (lf 28105345677) (lf 15971283161130) (lf 28105345677) (lf 28105345677)) (lf 8953285932850350)) (node (node (lf 13764332424324) (lf 24196966416) (lf 13764332424324) (lf 13764332424324)) (node (lf 15719492117) (lf 62963752) (lf 15719492117) (lf 15719492117)) (node (lf 42567) (lf 34418303056) (lf 42567) (lf 42567)) (lf 66975475)) (node (node (lf 21258769) (lf 47212584) (lf 21258769) (lf 21258769)) (node (lf 21723960603700) (lf 14183617829964) (lf 21723960603700) (lf 21723960603700)) (node (lf 33880910028) (lf 14315683864612) (lf 33880910028) (lf 33880910028)) (lf 215327)) (node (node (lf 15281266963606) (lf 52465722) (lf 15281266963606) (lf 15281266963606)) (node (lf 5840188786643076100) (lf 14525081352212) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 119401) (lf 34409577520) (lf 119401) (lf 119401)) (lf 215375))) (node (node (node (lf 6836920372497540) (lf 54085198) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8468059687) (lf 8878852511131678) (lf 8468059687) (lf 8468059687)) (node (lf 107089) (lf 29981968432) (lf 107089) (lf 107089)) (lf 65924851)) (node (node (lf 18418970661892) (lf 21246262296) (lf 18418970661892) (lf 18418970661892)) (node (lf 25414683285) (lf 24204341300) (lf 25414683285) (lf 25414683285)) (node (lf 114327) (lf 17614233421832) (lf 114327) (lf 114327)) (lf 130687)) (node (node (lf 9716666117399556) (lf 88122) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8740695599) (lf 28355616776) (lf 8740695599) (lf 8740695599)) (node (lf 6381115388755739682) (lf 17624978221092) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 197931)) (node (node (lf 85667) (lf 33873262656) (lf 85667) (lf 85667)) (node (lf 52792967) (lf 29973569572) (lf 52792967) (lf 52792967)) (node (lf 122603) (lf 7331431348993084) (lf 122603) (lf 122603)) (lf 215393))) (node (node (node (lf 43326085) (lf 21918938142) (lf 43326085) (lf 43326085)) (node (lf 8737021481) (lf 14040011151390) (lf 8737021481) (lf 8737021481)) (node (lf 32401366673) (lf 15971285258290) (lf 32401366673) (lf 32401366673)) (lf 34021419701)) (node (node (lf 14041896524426) (lf 34131213336) (lf 14041896524426) (lf 14041896524426)) (node (lf 50163367) (lf 34136456312) (lf 50163367) (lf 50163367)) (node (lf 56988313) (lf 17617454659592) (lf 56988313) (lf 56988313)) (lf 9024756338244798)) (node (node (lf 8139287) (lf 27426068526) (lf 8139287) (lf 8139287)) (node (lf 25954184879) (lf 34418266120) (lf 25954184879) (lf 25954184879)) (node (lf 30724709) (lf 6697972254930982) (lf 30724709) (lf 30724709)) (lf 210231)) (node (node (lf 5298136284355380230) (lf 34144844876) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 27030030985) (lf 14522670142502) (lf 27030030985) (lf 27030030985)) (node (lf 66446029) (lf 17623374417982) (lf 66446029) (lf 66446029)) (lf 203659))) (node (node (node (lf 5509489161) (lf 14180414168116) (lf 5509489161) (lf 5509489161)) (node (lf 24609384083) (lf 13768073439272) (lf 24609384083) (lf 24609384083)) (node (lf 109141) (lf 34415147068) (lf 109141) (lf 109141)) (lf 64868023)) (node (node (lf 54353567) (lf 23395327006) (lf 54353567) (lf 54353567)) (node (lf 50424984) (lf 14592713467956) (lf 50424984) (lf 50424984)) (node (lf 128723) (lf 8597238751192084) (lf 128723) (lf 128723)) (lf 207763)) (node (node (lf 40185493) (lf 63006772) (lf 40185493) (lf 40185493)) (node (lf 98881) (lf 15352397340684) (lf 98881) (lf 98881)) (node (lf 118375) (lf 6697972791801898) (lf 118375) (lf 118375)) (lf 211265)) (node (node (lf 14103629321) (lf 123000) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701662856) (lf 16385209588774) (lf 8177645701662856) (lf 8177645701662856)) (lf 12886153764576302) (lf 210303)))) (node (node (node (node (lf 75397) (lf 47269428) (lf 75397) (lf 75397)) (node (lf 45438605) (lf 11978420542494) (lf 45438605) (lf 45438605)) (node (lf 7754883078391948) (lf 16795916888106) (lf 7754883078391948) (lf 7754883078391948)) (lf 34557255401)) (node (node (lf 11278859) (lf 26881331216) (lf 11278859) (lf 11278859)) (node (lf 47539877) (lf 12392904812590) (lf 47539877) (lf 47539877)) (node (lf 60951) (lf 34420670056) (lf 60951) (lf 60951)) (lf 26130210416700)) (node (node (lf 28089588361) (lf 52465704) (lf 28089588361) (lf 28089588361)) (node (lf 34007775925) (lf 28485664852) (lf 34007775925) (lf 34007775925)) (node (lf 65119) (lf 6697284791723044) (lf 65119) (lf 65119)) (lf 198949)) (node (node (lf 17055249) (lf 49210) (lf 17055249) (lf 17055249)) (node (lf 30791799493) (lf 15350788818964) (lf 30791799493) (lf 30791799493)) (node (lf 12674634408824872) (lf 34414305328) (lf 12674634408824872) (lf 12674634408824872)) (lf 211285))) (node (node (node (lf 18092549) (lf 83552) (lf 18092549) (lf 18092549)) (node (lf 10633247847374378) (lf 16517143489566) (lf 10633247847374378) (lf 10633247847374378)) (node (lf 13040393801) (lf 31197024304) (lf 13040393801) (lf 13040393801)) (lf 125557)) (node (node (lf 18427023725572) (lf 24199063576) (lf 18427023725572) (lf 18427023725572)) (node (lf 93751) (lf 27693980730) (lf 93751) (lf 93751)) (node (lf 8670640303869078) (lf 8174200038640648) (lf 8670640303869078) (lf 8670640303869078)) (lf 13449173914926142)) (node (node (lf 28635900563) (lf 54089806) (lf 28635900563) (lf 28635900563)) (node (lf 17062723119) (lf 15349711927304) (lf 17062723119) (lf 17062723119)) (node (lf 117443) (lf 17615046595622) (lf 117443) (lf 117443)) (lf 207147)) (node (node (lf 10277415441155076) (lf 28506630216) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 102985) (lf 14525353983012) (lf 102985) (lf 102985)) (node (lf 65920747) (lf 17617736727612) (lf 65920747) (lf 65920747)) (lf 221537))) (node (node (node (lf 51726981) (lf 24204363316) (lf 51726981) (lf 51726981)) (node (lf 10700453750263824) (lf 14589766969374) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 32401363601) (lf 34418287666) (lf 32401363601) (lf 32401363601)) (lf 16868812368052)) (node (node (lf 45949579) (lf 23125344280) (lf 45949579) (lf 45949579)) (node (lf 64843431) (lf 23385371694) (lf 64843431) (lf 64843431)) (node (lf 42571) (lf 17616113525772) (lf 42571) (lf 42571)) (lf 34560932545)) (node (node (lf 40185491) (lf 63003694) (lf 40185491) (lf 40185491)) (node (lf 34276212399) (lf 15346760174604) (lf 34276212399) (lf 34276212399)) (node (lf 30722597) (lf 8175853332626470) (lf 30722597) (lf 30722597)) (lf 220471)) (node (node (lf 31052357287) (lf 54063182) (lf 31052357287) (lf 31052357287)) (node (lf 28104297097) (lf 15348377609254) (lf 28104297097) (lf 28104297097)) (node (lf 66439853) (lf 17624989755472) (lf 66439853) (lf 66439853)) (lf 215971))) (node (node (node (lf 4758337232222555140) (lf 24470417462) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8527149196461202) (lf 24452820008) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 6128983214411523092) (lf 15971288404030) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 25854794590296)) (node (node (lf 14179607584902) (lf 25811255326) (lf 14179607584902) (lf 14179607584902)) (node (lf 8471737883) (lf 24452822070) (lf 8471737883) (lf 8471737883)) (node (lf 128667) (lf 17617457805332) (lf 128667) (lf 128667)) (lf 206089)) (node (node (lf 56963721) (lf 47739958) (lf 56963721) (lf 56963721)) (node (lf 17070641) (lf 16385202773004) (lf 17070641) (lf 17070641)) (node (lf 27577895) (lf 8175853869497386) (lf 27577895) (lf 27577895)) (lf 220481)) (node (node (lf 14105727497) (lf 66649208) (lf 14105727497) (lf 14105727497)) (node (lf 54368971) (lf 34418281510) (lf 54368971) (lf 54368971)) (lf 32409243343) (lf 217471)))) (node (node (node (node (lf 75399) (lf 83514) (lf 75399) (lf 75399)) (node (lf 12942525941900) (lf 8948808938970142) (lf 12942525941900) (lf 12942525941900)) (node (lf 11758050666648646) (lf 28366627888) (lf 11758050666648646) (lf 11758050666648646)) (lf 63296209)) (node (node (lf 40704651) (lf 37797904) (lf 40704651) (lf 40704651)) (node (lf 32930883237) (lf 23399034926) (lf 32930883237) (lf 32930883237)) (node (lf 111303) (lf 34423809652) (lf 111303) (lf 111303)) (lf 66451189)) (node (node (lf 40708755) (lf 49192) (lf 40708755) (lf 40708755)) (node (lf 33873296052) (lf 14519709476872) (lf 33873296052) (lf 33873296052)) (node (lf 114335) (lf 7331290688813092) (lf 114335) (lf 114335)) (lf 207141)) (node (node (lf 25440785) (lf 66649146) (lf 25440785) (lf 25440785)) (node (lf 8036632798268098) (lf 16383594257428) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16524007557320) (lf 8175717504284722) (lf 16524007557320) (lf 16524007557320)) (lf 218453))) (node (node (node (lf 9710085) (lf 123075) (lf 9710085) (lf 9710085)) (node (lf 32123999911) (lf 13215362741278) (lf 32123999911) (lf 32123999911)) (node (lf 10891858449) (lf 67151408) (lf 10891858449) (lf 10891858449)) (lf 16271067733)) (node (node (lf 27560057483) (lf 26883428376) (lf 27560057483) (lf 27560057483)) (node (lf 10911423350197270) (lf 26888683592) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 23374361) (lf 13074970468360) (lf 23374361) (lf 23374361)) (lf 34560931519)) (node (node (lf 28635900549) (lf 88184) (lf 28635900549) (lf 28635900549)) (node (lf 17062196791) (lf 15352396292104) (lf 17062196791) (lf 17062196791)) (node (lf 118467) (lf 14315952300070) (lf 118467) (lf 118467)) (lf 201009)) (node (node (lf 24338844293) (lf 33875359816) (lf 24338844293) (lf 24338844293)) (node (lf 14112033289) (lf 15352403632164) (lf 14112033289) (lf 14112033289)) (node (lf 66446059) (lf 8177093236006972) (lf 66446059) (lf 66446059)) (lf 202089))) (node (node (node (lf 70279) (lf 45172320) (lf 70279) (lf 70279)) (node (lf 10700453750263824) (lf 17338547093534) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 16520780026000) (lf 15350799304764) (lf 16520780026000) (lf 16520780026000)) (lf 33354359)) (node (node (lf 54338183) (lf 8878439388961816) (lf 54338183) (lf 54338183)) (node (lf 8668436843023510) (lf 8950048037044270) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114397) (lf 6625951826855956) (lf 114397) (lf 114397)) (lf 17695063007424)) (node (node (lf 41758355) (lf 24474840116) (lf 41758355) (lf 41758355)) (node (lf 34275683999) (lf 29967278092) (lf 34275683999) (lf 34275683999)) (node (lf 61196997) (lf 8599302751428646) (lf 61196997) (lf 61196997)) (lf 219451)) (node (node (lf 15828877395078) (lf 63023188) (lf 15828877395078) (lf 15828877395078)) (node (lf 31329723081) (lf 14526159816742) (lf 31329723081) (lf 31329723081)) (lf 17349581850796) (lf 199555))) (node (node (node (lf 20573393543) (lf 33865660474) (lf 20573393543) (lf 20573393543)) (node (lf 8201201189) (lf 34124362792) (lf 8201201189) (lf 8201201189)) (node (lf 8600134121530564) (lf 16797532743742) (lf 8600134121530564) (lf 8600134121530564)) (lf 33356411)) (node (node (lf 6581131785) (lf 28495620126) (lf 6581131785) (lf 6581131785)) (node (lf 8471209515) (lf 17479207796790) (lf 8471209515) (lf 8471209515)) (node (lf 25475661) (lf 6626091413294116) (lf 25475661) (lf 25475661)) (lf 204045)) (node (node (lf 41760403) (lf 27696602166) (lf 41760403) (lf 41760403)) (node (lf 67470013) (lf 34418268172) (lf 67470013) (lf 67470013)) (node (lf 64869095) (lf 13080607614000) (lf 64869095) (lf 64869095)) (lf 209221)) (node (node (lf 10492234943714850) (lf 21221625886) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 105037) (lf 14525087119402) (lf 105037) (lf 105037)) (lf 34288293551) (lf 51191824))))) (node (node (node (node (node (lf 5637) (lf 51199006) (lf 5637) (lf 5637)) (node (lf 16103756617378) (lf 17338547064862) (lf 16103756617378) (lf 16103756617378)) (node (lf 11687544482993164) (lf 15350794586154) (lf 11687544482993164) (lf 11687544482993164)) (lf 8460704723606702)) (node (node (lf 27017945737) (lf 37769232) (lf 27017945737) (lf 27017945737)) (node (lf 15717393941) (lf 27674057768) (lf 15717393941) (lf 15717393941)) (node (lf 45639) (lf 34418296900) (lf 45639) (lf 45639)) (lf 66976507)) (node (node (lf 12853769) (lf 34132786206) (lf 12853769) (lf 12853769)) (node (lf 16794286651) (lf 14183080959048) (lf 16794286651) (lf 16794286651)) (node (lf 58043085) (lf 17615046071332) (lf 58043085) (lf 58043085)) (lf 214297)) (node (node (lf 41760407) (lf 33870641206) (lf 41760407) (lf 41760407)) (node (lf 104131) (lf 28358762516) (lf 104131) (lf 104131)) (node (lf 64868007) (lf 15968178829360) (lf 64868007) (lf 64868007)) (lf 212301))) (node (node (node (lf 99979) (lf 52528712) (lf 99979) (lf 99979)) (node (lf 8468586023) (lf 12390737405982) (lf 8468586023) (lf 8468586023)) (node (lf 54367943) (lf 28369779760) (lf 54367943) (lf 54367943)) (lf 64875251)) (node (node (lf 44906123) (lf 16520092620816) (lf 44906123) (lf 44906123)) (node (lf 47532693) (lf 14592733390900) (lf 47532693) (lf 47532693)) (node (lf 108183) (lf 11288260397064) (lf 108183) (lf 108183)) (lf 66448061)) (node (node (lf 76309) (lf 45701166) (lf 76309) (lf 76309)) (node (lf 8740697647) (lf 15346759126024) (lf 8740697647) (lf 8740697647)) (node (lf 51779) (lf 8177090014781476) (lf 51779) (lf 51779)) (lf 204071)) (node (node (lf 22051) (lf 50380864) (lf 22051) (lf 22051)) (node (lf 20746823) (lf 15346766466084) (lf 20746823) (lf 20746823)) (node (lf 32273451208) (lf 8599304362041394) (lf 32273451208) (lf 32273451208)) (lf 207763))) (node (node (node (lf 43324037) (lf 66668158) (lf 43324037) (lf 43324037)) (node (lf 62742183) (lf 8950045889560606) (lf 62742183) (lf 62742183)) (node (lf 28105874121) (lf 15349991373874) (lf 28105874121) (lf 28105874121)) (lf 34021435061)) (node (node (lf 11839114384516) (lf 62992408) (lf 11839114384516) (lf 11839114384516)) (node (lf 48064167) (lf 32266344526) (lf 48064167) (lf 48064167)) (node (lf 31765017) (lf 6909074462504968) (lf 31765017) (lf 31765017)) (lf 34290392767)) (node (node (lf 14592727393412) (lf 45642798) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062194735) (lf 16795907975176) (lf 17062194735) (lf 17062194735)) (node (lf 124579) (lf 6697285060158502) (lf 124579) (lf 124579)) (lf 205107)) (node (node (lf 15692243223684) (lf 63019084) (lf 15692243223684) (lf 15692243223684)) (node (lf 5912387943877871624) (lf 16795915315236) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61708973) (lf 17624179203132) (lf 61708973) (lf 61708973)) (lf 209263))) (node (node (node (lf 43855495) (lf 12531146714164) (lf 43855495) (lf 43855495)) (node (lf 5516420955310679586) (lf 23369112616) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108227) (lf 16383604743228) (lf 108227) (lf 108227)) (lf 64874167)) (node (node (lf 54345355) (lf 17486999256088) (lf 54345355) (lf 54345355)) (node (lf 50425012) (lf 12531129150516) (lf 50425012) (lf 50425012)) (node (lf 128735) (lf 17615041877012) (lf 128735) (lf 128735)) (lf 203659)) (node (node (lf 78361) (lf 27696077876) (lf 78361) (lf 78361)) (node (lf 17480567053470) (lf 15349981412364) (lf 17480567053470) (lf 17480567053470)) (node (lf 64342725) (lf 34404327466) (lf 64342725) (lf 64342725)) (lf 207165)) (node (node (lf 14103629349) (lf 61536) (lf 14103629349) (lf 14103629349)) (node (lf 8177095005538440) (lf 15971282112550) (lf 8177095005538440) (lf 8177095005538440)) (lf 17074789935) (lf 215421)))) (node (node (node (node (lf 4650039322884967428) (lf 100012) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 23264578189) (lf 6415534129699870) (lf 23264578189) (lf 23264578189)) (node (lf 54893197) (lf 15972893773866) (lf 54893197) (lf 54893197)) (lf 63299305)) (node (node (lf 13764334260870) (lf 24465402896) (lf 13764334260870) (lf 13764334260870)) (node (lf 15717386773) (lf 33855422504) (lf 15717386773) (lf 15717386773)) (node (lf 48711) (lf 16386429344872) (lf 48711) (lf 48711)) (lf 66975467)) (node (node (lf 38083209) (lf 47737896) (lf 38083209) (lf 38083209)) (node (lf 21732013667380) (lf 16520376785996) (lf 21732013667380) (lf 21732013667380)) (node (lf 114271) (lf 15964957597732) (lf 114271) (lf 114271)) (lf 217375)) (node (node (lf 8139281) (lf 53516346) (lf 8139281) (lf 8139281)) (node (lf 5840189336398889988) (lf 14525349788692) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267907625) (lf 15969252575280) (lf 16267907625) (lf 16267907625)) (lf 216399))) (node (node (node (lf 68101) (lf 54101582) (lf 68101) (lf 68101)) (node (lf 14910510631) (lf 12528166399006) (lf 14910510631) (lf 14910510631)) (node (lf 10892384841) (lf 28374507568) (lf 10892384841) (lf 10892384841)) (lf 64874163)) (node (node (lf 9434636550935556) (lf 39866392) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32932981397) (lf 17478951435316) (lf 32932981397) (lf 32932981397)) (node (lf 126663) (lf 11425699351560) (lf 126663) (lf 126663)) (lf 17076903487)) (node (node (lf 9716666118187524) (lf 50419776) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8740695583) (lf 29966229512) (lf 8740695583) (lf 8740695583)) (node (lf 118501) (lf 6274522836128806) (lf 118501) (lf 118501)) (lf 199979)) (node (node (lf 87715) (lf 34141699136) (lf 87715) (lf 87715)) (node (lf 60661447) (lf 14523743364132) (lf 60661447) (lf 60661447)) (node (lf 128747) (lf 8175856285416508) (lf 128747) (lf 128747)) (lf 217441))) (node (node (node (lf 51714693) (lf 17339227109406) (lf 51714693) (lf 51714693)) (node (lf 6589010449) (lf 8880501778585630) (lf 6589010449) (lf 6589010449)) (node (lf 32401365705) (lf 16383602121778) (lf 32401365705) (lf 32401365705)) (lf 17350255036628)) (node (node (lf 14041895736452) (lf 23125324824) (lf 14041895736452) (lf 14041895736452)) (node (lf 50163351) (lf 12530313882670) (lf 50163351) (lf 50163351)) (node (lf 47691) (lf 17617723096072) (lf 47691) (lf 47691)) (lf 9024755801373886)) (node (node (lf 6565383) (lf 27694505006) (lf 6565383) (lf 6565383)) (node (lf 25954184863) (lf 14519710525452) (lf 25954184863) (lf 25954184863)) (node (lf 27576901) (lf 7331290957248550) (lf 27576901) (lf 27576901)) (lf 213303)) (node (node (lf 5299825684777029154) (lf 28508203086) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31325523593) (lf 15347303863334) (lf 31325523593) (lf 31325523593)) (node (lf 66445997) (lf 17624179727422) (lf 66445997) (lf 66445997)) (lf 211321))) (node (node (node (lf 9808650761) (lf 24201982004) (lf 9808650761) (lf 9808650761)) (node (lf 32662972051) (lf 14592710305832) (lf 32662972051) (lf 32662972051)) (node (lf 15725791765) (lf 34418292796) (lf 15725791765) (lf 15725791765)) (lf 17487962426550)) (node (node (lf 14177456428166) (lf 24200636446) (lf 14177456428166) (lf 14177456428166)) (node (lf 50423960) (lf 24190697524) (lf 50423960) (lf 50423960)) (node (lf 108187) (lf 17616115622932) (lf 108187) (lf 108187)) (lf 209815)) (node (node (lf 40185481) (lf 47247412) (lf 40185481) (lf 40185481)) (node (lf 8740698673) (lf 15971275296780) (lf 8740698673) (lf 8740698673)) (node (lf 29151847) (lf 7331291494119466) (lf 29151847) (lf 29151847)) (lf 213313)) (node (node (lf 6587435529) (lf 66183292) (lf 6587435529) (lf 6587435529)) (node (lf 104011) (lf 16795915839526) (lf 104011) (lf 104011)) (lf 34288819947) (lf 211867)))) (node (node (node (node (lf 83589) (lf 51210292) (lf 83589) (lf 83589)) (node (lf 49633957) (lf 16516069743646) (lf 49633957) (lf 49633957)) (node (lf 106063) (lf 16797527500842) (lf 106063) (lf 106063)) (lf 32409244369)) (node (node (lf 11286027) (lf 27418204176) (lf 11286027) (lf 11286027)) (node (lf 47539861) (lf 12530343767086) (lf 47539861) (lf 47539861)) (node (lf 6165082517612825622) (lf 16799551514734) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 13378667733366844)) (node (node (lf 27955370120) (lf 53516328) (lf 27955370120) (lf 27955370120)) (node (lf 34007775917) (lf 62976096) (lf 34007775917) (lf 34007775917)) (node (lf 48671) (lf 8597240898675748) (lf 48671) (lf 48671)) (lf 199973)) (node (node (lf 25443857) (lf 122938) (lf 25443857) (lf 25443857)) (node (lf 28641168005) (lf 14527765717012) (lf 28641168005) (lf 28641168005)) (node (lf 12674634408300584) (lf 34420609072) (lf 12674634408300584) (lf 12674634408300584)) (lf 212309))) (node (node (node (lf 5511685) (lf 49219) (lf 5511685) (lf 5511685)) (node (lf 10633247847374374) (lf 12528182651934) (lf 10633247847374374) (lf 10633247847374374)) (node (lf 10892382737) (lf 32002333744) (lf 10892382737) (lf 10892382737)) (lf 16271074901)) (node (node (lf 18427024513540) (lf 24467500056) (lf 18427024513540) (lf 18427024513540)) (node (lf 8470160935) (lf 28499290170) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 8596412506852360) (lf 25473621) (lf 25473621)) (lf 13449173378055230)) (node (node (lf 24333593221) (lf 55662676) (lf 24333593221) (lf 24333593221)) (node (lf 17062723103) (lf 14525346642952) (lf 17062723103) (lf 17062723103)) (node (lf 117411) (lf 12254360133670) (lf 117411) (lf 117411)) (lf 208171)) (node (node (lf 10280715587439138) (lf 52478024) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 10890808901) (lf 15349987703844) (lf 10890808901) (lf 10890808901)) (node (lf 62772939) (lf 7331843665856572) (lf 62772939) (lf 62772939)) (lf 202083))) (node (node (node (lf 6907426824589445) (lf 24472798774) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 20899323730984) (lf 8881051534403614) (lf 20899323730984) (lf 20899323730984)) (node (lf 16520780028104) (lf 14525360274492) (lf 16520780028104) (lf 16520780028104)) (lf 8883330578753716)) (node (node (lf 54338187) (lf 23125356568) (lf 54338187) (lf 54338187)) (node (lf 25683650199) (lf 17340694557742) (lf 25683650199) (lf 25683650199)) (node (lf 42523) (lf 7331287467587596) (lf 42523) (lf 42523)) (lf 34560926401)) (node (node (lf 41759383) (lf 45674542) (lf 41759383) (lf 41759383)) (node (lf 34276212383) (lf 14522663326732) (lf 34276212383) (lf 34276212383)) (node (lf 26511909) (lf 8386959566732326) (lf 26511909) (lf 26511909)) (lf 210235)) (node (node (lf 31050256007) (lf 33876932686) (lf 31050256007) (lf 31050256007)) (node (lf 31329718981) (lf 14525086070822) (lf 31329718981) (lf 31329718981)) (node (lf 60136109) (lf 17624996046952) (lf 60136109) (lf 60136109)) (lf 217465))) (node (node (node (lf 4758337233296296964) (lf 27423184954) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16654319568018) (lf 17479207775272) (lf 16654319568018) (lf 16654319568018)) (node (lf 32940337861) (lf 15972899016766) (lf 32940337861) (lf 32940337861)) (lf 25854794584152)) (node (node (lf 14179607581830) (lf 26885001246) (lf 14179607581830) (lf 14179607581830)) (node (lf 8202774059) (lf 17479207777334) (lf 8202774059) (lf 8202774059)) (node (lf 8811378329097370) (lf 17617726241812) (lf 8811378329097370) (lf 8811378329097370)) (lf 198925)) (node (node (lf 14863981684872) (lf 25817546806) (lf 14863981684872) (lf 14863981684872)) (node (lf 21998972991536) (lf 16795909023756) (lf 21998972991536) (lf 21998972991536)) (node (lf 29150791) (lf 17617732009002) (lf 29150791) (lf 29150791)) (lf 222127)) (node (node (lf 10421727417093128) (lf 34157427836) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 53843595) (lf 28364529706) (lf 53843595) (lf 53843595)) (lf 34288819919) (lf 219519)))) (node (node (node (node (lf 83591) (lf 99898) (lf 83591) (lf 83591)) (node (lf 89647) (lf 6415946446563358) (lf 89647) (lf 89647)) (node (lf 11759152057589322) (lf 29977240624) (lf 11759152057589322) (lf 11759152057589322)) (lf 67494609)) (node (node (lf 44898955) (lf 62988304) (lf 44898955) (lf 44898955)) (node (lf 32930883221) (lf 12531149073460) (lf 32930883221) (lf 32930883221)) (node (lf 126681) (lf 34423815796) (lf 126681) (lf 126681)) (lf 66451133)) (node (node (lf 47000211) (lf 122920) (lf 47000211) (lf 47000211)) (node (lf 33873296044) (lf 15344343197704) (lf 33873296044) (lf 33873296044)) (node (lf 12391577405141072) (lf 8175715625236516) (lf 12391577405141072) (lf 12391577405141072)) (lf 208165)) (node (node (lf 25461273) (lf 26893914176) (lf 25461273) (lf 25461273)) (node (lf 8036082504795268) (lf 16795911120916) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 32273452260) (lf 8597929972496434) (lf 32273452260) (lf 32273452260)) (lf 214359))) (node (node (node (lf 18098693) (lf 83576) (lf 18098693) (lf 18098693)) (node (lf 50159275) (lf 14039999607838) (lf 50159275) (lf 50159275)) (node (lf 13040392721) (lf 67223088) (lf 13040392721) (lf 13040392721)) (lf 16271059509)) (node (node (lf 23257750149) (lf 27420301336) (lf 23257750149) (lf 23257750149)) (node (lf 10915272581735462) (lf 32264771656) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 25473609) (lf 14311925768200) (lf 25473609) (lf 25473609)) (lf 34560929471)) (node (node (lf 12389946041476) (lf 66148476) (lf 12389946041476) (lf 12389946041476)) (node (lf 8471207455) (lf 15971274248200) (lf 8471207455) (lf 8471207455)) (node (lf 118435) (lf 15965226033190) (lf 118435) (lf 118435)) (lf 203057)) (node (node (lf 30783396517) (lf 34143796296) (lf 30783396517) (lf 30783396517)) (node (lf 14114132489) (lf 15971281588260) (lf 14114132489) (lf 14114132489)) (node (lf 63297229) (lf 8388199470112828) (lf 63297229) (lf 63297229)) (lf 207209))) (node (node (node (lf 39654023) (lf 45172344) (lf 39654023) (lf 39654023)) (node (lf 20899323727888) (lf 32253734942) (lf 20899323727888) (lf 20899323727888)) (node (lf 16520779501712) (lf 14527776202812) (lf 16520779501712) (lf 16520779501712)) (lf 31780407)) (node (node (lf 45956753) (lf 12527361092632) (lf 45956753) (lf 45956753)) (node (lf 50687669) (lf 32257916974) (lf 50687669) (lf 50687669)) (node (lf 113363) (lf 8174064210298900) (lf 113363) (lf 113363)) (lf 34560669888)) (node (node (lf 48049811) (lf 47215668) (lf 48049811) (lf 48049811)) (node (lf 34275679903) (lf 14523737072652) (lf 34275679903) (lf 34275679903)) (node (lf 61196965) (lf 17620146888742) (lf 61196965) (lf 61196965)) (lf 220475)) (node (node (lf 15829951136902) (lf 55636052) (lf 15829951136902) (lf 15829951136902)) (node (lf 31327621769) (lf 15350793537574) (lf 31327621769) (lf 31327621769)) (lf 16524141238444) (lf 201607))) (node (node (node (lf 27017941639) (lf 27423207500) (lf 27017941639) (lf 27017941639)) (node (lf 8201201173) (lf 32262619176) (lf 8201201173) (lf 8201201173)) (node (lf 7755433910044820) (lf 34415148094) (lf 7755433910044820) (lf 7755433910044820)) (lf 32831035)) (node (node (lf 10876099081) (lf 41467934) (lf 10876099081) (lf 10876099081)) (node (lf 5660817894048293914) (lf 17480549957690) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 32817757) (lf 7329778860313636) (lf 32817757) (lf 32817757)) (lf 206093)) (node (node (lf 41760395) (lf 28501911606) (lf 41760395) (lf 41760395)) (node (lf 34410429628) (lf 14521860114452) (lf 34410429628) (lf 34410429628)) (node (lf 61198023) (lf 34406425648) (lf 61198023) (lf 61198023)) (lf 213321)) (node (node (lf 10492233332311050) (lf 13215362732062) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 10891859525) (lf 15349720840234) (lf 10891859525) (lf 10891859525)) (lf 34288291503) (lf 23128252432))))) (node (node (node (node (node (lf 9733) (lf 83496) (lf 9733) (lf 9733)) (node (lf 8245123388097674) (lf 17475986542622) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 53843597) (lf 14527771484202) (lf 53843597) (lf 53843597)) (lf 8953355324464302)) (node (node (lf 10464723799172) (lf 45162512) (lf 10464723799172) (lf 10464723799172)) (node (lf 8201194005) (lf 32266296360) (lf 8201194005) (lf 8201194005)) (node (lf 61017) (lf 15971293122640) (lf 61017) (lf 61017)) (lf 66451187)) (node (node (lf 21242377) (lf 88104) (lf 21242377) (lf 21242377)) (node (lf 16793237045) (lf 16520375737416) (lf 16793237045) (lf 16793237045)) (node (lf 66435797) (lf 12941289087012) (lf 66435797) (lf 66435797)) (lf 210207)) (node (node (lf 50151067) (lf 34139077686) (lf 50151067) (lf 50151067)) (node (lf 100933) (lf 29969375252) (lf 100933) (lf 100933)) (node (lf 60657319) (lf 16792815695920) (lf 60657319) (lf 60657319)) (lf 216397))) (node (node (node (lf 83603) (lf 53560908) (lf 83603) (lf 83603)) (node (lf 14911036967) (lf 16516875053086) (lf 14911036967) (lf 14911036967)) (node (lf 62758603) (lf 29980392496) (lf 62758603) (lf 62758603)) (lf 65923827)) (node (node (lf 53302923) (lf 16520361057296) (lf 53302923) (lf 53302923)) (node (lf 64318117) (lf 24204329012) (lf 64318117) (lf 64318117)) (node (lf 114375) (lf 6625950216243208) (lf 114375) (lf 114375)) (lf 66435773)) (node (node (lf 11422413333) (lf 47274036) (lf 11422413333) (lf 11422413333)) (node (lf 8740697631) (lf 14522662278152) (lf 8740697631) (lf 8740697631)) (node (lf 54887) (lf 17620146364452) (lf 54887) (lf 54887)) (lf 207143)) (node (node (lf 26147) (lf 63012928) (lf 26147) (lf 26147)) (node (lf 54366919) (lf 14522669618212) (lf 54366919) (lf 54366919)) (node (lf 120427) (lf 17620150034482) (lf 120427) (lf 120427)) (lf 211297))) (node (node (node (lf 51712645) (lf 66684542) (lf 51712645) (lf 51712645)) (node (lf 62750383) (lf 16519559417886) (lf 62750383) (lf 62750383)) (node (lf 32401366729) (lf 15350796683314) (lf 32401366729) (lf 32401366729)) (lf 34021427925)) (node (node (lf 14038137640068) (lf 39907352) (lf 14038137640068) (lf 14038137640068)) (node (lf 48064151) (lf 45150304) (lf 48064151) (lf 48064151)) (node (lf 56994505) (lf 7331286930716680) (lf 56994505) (lf 56994505)) (lf 9024756340350174)) (node (node (lf 14592728181380) (lf 25815449646) (lf 14592728181380) (lf 14592728181380)) (node (lf 17062194719) (lf 16797518587912) (lf 17062194719) (lf 17062194719)) (node (lf 8530729332999330) (lf 7330603762476070) (lf 8530729332999330) (lf 8530729332999330)) (lf 207155)) (node (node (lf 8034429470852228) (lf 53538892) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 28104298181) (lf 34415134756) (lf 28104298181) (lf 28104298181)) (node (lf 66446053) (lf 17624984512572) (lf 66446053) (lf 66446053)) (lf 218023))) (node (node (node (lf 52252295) (lf 24201950260) (lf 52252295) (lf 52252295)) (node (lf 5516420680164066322) (lf 32257891368) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 124627) (lf 16385215355964) (lf 124627) (lf 124627)) (lf 66973415)) (node (node (lf 45956743) (lf 41439262) (lf 45956743) (lf 45956743)) (node (lf 25817606296) (lf 8949361647578164) (lf 25817606296) (lf 25817606296)) (node (lf 114331) (lf 34398560276) (lf 114331) (lf 114331)) (lf 205711)) (node (node (lf 6564361) (lf 28501387316) (lf 6564361) (lf 6564361)) (node (lf 8950050333482142) (lf 14526153000972) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 64342693) (lf 6697285597029418) (lf 64342693) (lf 64342693)) (lf 208189)) (node (node (lf 6587436553) (lf 66123872) (lf 6587436553) (lf 6587436553)) (node (lf 8177644761352328) (lf 15972892725286) (lf 8177644761352328) (lf 8177644761352328)) (lf 12886153764588590) (lf 219517)))) (node (node (node (node (lf 69253) (lf 45696558) (lf 69253) (lf 69253)) (node (lf 45438629) (lf 11978410581022) (lf 45438629) (lf 45438629)) (node (lf 53840525) (lf 16383600024618) (lf 53840525) (lf 53840525)) (lf 67494639)) (node (node (lf 13764334260868) (lf 37778448) (lf 13764334260868) (lf 13764334260868)) (node (lf 10844766129637396) (lf 62976040) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 60999) (lf 16798746208360) (lf 60999) (lf 60999)) (lf 129661)) (node (node (lf 54862477) (lf 29736) (lf 54862477) (lf 54862477)) (node (lf 21732014455348) (lf 32265781324) (lf 21732014455348) (lf 21732014455348)) (node (lf 49759) (lf 34402754596) (lf 49759) (lf 49759)) (lf 218399)) (node (node (lf 17055257) (lf 54041658) (lf 17055257) (lf 17055257)) (node (lf 5840189336935760900) (lf 15349983509524) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408839240) (lf 34411153456) (lf 12674634408839240) (lf 12674634408839240)) (lf 221519))) (node (node (node (lf 3412485) (lf 55674452) (lf 3412485) (lf 3412485)) (node (lf 14914706987) (lf 6767927609027614) (lf 14914706987) (lf 14914706987)) (node (lf 13040393805) (lf 29985120304) (lf 13040393805) (lf 13040393805)) (lf 65922739)) (node (node (lf 9434636550935556) (lf 45166616) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32930876053) (lf 24472776758) (lf 32930876053) (lf 32930876053)) (node (lf 102039) (lf 6626087655197704) (lf 102039) (lf 102039)) (lf 13449173917031518)) (node (node (lf 24333593235) (lf 52516936) (lf 24333593235) (lf 24333593235)) (node (lf 17062723127) (lf 15348369744904) (lf 17062723127) (lf 17062723127)) (node (lf 120549) (lf 6696735304340518) (lf 120549) (lf 120549)) (lf 203051)) (node (node (lf 91811) (lf 27432884296) (lf 91811) (lf 91811)) (node (lf 60657287) (lf 14525085546532) (lf 60657287) (lf 60657287)) (node (lf 120523) (lf 8386962519522364) (lf 120523) (lf 120523)) (lf 218465))) (node (node (node (lf 43330181) (lf 25812566056) (lf 43330181) (lf 43330181)) (node (lf 8737021457) (lf 14177450105886) (lf 8737021457) (lf 8737021457)) (node (lf 28105347729) (lf 16795918985266) (lf 28105347729) (lf 28105347729)) (lf 17350255036596)) (node (node (lf 14041896524420) (lf 13767020679192) (lf 14041896524420) (lf 14041896524420)) (node (lf 64847543) (lf 8949360842271790) (lf 64847543) (lf 64847543)) (node (lf 63069) (lf 12938067861516) (lf 63069) (lf 63069)) (lf 8989227831901374)) (node (node (lf 14430743) (lf 28499814446) (lf 14430743) (lf 14430743)) (node (lf 34276212407) (lf 15344344246284) (lf 34276212407) (lf 34276212407)) (node (lf 27576869) (lf 8597928361883686) (lf 27576869) (lf 27576869)) (lf 214327)) (node (node (lf 5299825134215644166) (lf 54050894) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 29180138181) (lf 29974093862) (lf 29180138181) (lf 29180138181)) (node (lf 63281837) (lf 17624985036862) (lf 63281837) (lf 63281837)) (lf 213369))) (node (node (node (lf 9808654857) (lf 26219704372) (lf 9808654857) (lf 9808654857)) (node (lf 12531150963858) (lf 24184383528) (lf 12531150963858) (lf 12531150963858)) (node (lf 6128983214411523140) (lf 15350799829054) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 13237654830239832)) (node (node (lf 14179603911814) (lf 24469072926) (lf 14179603911814) (lf 14179603911814)) (node (lf 8471737907) (lf 17341499883572) (lf 8471737907) (lf 8471737907)) (node (lf 128715) (lf 8175713477752852) (lf 128715) (lf 128715)) (lf 200969)) (node (node (lf 40184457) (lf 33870116916) (lf 40184457) (lf 40184457)) (node (lf 17071677) (lf 15972885909516) (lf 17071677) (lf 17071677)) (node (lf 31248999) (lf 8175716430542890) (lf 31248999) (lf 31248999)) (lf 215361)) (node (node (lf 14105727525) (lf 66707582) (lf 14105727525) (lf 14105727525)) (node (lf 20748875) (lf 34403296806) (lf 20748875) (lf 20748875)) (lf 32409245391) (lf 213375)))) (node (node (node (node (lf 99973) (lf 47793718) (lf 99973) (lf 99973)) (node (lf 45435533) (lf 11978426833950) (lf 45435533) (lf 45435533)) (node (lf 14918915655) (lf 34415137834) (lf 14918915655) (lf 14918915655)) (lf 34557255377)) (node (node (lf 19682827) (lf 27686640656) (lf 19682827) (lf 19682827)) (node (lf 64318131) (lf 23399003182) (lf 64318131) (lf 64318131)) (node (lf 111315) (lf 34422236782) (lf 111315) (lf 111315)) (lf 26130210404412)) (node (node (lf 13380115) (lf 54041640) (lf 13380115) (lf 13380115)) (node (lf 34006723245) (lf 28364553770) (lf 34006723245) (lf 34006723245)) (node (lf 114383) (lf 17616119817252) (lf 114383) (lf 114383)) (lf 202021)) (node (node (lf 25461279) (lf 61498) (lf 25461279) (lf 25461279)) (node (lf 30791801541) (lf 15971277393940) (lf 30791801541) (lf 30791801541)) (node (lf 32407670473) (lf 34423760944) (lf 32407670473) (lf 32407670473)) (lf 214357))) (node (node (node (lf 9705989) (lf 99936) (lf 9705989) (lf 9705989)) (node (lf 25681548967) (lf 8878989950086174) (lf 25681548967) (lf 25681548967)) (node (lf 13040393745) (lf 32804497456) (lf 13040393745) (lf 13040393745)) (lf 16808995413)) (node (node (lf 23257750155) (lf 39875608) (lf 23257750155) (lf 23257750155)) (node (lf 8470160919) (lf 34136456250) (lf 8470160919) (lf 8470160919)) (node (lf 23374409) (lf 17614501858312) (lf 23374409) (lf 23374409)) (lf 34560931575)) (node (node (lf 28628560517) (lf 88160) (lf 28628560517) (lf 28628560517)) (node (lf 8471211567) (lf 15349980363784) (lf 8471211567) (lf 8471211567)) (node (lf 120551) (lf 12941557522470) (lf 120551) (lf 120551)) (lf 216367)) (node (node (lf 10280713976038404) (lf 63017032) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 14114132549) (lf 14526159292452) (lf 14114132549) (lf 14114132549)) (node (lf 62772907) (lf 8176268602279996) (lf 62772907) (lf 62772907)) (lf 209251))) (node (node (node (lf 69127) (lf 45172282) (lf 69127) (lf 69127)) (node (lf 20897309675536) (lf 32253722654) (lf 20897309675536) (lf 20897309675536)) (node (lf 14390073069712) (lf 15349993995324) (lf 14390073069712) (lf 14390073069712)) (lf 17350251358388)) (node (node (lf 41755271) (lf 11977605274648) (lf 41755271) (lf 41755271)) (node (lf 33201942195) (lf 17478134035502) (lf 33201942195) (lf 33201942195)) (node (lf 63051) (lf 17617455708172) (lf 63051) (lf 63051)) (lf 34560402113)) (node (node (lf 40185479) (lf 33868544046) (lf 40185479) (lf 40185479)) (node (lf 25683648159) (lf 15347297047564) (lf 25683648159) (lf 25683648159)) (node (lf 119525) (lf 17617730960422) (lf 119525) (lf 119525)) (lf 212283)) (node (node (lf 12530342511750) (lf 34145369166) (lf 12530342511750) (lf 12530342511750)) (node (lf 29178038921) (lf 15349719791654) (lf 29178038921) (lf 29178038921)) (lf 66427565) (lf 219513))) (node (node (node (lf 4758337233298133510) (lf 27691621434) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 16654588003474) (lf 25786610728) (lf 16654588003474) (lf 16654588003474)) (node (lf 29718055573) (lf 16385215880254) (lf 29718055573) (lf 29718055573)) (lf 25854794059864)) (node (node (lf 74257) (lf 27421874206) (lf 74257) (lf 74257)) (node (lf 8202774043) (lf 8950049110786102) (lf 8202774043) (lf 8202774043)) (node (lf 113245) (lf 17624974026772) (lf 113245) (lf 113245)) (lf 199949)) (node (node (lf 79387) (lf 26891292726) (lf 79387) (lf 79387)) (node (lf 50691773) (lf 16797519636492) (lf 50691773) (lf 50691773)) (node (lf 29150759) (lf 17624979793962) (lf 29150759) (lf 29150759)) (lf 202053)) (node (node (lf 87595) (lf 11978407432222) (lf 87595) (lf 87595)) (node (lf 61710027) (lf 29975142442) (lf 61710027) (lf 61710027)) (lf 34288819887) (lf 221567)))) (node (node (node (node (lf 99975) (lf 50415168) (lf 99975) (lf 99975)) (node (lf 6589011495) (lf 7190002638284830) (lf 6589011495) (lf 6589011495)) (node (lf 11759152057589318) (lf 28369254448) (lf 11759152057589318) (lf 11759152057589318)) (lf 34557252305)) (node (node (lf 53287563) (lf 37810192) (lf 53287563) (lf 53287563)) (node (lf 49638053) (lf 24204309556) (lf 49638053) (lf 49638053)) (node (lf 111255) (lf 9638992943112) (lf 111255) (lf 111255)) (lf 67500789)) (node (node (lf 47001235) (lf 61480) (lf 47001235) (lf 47001235)) (node (lf 33872505004) (lf 14521856968712) (lf 33872505004) (lf 33872505004)) (node (lf 52837) (lf 8597928093448228) (lf 52837) (lf 52837)) (lf 197927)) (node (node (lf 25461265) (lf 27430787136) (lf 25461265) (lf 25461265)) (node (lf 8036632260609156) (lf 34415126548) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16524007557320) (lf 17617465669682) (lf 16524007557320) (lf 16524007557320)) (lf 218455))) (node (node (node (lf 18106885) (lf 99960) (lf 18106885) (lf 18106885)) (node (lf 62742187) (lf 14177439085598) (lf 62742187) (lf 62742187)) (node (lf 13040390673) (lf 14525089216562) (lf 13040390673) (lf 13040390673)) (lf 16807930421)) (node (node (lf 27552717445) (lf 27688737816) (lf 27552717445) (lf 27552717445)) (node (lf 10915272581735446) (lf 26888695880) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 31769177) (lf 15961199501320) (lf 31769177) (lf 31769177)) (lf 34560925375)) (node (node (lf 14588969297028) (lf 66672766) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062196783) (lf 15972884860936) (lf 17062196783) (lf 17062196783)) (node (lf 124651) (lf 16789862899750) (lf 124651) (lf 124651)) (lf 207153)) (node (node (lf 12392634598532) (lf 27702369356) (lf 12392634598532) (lf 12392634598532)) (node (lf 5912387943877872708) (lf 15972892200996) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 63297197) (lf 17620152655932) (lf 63297197) (lf 63297197)) (lf 209257))) (node (node (node (lf 43848327) (lf 12392902453294) (lf 43848327) (lf 43848327)) (node (lf 91699) (lf 17349561874462) (lf 91699) (lf 91699)) (node (lf 108115) (lf 15352409923644) (lf 108115) (lf 108115)) (lf 33353331)) (node (node (lf 54345361) (lf 14588955371544) (lf 54345361) (lf 54345361)) (node (lf 48065177) (lf 17340694577198) (lf 48065177) (lf 48065177)) (node (lf 113355) (lf 8596276678510612) (lf 113355) (lf 113355)) (lf 17695063007424)) (node (node (lf 41758343) (lf 25817022516) (lf 41758343) (lf 41758343)) (node (lf 13219822918814) (lf 14525079255052) (lf 13219822918814) (lf 13219822918814)) (node (lf 125669) (lf 17623368126502) (lf 125669) (lf 125669)) (lf 198973)) (node (node (lf 8104935922943110) (lf 33878505556) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 31329718921) (lf 14315953102886) (lf 31329718921) (lf 31329718921)) (lf 17348774959276) (lf 211325))) (node (node (node (lf 20573393541) (lf 27691642958) (lf 20573393541) (lf 20573393541)) (node (lf 15719492147) (lf 17480549957672) (lf 15719492147) (lf 15719492147)) (node (lf 8600134121530516) (lf 34418293822) (lf 8600134121530516) (lf 8600134121530516)) (lf 33355379)) (node (node (lf 12853773) (lf 62995486) (lf 12853773) (lf 12853773)) (node (lf 5660817894048289818) (lf 28479367226) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24422989) (lf 8174203796737060) (lf 24422989) (lf 24422989)) (lf 202005)) (node (node (lf 21247108234) (lf 47759414) (lf 21247108234) (lf 21247108234)) (node (lf 35395) (lf 14522128550932) (lf 35395) (lf 35395)) (node (lf 61197991) (lf 13081949796400) (lf 61197991) (lf 61197991)) (lf 214345)) (node (node (lf 10492234942923786) (lf 21231587358) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 10891856397) (lf 14525355555882) (lf 10891856397) (lf 10891856397)) (lf 34288279215) (lf 42807320))))) (node (node (node (node (node (lf 5639) (lf 99880) (lf 5639) (lf 5639)) (node (lf 16103487915146) (lf 14591655979038) (lf 16103487915146) (lf 16103487915146)) (node (lf 54893253) (lf 15352405205034) (lf 54893253) (lf 54893253)) (lf 8953355323415726)) (node (node (lf 13763258682500) (lf 23391656976) (lf 13763258682500) (lf 13763258682500)) (node (lf 15719492133) (lf 32267872296) (lf 15719492133) (lf 15719492133)) (node (lf 45591) (lf 16795926849616) (lf 45591) (lf 45591)) (lf 66451179)) (node (node (lf 10884489737) (lf 45636648) (lf 10884489737) (lf 10884489737)) (node (lf 16794286645) (lf 32264732744) (lf 16794286645) (lf 16794286645)) (node (lf 66435789) (lf 13078728564772) (lf 66435789) (lf 66435789)) (lf 213279)) (node (node (lf 50151063) (lf 50364474) (lf 50151063) (lf 50151063)) (node (lf 11428729413) (lf 14523739169812) (lf 11428729413) (lf 11428729413)) (node (lf 8671741968485542) (lf 34409052208) (lf 8671741968485542) (lf 8671741968485542)) (lf 210255))) (node (node (node (lf 99987) (lf 53577292) (lf 99987) (lf 99987)) (node (lf 14914708015) (lf 12390743697438) (lf 14914708015) (lf 14914708015)) (node (lf 8389164252632262) (lf 28371355696) (lf 8389164252632262) (lf 8389164252632262)) (lf 64349875)) (node (node (lf 72205) (lf 32250052624) (lf 72205) (lf 72205)) (node (lf 64318101) (lf 32259528756) (lf 64318101) (lf 64318101)) (node (lf 126687) (lf 8174062599686152) (lf 126687) (lf 126687)) (lf 9024618900863164)) (node (node (lf 9714463336047620) (lf 47798326) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 17062723131) (lf 15347295998984) (lf 17062723131) (lf 17062723131)) (node (lf 58987) (lf 17623367602212) (lf 58987) (lf 58987)) (lf 216361)) (node (node (lf 84643) (lf 50393152) (lf 84643) (lf 84643)) (node (lf 60658375) (lf 28362956836) (lf 60658375) (lf 60658375)) (node (lf 29152811) (lf 17624981891122) (lf 29152811) (lf 29152811)) (lf 213345))) (node (node (node (lf 39131781) (lf 23128259614) (lf 39131781) (lf 39131781)) (node (lf 16380782793894) (lf 16520096290846) (lf 16380782793894) (lf 16380782793894)) (node (lf 28105872017) (lf 14527773581362) (lf 28105872017) (lf 28105872017)) (lf 34021427893)) (node (node (lf 7189451020506244) (lf 33862776856) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 64843443) (lf 63002744) (lf 64843443) (lf 64843443)) (node (lf 56994457) (lf 8175711867140104) (lf 56994457) (lf 56994457)) (lf 9024756340341950)) (node (node (lf 77335) (lf 26889195566) (lf 77335) (lf 77335)) (node (lf 17062190623) (lf 34415120392) (lf 17062190623) (lf 17062190623)) (node (lf 117349) (lf 17616120341542) (lf 117349) (lf 117349)) (lf 214325)) (node (node (lf 7394316839) (lf 33876408396) (lf 7394316839) (lf 7394316839)) (node (lf 31325523653) (lf 34418280484) (lf 31325523653) (lf 31325523653)) (node (lf 63294125) (lf 8177093504442430) (lf 63294125) (lf 63294125)) (lf 207221))) (node (node (node (lf 70153) (lf 14042975213620) (lf 70153) (lf 70153)) (node (lf 5516420955041973266) (lf 17478134029352) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 108179) (lf 16795921606716) (lf 108179) (lf 108179)) (lf 66973367)) (node (node (lf 54345351) (lf 45169694) (lf 54345351) (lf 54345351)) (node (lf 47802520) (lf 7473129837336628) (lf 47802520) (lf 47802520)) (node (lf 108235) (lf 6626913899537428) (lf 108235) (lf 108235)) (lf 206083)) (node (node (lf 9857674860046344) (lf 47235124) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17480430476446) (lf 15350786721804) (lf 17480430476446) (lf 17480430476446)) (node (lf 60132005) (lf 17616121390122) (lf 60132005) (lf 60132005)) (lf 209815)) (node (node (lf 14105727527) (lf 66649184) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663880) (lf 16383598976038) (lf 8177645701663880) (lf 8177645701663880)) (lf 12885122300288046) (lf 221565)))) (node (node (node (node (lf 71301) (lf 51207214) (lf 71301) (lf 71301)) (node (lf 49633963) (lf 6767377853209630) (lf 49633963) (lf 49633963)) (node (lf 58038925) (lf 16385210637354) (lf 58038925) (lf 58038925)) (lf 63299281)) (node (node (lf 71179) (lf 25807585296) (lf 71179) (lf 71179)) (node (lf 49638067) (lf 34154282024) (lf 49638067) (lf 49638067)) (node (lf 36375) (lf 16798749354088) (lf 36375) (lf 36375)) (lf 26130210416732)) (node (node (lf 54862473) (lf 50364456) (lf 54862473) (lf 54862473)) (node (lf 25953659565) (lf 32266305614) (lf 25953659565) (lf 25953659565)) (node (lf 48719) (lf 6626916047021092) (lf 48719) (lf 48719)) (lf 220447)) (node (node (lf 25443865) (lf 55617594) (lf 25443865) (lf 25443865)) (node (lf 28642218693) (lf 14526155098132) (lf 28642218693) (lf 28642218693)) (node (lf 12673603213496360) (lf 15970863194160) (lf 12673603213496360) (lf 12673603213496360)) (lf 206161))) (node (node (node (lf 9703941) (lf 49187) (lf 9703941) (lf 9703941)) (node (lf 14914706983) (lf 12528176360478) (lf 14914706983) (lf 14914706983)) (node (lf 10892384785) (lf 31193878576) (lf 10892384785) (lf 10892384785)) (lf 8813030826419378)) (node (node (lf 18427024513546) (lf 23393754136) (lf 18427024513546) (lf 18427024513546)) (node (lf 8597930391455892) (lf 26888671290) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 126615) (lf 7329775102217224) (lf 126615) (lf 126615)) (lf 13449173917023294)) (node (node (lf 28628560531) (lf 53565516) (lf 28628560531) (lf 28628560531)) (node (lf 8740691487) (lf 14525078206472) (lf 8740691487) (lf 8740691487)) (node (lf 124645) (lf 8174478943081510) (lf 124645) (lf 124645)) (lf 204075)) (node (node (lf 84517) (lf 27701320776) (lf 84517) (lf 84517)) (node (lf 8106588688450694) (lf 15349719267364) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120491) (lf 8598068753628220) (lf 120491) (lf 120491)) (lf 220075))) (node (node (node (lf 51718789) (lf 42790952) (lf 51718789) (lf 51718789)) (node (lf 8737018385) (lf 8880639217540126) (lf 8737018385) (lf 8737018385)) (node (lf 32401365649) (lf 34415141938) (lf 32401365649) (lf 32401365649)) (lf 17350255028404)) (node (node (lf 41755275) (lf 14591654406168) (lf 41755275) (lf 41755275)) (node (lf 48058007) (lf 13217510224942) (lf 48058007) (lf 48058007)) (node (lf 47643) (lf 14312462639116) (lf 47643) (lf 47643)) (lf 34560932593)) (node (node (lf 14433815) (lf 45662254) (lf 14433815) (lf 14433815)) (node (lf 25954180767) (lf 14522126453772) (lf 25954180767) (lf 25954180767)) (node (lf 30722629) (lf 17617462523942) (lf 30722629) (lf 30722629)) (lf 219447)) (node (node (lf 5299825683971458054) (lf 63020110) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31327621829) (lf 14523743888422) (lf 31327621829) (lf 31327621829)) (node (lf 66439885) (lf 17623375990852) (lf 66439885) (lf 66439885)) (lf 214393))) (node (node (node (lf 4757210232804084740) (lf 17478949076020) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 16654588274338) (lf 24442858536) (lf 16654588274338) (lf 16654588274338)) (node (lf 6128138514200037396) (lf 15352410447934) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 25854794590312)) (node (node (lf 14179607584906) (lf 41448478) (lf 14179607584906) (lf 14179607584906)) (node (lf 8471737899) (lf 13218583966774) (lf 8471737899) (lf 8471737899)) (node (lf 104091) (lf 8597925945964564) (lf 104091) (lf 104091)) (lf 201993)) (node (node (lf 56963733) (lf 34138553396) (lf 56963733) (lf 56963733)) (node (lf 17071665) (lf 16383592160268) (lf 17071665) (lf 17071665)) (node (lf 27577927) (lf 17617463572522) (lf 27577927) (lf 27577927)) (lf 219457)) (node (node (lf 14103628297) (lf 66123896) (lf 14103628297) (lf 14103628297)) (node (lf 20223499) (lf 34415135782) (lf 20223499) (lf 20223499)) (lf 34288819943) (lf 215423)))) (node (node (node (node (lf 71303) (lf 51211318) (lf 71303) (lf 71303)) (node (lf 49633933) (lf 8878440194268190) (lf 49633933) (lf 49633933)) (node (lf 6020685853485732934) (lf 34418283562) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 67494633)) (node (node (lf 72331) (lf 28491950096) (lf 72331) (lf 72331)) (node (lf 32932981427) (lf 23399022638) (lf 32932981427) (lf 32932981427)) (node (lf 114393) (lf 34422242926) (lf 114393) (lf 114393)) (lf 26130208831548)) (node (node (lf 39660179) (lf 55617576) (lf 39660179) (lf 39660179)) (node (lf 25819441324) (lf 15343269451784) (lf 25819441324) (lf 25819441324)) (node (lf 130783) (lf 6697971986495524) (lf 130783) (lf 130783)) (lf 204069)) (node (node (lf 17052177) (lf 66123834) (lf 17052177) (lf 17052177)) (node (lf 28642216581) (lf 15972888006676) (lf 28642216581) (lf 28642216581)) (node (lf 32407669449) (lf 6697973865543730) (lf 32407669449) (lf 32407669449)) (lf 217429))) (node (node (node (lf 18094597) (lf 123043) (lf 18094597) (lf 18094597)) (node (lf 45962919) (lf 8949358694788126) (lf 45962919) (lf 45962919)) (node (lf 13040392777) (lf 32807643184) (lf 13040392777) (lf 13040392777)) (lf 16808995381)) (node (node (lf 27552717451) (lf 25809682456) (lf 27552717451) (lf 27552717451)) (node (lf 8470154775) (lf 14595417745480) (lf 8470154775) (lf 8470154775)) (node (lf 31765077) (lf 12937530990600) (lf 31765077) (lf 31765077)) (lf 34560931567)) (node (node (lf 28635902613) (lf 123052) (lf 28635902613) (lf 28635902613)) (node (lf 8471211551) (lf 14526151952392) (lf 8471211551) (lf 8471211551)) (node (lf 124647) (lf 13078997000230) (lf 124647) (lf 124647)) (lf 198961)) (node (node (lf 10280715586651140) (lf 52490312) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 10890807817) (lf 14527769911332) (lf 10890807817) (lf 10890807817)) (node (lf 61707947) (lf 17618542037052) (lf 61707947) (lf 61707947)) (lf 201065))) (node (node (node (lf 10228231) (lf 27431622732) (lf 10228231) (lf 10228231)) (node (lf 20899323730960) (lf 21237907486) (lf 20899323730960) (lf 20899323730960)) (node (lf 16520780028048) (lf 14526165583932) (lf 16520780028048) (lf 16520780028048)) (lf 126583)) (node (node (lf 45949575) (lf 6767377047903256) (lf 45949575) (lf 45949575)) (node (lf 25683644055) (lf 13217518616622) (lf 25683644055) (lf 25683644055)) (node (lf 6237280849675981850) (lf 6274108103346196) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34560669936)) (node (node (lf 48050839) (lf 34136980526) (lf 48050839) (lf 48050839)) (node (lf 34275684015) (lf 28356665356) (lf 34275684015) (lf 34275684015)) (node (lf 64344805) (lf 8177090283216934) (lf 64344805) (lf 64344805)) (lf 215355)) (node (node (lf 15829952974498) (lf 55623764) (lf 15829952974498) (lf 15829952974498)) (node (lf 31325522569) (lf 15349988228134) (lf 31325522569) (lf 31325522569)) (lf 17349581850828) (lf 221561))) (node (node (node (lf 4758337233298133508) (lf 42790970) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 92725) (lf 25195560) (lf 92725) (lf 92725)) (node (lf 32939281045) (lf 16795922131006) (lf 32939281045) (lf 32939281045)) (lf 128635)) (node (node (lf 4463113) (lf 27690310686) (lf 4463113) (lf 4463113)) (node (lf 16524801587) (lf 32260014134) (lf 16524801587) (lf 16524801587)) (node (lf 25475669) (lf 11429457447972) (lf 25475669) (lf 25475669)) (lf 203021)) (node (node (lf 15482395) (lf 27428165686) (lf 15482395) (lf 15482395)) (node (lf 67470015) (lf 34415122444) (lf 67470015) (lf 67470015)) (node (lf 62771943) (lf 12943168136240) (lf 62771943) (lf 62771943)) (lf 206149)) (node (node (lf 10488934797427722) (lf 12528165343262) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 8247326714725514) (lf 14523744937002) (lf 8247326714725514) (lf 8247326714725514)) (lf 32409231023) (lf 42803216)))) (node (node (node (node (lf 75403) (lf 51216448) (lf 75403) (lf 75403)) (node (lf 8468586027) (lf 7260371382986782) (lf 8468586027) (lf 8468586027)) (node (lf 11759152057324614) (lf 29979867184) (lf 11759152057324614) (lf 11759152057324614)) (lf 17624595026128)) (node (node (lf 87691) (lf 33860679696) (lf 87691) (lf 87691)) (node (lf 49638037) (lf 13768099663924) (lf 49638037) (lf 49638037)) (node (lf 108231) (lf 6624300948789256) (lf 108231) (lf 108231)) (lf 67500733)) (node (node (lf 47003283) (lf 66123816) (lf 47003283) (lf 47003283)) (node (lf 97855) (lf 15346490689544) (lf 97855) (lf 97855)) (node (lf 54885) (lf 17617461999652) (lf 54885) (lf 54885)) (lf 200999)) (node (node (lf 18979) (lf 27699223616) (lf 18979) (lf 18979)) (node (lf 8036632797480068) (lf 34418272276) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31333140680) (lf 8175854943239218) (lf 31333140680) (lf 31333140680)) (lf 210267))) (node (node (node (lf 37032581) (lf 66143868) (lf 37032581) (lf 37032581)) (node (lf 50159271) (lf 21237888030) (lf 50159271) (lf 50159271)) (node (lf 11828556983734288) (lf 13080613125170) (lf 11828556983734288) (lf 11828556983734288)) (lf 6705727163172169780)) (node (node (lf 27560059533) (lf 28494047256) (lf 27560059533) (lf 27560059533)) (node (lf 10915272581729302) (lf 32265820236) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473561) (lf 34395414536) (lf 25473561) (lf 25473561)) (lf 34291445439)) (node (node (lf 14592728181394) (lf 24204830766) (lf 14592728181394) (lf 14592728181394)) (node (lf 17062196767) (lf 16383591111688) (lf 17062196767) (lf 17062196767)) (node (lf 120483) (lf 34403278886) (lf 120483) (lf 120483)) (lf 197939)) (node (node (lf 15692245060258) (lf 28507678796) (lf 15692245060258) (lf 15692245060258)) (node (lf 5911824443228325896) (lf 16383598451748) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 66442957) (lf 17623373893692) (lf 66442957) (lf 66442957)) (lf 197999))) (node (node (node (lf 52236935) (lf 13424502794286) (lf 52236935) (lf 52236935)) (node (lf 7933291059) (lf 17338547105822) (lf 7933291059) (lf 7933291059)) (node (lf 43603) (lf 15971287879740) (lf 43603) (lf 43603)) (lf 33353271)) (node (node (lf 54353553) (lf 14588961663000) (lf 54353553) (lf 54353553)) (node (lf 50687641) (lf 17340694589486) (lf 50687641) (lf 50687641)) (node (lf 128733) (lf 17614236567572) (lf 128733) (lf 128733)) (lf 34560663744)) (node (node (lf 48053911) (lf 26890768436) (lf 48053911) (lf 48053911)) (node (lf 17480567057582) (lf 15349712975884) (lf 17480567057582) (lf 17480567057582)) (node (lf 117445) (lf 12254897004586) (lf 117445) (lf 117445)) (lf 203069)) (node (node (lf 6587436581) (lf 34146942036) (lf 6587436581) (lf 6587436581)) (node (lf 8177645701663940) (lf 14527770435622) (lf 8177645701663940) (lf 8177645701663940)) (lf 122479) (lf 212349))) (node (node (node (lf 27015844485) (lf 20438855696) (lf 27015844485) (lf 27015844485)) (node (lf 7126927893) (lf 14595931543592) (lf 7126927893) (lf 7126927893)) (node (lf 8599858840176788) (lf 15971289976900) (lf 8599858840176788) (lf 8599858840176788)) (lf 33355371)) (node (node (lf 21242381) (lf 41480222) (lf 21242381) (lf 21242381)) (node (lf 96829) (lf 17488603052090) (lf 96829) (lf 96829)) (node (lf 32815701) (lf 8596416264948772) (lf 32815701) (lf 32815701)) (lf 205077)) (node (node (lf 81439) (lf 63007798) (lf 81439) (lf 81439)) (node (lf 101059) (lf 14522665423892) (lf 101059) (lf 101059)) (node (lf 62770887) (lf 13494268229680) (lf 62770887) (lf 62770887)) (lf 216393)) (node (node (lf 23533541003) (lf 32253693982) (lf 23533541003) (lf 23533541003)) (node (lf 11687544482993220) (lf 15349989276714) (lf 11687544482993220) (lf 11687544482993220)) (lf 8953355324476622) (lf 51195928))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc44d8f28b8d8d365ca2e3655d4b1a69d49735ccc27355df30a882e51e1c8721e15def1d3896177add1e3385de729b8b35778c9f633c8cb276d5ddf0a6857d23cc8c232288f171fccca71f5ddb3228c822f55dd72dc9d19774caf22cf5dcf23598692cecab62ce5dcb0679dc706a8051770c1061f05dbf22881060b9895a1f35db725e9db576eccb63385db77558d2576ccf9a33653ff4ff86e573dc34e73d5c7771d86e576bc9822c58ce5343cd0e3428a893becfa23be5dab2289d95769c2a604182e575ecd061ad9d79768cce63e58fd33f58a223f48d5d3a0cf923a05d9f3408a2219c8cbe3575d9b28b8be63628d9233381be1ae5d0732d8ce51e1cb16035870e1e15c632639d0555dca321ac9c61237c8be2374dcf2c595751e0c7461e040170058f463735d073249d0523ec8c228288f9738c74a7385d972648106089812e06580960239d931f09d8f25682e53cccf5e3cc4f0f3f58f0d72bc35672b5d8b1a19d6d75eca2e75e5d8715f8e923b45d83243890a15f5cc72309cc571ac8c271a5d7f2c589820358746219878175ecd9e2fa8d9123cc72223c5d7729c805175cc4920e39a6d741c8c22829d0575bc38e15f4e6b3e28e6975ac8c27415d573388fbf7558fbd750dd423385d6709c82620145d630978051757cbea3705d5b161855d755cfc23e65d5333d8c6e753c60a3495d4b3339d1328b8da27445d4722f8c6a2385c8327089b27205d432c88f9974fc0fa03c805174ecc763385d3732c9c8574cc57a74bc5f63a58eab3f08ea974ac8be1c388d9749ccf27274e933f58e912fccbf27465d233389c0b7028e91747dca63e55d1b3308cca2a248fb26388f93b8cee63b85d173f88f173e28f15744cd063635d0f3248a0a3535d0b31b8ce1436ccb64365d0709b88f9740cafa2ce5cff04c805173ec91a1e05cf72ad837d73cc0b228c869672c9c6e0bc8051387cee63875cef2788d4d73ac50e68a5ce715e8e9b3e88e99381cfa23815c7771d8fd1738cbe62135cdf28b86a636389e20c45cdb3458d122a25cd72328d123175ccf2309ccd734c7422585ccf28188f9732c8c223e5cc71c788f1730c8c223c4f5b3d78f5972fc236136411b28b86b62fa8d95045c1160068119706caee2aa9c192fdcbf22fd8a8972eccf61818d2572dc4be6cb4bd72f58bde2a25cb328c8696720c2be0c44ea33b98ea13c9dc823c95caf2d7840972acf4a729cfd63f45ca32888cbe1968d5d727ca2232f868a3575c9b0e885b1725c74a1f35c933f08fbd3cacf2a3498fa23f14ef73c98fc23bd5c8f12f85f5722cfa23ca5c872888cf271c8d5e3ef9c833f08fd971fcaee3624e1b3d78e1971ecf5a3d78fa971dcfd63b45c7333c8d2571bc2f60c4436b01e836971aca061c788f5719cb0a2c18961718ccce3635c130d48b0a7045c470d485c616889622c29c45713c3567135c5f0238195716ce7e3885c572ab8b35714cab26f28b3d713cb5e04d84221034e433908e253afcd462ae8bb9066c1462794193064801e0664e2b3af8e29712cac63264ec33e08ec1300caee3005c4703283b1710ce523884eef3d18eed70fce3a388481f29a8b35202c80a20789e570ecaf22a25c371d4805170cc6fa23587156eccb4e6ec5c2f08d84e70d684e570ac33e2a8850e0d95c271b584a5708c98a2585c1f2aa8b35706cc162ce5c172a28b7a2cd5c1303283b52d9c09e2d94f733e48f71703c34617786d66f85c0b3f58f95701c1fa1284dfb37e8ebf3e48ebd6fac6d217244b36fa84b11cfc6fe206873d1c6c6fa2a788d61c64f8f37e8f9237b4e7f3ec8e7d31fcc7e0948dd23e35c033a08f923965bff2be8b356fec1fa0545bf71bf873d3dac0c20ec4deb37a8e433ed8e71382c34e3824e3b3ec8e39375c34e0288ace0e14dc73718e41294ca523758f696fcc6e21295bef2d58b5a2795beb38e8fb239b5be704883ed3a1ce3e395cfb639544c308a84c1372cdca3a15be304886120fb8e523ae5bdf3948de5380c6fe0288ace1cd4dd33748e01394cfb239440130d2801202a84ca15883b537dcf4637d5bdb37b8eeb3e48ee96f5c34e0288ace0e05bd33e48e29676cc4e1394f673718f662944e0b13684de0088a5e0e241e33f58e09077c1de00b81e166dd9da66d851268d59db14385166765bcf02b8ae20e64be32a28be22ed54b704f8b5e104548b2c08b5230453ff3e78fa23b64b472d194893bfcfa63e28efd2d1d3fe2c594b52d0cb462958b41653c3ce0ef994d6f2c7a61e389616f1cb6a3015bc3614984e25856c35b096c62584c5328b86ca5d947d325889e63148a8a3458cd51f1c7d224c87c52d9c6fe23b8ac61cf4b632d98b622794b273d38b233f08f2528ecb2628e8b21200c7da2004d7f28b896235f89e5303cb6a1044c0b3038a6a3024bcf2b58b4e2f35bbf12183b92dfcb7e6eecb9e2a25bb72e08ba22a250db12f8579435d0da4358a8904ec986338413304c813a2795bb30d1845a17783f16ebc33e0da5bab0238189) (ReplayFast.packedGroup 6 0x7ebc08e02588f57eac2b27725fa73419dd66f85fa32f19b957e7dd1a3655f9b06881ae0145efb0249ef97e5ccf63494bf33638bf23645f932228be630f5f8f2c78f4238d5f8b34082897e1c13e3035f8324e895a1f25f7f22687c550fc31e475543b50e885a50f5f7b0c990fd7ddc29e7b142b30bc82b20c45f7332f857951fc4be51f4ef33bc87117dbc8a20895d9b0bc9d997dac2ee1828cf67d65f6719b829e7cf82ee3a78e1a0c05bbb2d49bb97d8c1b652d4f772c780e23788f757d7c84222b5e071f688350aec2ba7815f5b12f866e74b9f3d7d1cd067d15f5732d8cb24c25f5324d893a7375e7379c8ce57d3d4b610c5f4b27089be1a99e361a98d8d7d1cd4e1ba9d117cfc29e7cf5f431fb89e520ec83a0c05f3f19b90d97cec9f67555f3732d9ed56e8cd163665a4b6e89b4a1409a497ccc47a72b5f2f6f48ded755cc6e7555f2b31b9f271829de17c8ca6e328438b2b283897c7df1a505d416565c68e19e9455505d41619f95957c6df1619c868a5065f171a0866a1a1948146ec97a46e5f130279bf57c3cd667478ce57c2ce9a3f79d9d46ec96e26191b97c1caf62bc8961588c9ee23851bf46f897e5885f03122884d7b6c3460da4e2b38a861973adeda7c09cea6ce5f0313e850268f5edb6949eda6e25eff32f828b0a28a357becac210a83897bdca3228b86cd7bcc96e31d89fa7905eef25b89fa31d8cb67905eeb31b9deb33c9dea3575ee73389c7b71e8a3557cccb232d95f17b8c42272b5edf5e398d613c98a17b6c4f26d34ea33a88fe97b5c96e31a89fe790413b04e9ed37479d9d755dd567545ecf76786720a684be7b2ccbe7395ec732d9d9e19c84be739dce63f75ec33958e717afc74a22287cd7aecbea3654fd32fa8d910a2cfd23d2427f0a2802209f5eb731a8ce178bc13e01448b321088b120ede2e20e5eb3340867a3575eaf1c189e57aacbe62135ea731e9d4d7a8ccb23385e9f2ae9e9b2d48a89753ccf67535e971218c057a4dbda1c45e8f1a69cda3635e8b00683b53bccef238d5e877329cc209a9e832af873579fcf0e20c5e7b1d7896179dccf626b5e733ce8fa979bca6e3264eb717d8eb63f34c4b3128c9979ac74a2135bc711e9bc5775cb8a7755e6724d895e0b95e632b18739797c7466f341cb07081ca0144ee70308ee5796cb167415dff32f9dfd795cace6fd4f573c58f55794c74a0755e4f2d48bb5792c70a3189cc1791c6b20c45e4375088e178fc0961cd4ef73bd8fe178ec82e7458d5978dc95e0c45e3333386b23665e2f3c58e1578ac9223385e2726a8d592f6c7ea2f6884d3bdcf1620d44d33bd88d90adc2b61345e237468d89787cd022d8ccb2357484b2d8884a1fb5e1b1f98821785c74620c5e132ae8bb13ecc12e06542c30b08fb12c9cb262365e0f34d89e5782ce924365db727b8c7676d5e070ac8051780ccb277fccf235744d3134824177ecac61cd4cab1d18839327ccaa2978c9d390dbae39084b576fc7da20c5db728d8b262385d9b0ac824117bc5ee26b5d8b71684c973cccce3635ce32ac8735703c0a22b383896f9cd063625be37768d896f3c7da20b5bbf0278735653ce3237d81652f8cbe230f4fd7020808a23d4fc30b08fb702f89613ecc2b60144be32d48be13e8c9f676d4f9f06e9d993e4c2be73c40130d480113e2c3466f84f872649dbd1e1c96a1e14f8332f9d893dfc43e7034c5328c8c513dec88a738436b2a98369130c3ca653434b0d284c13d7c3d26f343930d19be50d0c3420e44ee70d49bbd132c34a13244c70d284c5133c34a133439b0d083990e5c3420e543f70d183f50fbc3460fb43fb0d183f90fcc3460fc47131be87111c5c6fa1c543670cf83650dbc33e0db48332878831238c8be23848db22f88d928dca1a28d4d5f2888d5d0c0ca260c04d632888d61356ca22356483f287883d20eca1e20e482f287882d20dca1e20d43630cf83613adcee63ad4f3b3d78f39377cf923774e273ed8e253c2cf8a3c24e4f3e28e4d249cfa22494f473e88f9d3a3cfa23a34f373f08f353c1cfc23c149af3f589ad3a9cfd63a94ecf3b38f853d0cece3de4ef33b38ef13c7cf463c74de33d18de137fcf8237f4f3f3ec8f7d26bcf3e26b4f373d089ad249cf362494f3b3ce89250e7c3420e7423b14a8c4e08e858a1385cc72628a067315df70a98311359ca22359413b32d813923cca0a23c5c7f28b9c7d769c9927695c6f28c9c6d72fc35a72f471b01d87193dac3523da54b70d594b5676c35a6764c0f0d58c0d0e2c34e0e243870d383851ccc6fe1cc473b1bf8739317c8ca317424323382410dfc34e0df43830d383810dec34e0de43b70d483b50eec3520ee43b30d483b10ebc3520eb43ab0d483a9240c8c224048f723088f523fc8c223f47ef1c187ed1cdc6fe1cd475f1c0875d104c35610444070d58405103c356103440b0d58409213ca2a2134d9b28b8d99362ca2e3624d9328b8d9113ac35a13a44e30d684e1136c35a13644df0d684dd0c4ca32)) (q (ReplayFast.packedGroup 6 0x54088063c08f0e26b8d022f48bca2b988315edd64e60587b660384aa540c8765404a8f2a38b4e601405700284ee025881a2af87361d8972e015400b13b83620028365015d7022af809620687360158b4e3888e520fd811e062968b07a84a9015d8165a280555cbca9a2b59f8e0d957232b58b1d5c0ca2a28c8436110844a5e580c204b81e55a2c79e603820e12a563707a81892a3ca2a28c980662c84420fd9bb2047800e636a0625ed80c214dc47e079405759387ae605400b2a88a9a2a98a4228f8a8e13b8056001800a01780725c084420fd8e5a3a0963662c9722640853662285e61335637206873658d8b666479abe5a2563758d87ae5cb4e6f0cf8e7639b9bd2394836a0d8836600180722a38a3e2a884225c084420fd57036019702609881a23b9f115afd4ea816841613b96be10c96ce6fc8e766f4969b0d8969a0d956eb1b48dbd5b3c436112a02a5a8569b2a896ea2a696da2a996ce017807258ba0725a65bc328b8dad616ca2e28c86c553adbc281684ee28a8a325ac983e612a07a5fa94ea3888e3638e8e523d0a07e616986604b81e603080aa5e68456818585b28a8a2e28ca06e2d48c0a30498623078ad22a68b1e61687765958216077607f81f848a619607f10d8b4e0fd800e11fa0625e6607b6f0984a11d984a28b8a321b1a07716d9ef570ac66e56a5bc36f084225ac5bc381684ee28a8a2e5ac983e5fa85de53a8e2238e8e526ec98666f08c0a30698756f0c4360fc83ee292800e0e684865e654eb0cf894a253895224b836a0d89c2a6f0807261b881a2d997094fcd4ea4fc866653c607323b9ff581bcaee28a8a2e2d48c162ff606b3718399819ca2e36d978d818caea0e65f1f28b8a327c7605b811a059817cb862a2605b1058a2e5e3a05736da0532e58dbd813c5ba80f4b6b28a8a2e2da8b02304550728a8a2e2da8aee304550328a95062179501812c0e23778e7580ec0b2075441780fa03a105a04a1b885c248744175fa84165ac604b80e853a5af84165fd603b80e853a10a96bd80fe04a80f9231812ca32472603b48685e680e86e2487a04728c9232472831e810c5c2455603f0c7915580ec52260d60372c08f6980cc06a0d8602b28a8a3280a602f10d8a2a28c843e607a02b04f80c207960274738577456831e49a457315d892215c440b04f846e102415701b87126f68155808c05e6eb601b2b5a019807c1227b0601b2a69f8e8055e972d48b0230788427a5601701a9bad804c7a23805ec32d3844212a9ec20fd600f12a8dea056600b048843a0fd60072f18d617f5c746218883116bc95e3628d8e2c0848216b83b9582c07e0859fd5580d60a5808862585560b216886e58260032d48bad7ffc21e22d5ff71eb8ab202287397fcc9762188a357fbc976744c9f628d5c7b3f88fe63c58f5a20b890628d5acb26380fa09a82e56afc08a2ac87ae1cd5a572d78ac21068bb5668c41a0df547f4f1947e47f59572c59209651c4ea1574a0f2828a0e6fd508f0d583520d6908e6b29a561119abd650d9460f683ce0f89941651d9460f783c665559476689945563caca1528ca1373d20a373958d717c0820445bbb0f183ce6825b3f3059c1d6b8cac20e05a0f0f183ce6835adb0c991cd688da2217c85da6b65a236d585e66b8480b2028da21bd4187009818567ac50267a59ef71e8ce5553d11a0c991dd202c626494880a1898622752954e49359a30f499ed553c4be492547f0c79189503d3024ca84be4b550b7513947e519508f423843e1149a65423daf210e9a853fdc1327eb81852e7dcc20a1480b3528da27448cca33089423418d9228b880a010804604c9bba7758b9d202c6221899d4a1738d4a3688d063648b527f19d122508a2e2029c5e2e78be62e287ee7fe89e67fc82f92e7c6263688d063648b522ed8aaa188837e7529fc64828b9e5538d463529d1224d86263688d063648b522ed8abe7309d4a1889fc67fc92723fd925219b924d3fdd40e31d9b4d2e7daf268883da6cf480b18886263528da23418d922d49d4a7448cca330894228b8b9e7fe880a0be89e61c19bba42890aa42390b67d990a5202ca2e3418da23649d122508cca1898b922d48b9e7fb9ffa2029d4a1889fc63309ff67ff9bba6688ff57ffc626405480b2d4880a0619ff60be5ffb012804e7465c5f2578936717819206580fa0b95ff336886f618990164048da21bd86267448d063648b523329dd67fc9ff706d81ba3015ff344299a36bd81fa668437f2b0837d7fbc02600a9d193b9cb023b95f2f7cb9bad7facd923658cca7365fe729987357f8c9f228d5fdf1a99fa9268c9f221b8a35073c9a224941c707381c60145fdb0259fd704b818950dd44e32d94357f4c09a02888f57f3cbe62248c3d7e9dfa63535fcb2ae8c9909ddcc209d9cc97d0c1d27d05fc71378c5a3158d8d09dc09e09d5fc333c8ce27478d597efcbea3658d9224d8cca26f88f67328ac67365c6b2629c697eecb5a1fb5fb726287cd7eccda61a986f5) (ReplayFast.packedGroup 6 0x46ad83e5b0985a62a959e53291a95b0d83e16da076567564703083a9567d8aa56694cb111843e5ea84725fd4127049800a567968253296c216da0765b4959a11196460f897c95b0c00a4fb83760dc8a3228a81de02c821e2e6894a26c892e170854a15181127329bf61ef54cb28c959e28b8c2e53286f55aac44611397d1049c00a56796820498c2e61d41275e686d213b98624fb83d2595852226b812660d98765ac813e1bb97ea612845217c8f895a0c0c216d83a9567c00a567985a5aa96be5b096ce5a08f6a2be8b0230f821e5b486d6128844e80b56d359a83e263956cf63e96c71b5844612856c33468a2e36d56835e596825eb56bf5aa800a11c813e049841a56a56ab346969b28b968b36d98755a0c5de506d68204ac12a506568328b8a3212894721a395f556bd5aa5e696560f0975156ad5aa0ef83ca58f55ab59183d65d1559f28c8a2a07754330ca929d506ca2e28c943256a8666506543328b8a32192864e50c51ab3468a2e16d8db646a559b28b8a327c7943270a9599507d15e0c791d146ac5b616e91aa28c959e46bd41e56b831e46b559f18198d546aca32567941a0c691a959cd7e261d96130ef978d581d75e60f83be5ea55b30198a8d542c0ba0ec55030eb83aa2be80ba59e54fb5e383be0f597e25a494eb02e83a9532c5b61b3548b1798f89502c0ba2be83b14fcca2a28ba06e52293ef4fb93f25d183da5f253f30f383be5de53ef5d498620f197994fad74611297813d7ca2a28b951e5328bc654246db28c8f5e1b693ea1a294c13d7ca2e28c940a533868253946db1a386864fb400b811800917bc6da1b7983d002c00a48745eb17a85ed3cfca324784b6b47d833a440465f0c8832a44c400b002865e8138b693c0ca3221991c9197c65e39bd84a1b898a92f4c666196864e5154b6b28b8a321b04ae700e8a892a3cdf605448670ca9231197ca2e28c93f228b8a3219793f619f94f9197ca2e28c864a1939409129c68a19c9471128ca2e28c959e507867e56c400b14e800a18a861e819447311ba029105c0ae818436719b95f5015c67619e9485002c00a015847204883ea13ba03238c8df63888e5238e806a187836605481223948a2a28c81ea07784360fb85f2105447310797e9015c4ee002a0323898e72187805628b8a3210781fa11c981e12a843611386c65ff447312a8a2a28b8a3210d86c652297fe1119795015c4ee002a0323898e7211c84a210f8055128c12280c8e2639c81fa7b08a2a28b98ea12a843610e948a5eb447300284ee80c8e2639c861e28b8a321b18436015c1fa12a400b13ba05a002861e10b80550d9d7ea0d99849015d6b25a68e2639c84a25aa84a65b184725b380565b844a728b8a3211d86c5128d6b2252894e28b895228c892e12896c21b1843612984aa0c8833a47d44a310f84731b784a5105c51e60d436728b8a3281f86c504aca2e28c86621978646520405728b8a3210d8b6a1b196a211196c5002e05a10584ee28a8a2e53a800a015805e0d88e2238c8e363898e3a3948de23d08e7204a84a25b88b5e81b96da2a6847210d8c0a3048c1e2b483665b444a353a800a01584ee816805e0d88e2238e8e2639c84163948e32378842204a439f02b839d0d9c7762c7434328b8dbd04ac05e0cf843204a8366128834212a8a2a28c81ea08381de122886630784a663786d662e486728c8a2a04b81d602a8b5228b8bfe2b4839a5f088167d7434328b8a3263297d202b83420e6856229283f2177886663a44a328a8a3204b80c207581e607a848611f84a263286d663a436728a8a2e607a06e6058f5e5e58486522412b28a8a3210d812e07981de02a81ea03782c680f405700294ea816841613b8a2a28c805610c812a10d812e26b81e659380c210e964504ac12a26b968104aca2a28ca06e0d9812a59e43672a683663898e7226b966228a8a3212984aa1b581ea59a848a07749af28a8a3204ac12e04a4057002a05a13b84225b8962e81b96da2a683663888e3a015847326b96a211c8b6926bca2a28c8ae20e680aa04f847a079405728a8a3210d813e015412728a8a32015c0b2079400b53aa05a13b8a2a28c96be39b800a04d8056049968a12981de075847602c966a1b59661219c6c21b484a5049c4361128a2a28c81de80a8216591405713b8e6e28a8a320158436112812607781ea12d412780a86e25ea405713b8e6e08184a9002c4ee81694ea5af8e6e0028e2238c8e3a3948f3e3bb805604988665c08a2a28c89ae12a81ea083812e07580aa030a0625f04a172d383f526bd68a2b948670338a2a252892e1f087ca2058c3208688ad049ca8e01e8aa639b88661d8972e049486726b871226b970228a84aa07a8ae6285886621e961e2e696112b9ca2a20588a9285ca2a28c8a1526bd70228a8a321fc84aa07a88aa26b8a1760396722d383f6047a03926bca2a21d885e21c960504ac21680e41272a387621c5871222f89fa1fc97025ed8b4e0fc83f604a812628584aa))) (q (q (ReplayFast.packedGroup 6 0x46d967a0f5977946dc3da5324e6f2be861911cc5ee17086ca39b847227189b2502941a353447339b847261b86ca17b85c216d81260028a2e28c89b224b8d1a61d86ee6f0984a30b89ae51f8c6a3b18fd67309cca1bf854609893ee10c835202e83fe0144ec74bd931e19c93bd11cc5ee17085b62728126002895211c8ec60d38372148854609080b204281a20148a323cfcffe401831e41a44733cf8d1a11c8c2e6f04f3f17b85c246d8f3e506cdaa50651b739b86ca26c89c63538f3f17b85c2502447317b84721bb8f3e11f81253cfc00a64883ce5f844733cf85ee17085b6049800a272895237e83ce51584725d991b65eb545717b85c216d86ca04989ca254975e5ea91b70d38372148854609091b511cc9ae11c53eb2c083b511cc00a3cf8dfa0f393ea10684724fb53eb17b85c216d86ca04984ee272895210c834e0dc8522151824246d96a23df979546dc0ba0ed810a06895b937ec6ca13b977a63098e6106842a37e4f3f1b2800a3cf835e4fb89ae11c84313cfc00a17b85b60d78f3e1bb8ec53cfc5ee1b285c21bd8c2e5064e6f17b85b61b2800a1528e6e60f96065d7845e3cf4e6f1528e6e46d854e25489ca14a824215285ee17085b61b2812600289b224b93ea36a8c2e4fb835202e959a0ed84322958a6e29c83fe3258fd601453eb34e9bc146dc5ee16d800a3b1d78e0ef83da5f8845e6484e6f153852a15285ee17085b61b484ee60d970a3b18a321768e6e117979a15991b6515831e5784e6f5d480726188a9a0db8e2e3b0861137ed8163df96d9324ca3207e910244c8c530c790fd186cc2e70745df1778f8a10a96b117bc5ee1b2800a324861a151854e28b947236d8a2e28c98fa5e386c21648c51186cc9217b86ca28b8a32186947236d98fa1b085ba52193e9186c54a32485ee1b2800a57f8d1a18685d24fa86e239b8592581461b14a854a1b284ee28b8a320b185ba1b098aa5c69766621822a01c86e20938dfa18655ff32485ee0028a2e28c8db657f85ba1b098f957fca2e36d85d257f859263e55ff28b8db65848a2e36d97e1324c5ee1b2800a28b8a3260f984a1b08592160979a60d95fe152854e4fb97525c283c208a96565a2807213b8a323468c927fd98522a9836e38b8dfe3b0824e18683360c691f557fd4725a655f74d195df0c7916d56eca720e98051567d75259583de618559b01f80ba04283b605a9d75541cafa0ed5503252892e2be8c321f08b3d521c6e26354f3f0f698c117bc6ca17b8f3d51cc9c628b89b28148d4d1b2c61e18a86ca51c8f3f28b8f3e4d5867e4c3547328b86de5a243670d9948550cc67e57751af14785b11b2c6ca14e8a3228b861e1b0862a002859246b51b3710836d46bca2e36d9671314c3be5f846cb1b2853a5d946cb00284ee14f851e150971a62198f201c8c4208a8aa20db8e2239f84ca158984a0f683be0f598e65eb966a117cafa04ac0ba0ed4127049861e00284ee14e853e147854204a928a28c9432474412b28c8a2e1b1845e158812a5d998f25c698862a88072310822a762836d04aca3204a86ca1a3867a51c46cb28b8a32521867657d445f28c8a2e1b1845e7c59f1e04a95e9117d76663c971a6218aa201c8c4208a836e3888e7e132838e59197ad049c00a11791ae46c81260eb83aa5408afa02e9ef65b44127314854a14891b246b845e049800a2718a2e28c89b254186ca1bb85c23539409541d59a5eb83ce112843a63998ea54197fd566ca2e28c84467c59f1e5ea97a217695e5540c44e46aa02d53ec31e46151b346b8c52117812600294fa13b89b224b8522152854673291b256697ae63c971a62183ca0f38c4208a966a6399ff663680762358a9e31f51b328b8a3246c54fb28b8a320eb83aa2be80ba15294fa46cc6ca27189b217086ee35391b153ed59a5b451af16d91ad46cca3256e942e0c791b1506ca3247e91860c793c1502ca324fcd18e480831e4f251af4fc91ae164805639b53f316e93eb28c916e478831e4d151af314894e254852261685b1314c45e00293f2502960631485b616e941a0ef93ea1b88a3246b541b002845e31485b65028a2e28c86c601597ad314c00a117940a4fc8a2e28c8c520ef97d250686ca53e541b117800a5028c520ef93f25f4941a53ed7ae1139599314c00a117940a58193f24fa9746314941a5669765314d6c6314541b1bb94f9502d40a0eb83aa2be80ba506977a532c3e258f541b0f683d6540540b16d859201597660f683d6639940a59a44a301a836d117c45e28ba05661d405728b8a3204a941a01584a1117c45e60f85b6049800a28a8a2e6198c0a4fc852260d98761bb8daa61285da7c795fd46acb020eb445f16d96825e698761bb984a11795993b1d84a36ec6ee61d445b37d8ec5049d1aa049845a3469bc261d445b36ea0761164dbb46a812636e8d1a6f098f936ed1aa116968228a8a2e0498c0a5aa845a16d9599116ca2a28b91aa0498c0a3468dba5af985a64b98fa60b845a1b584a1) (ReplayFast.packedGroup 6 0x4b3607b228874a06981b21f087260146077483849e443603b243a03981cc32a4f260675eb9ee176fc85a76f54331a29431818c70e2365f7b1f69f79236c96e27e88d977bccd277b605b1b983da337605732d860672e8fba3f18fce3a48f463b8857e33783ce1b94f9f3678f9d5c6cd06367971a1ae8d8d814c74a22397513c2ca0272e4c8f6d099e613f9a41321cc8e3218a892ccdc7e2cc47ff3c287fd813c4c248260472db87ed80fc666780603b3d19e297dec85e20c5c371c09c35792cd0e7de4ceb3d18efa33a9e4a1de602f33386ae366602b33386ae7ae5fcb3338d89238c24a2385fc32aa8b317e4cc6a3495f8f3328d99757cd8e7578d997decd4e3209bb57dbca667d6ca863265e6f2959e6d2a0ca622a08c997d1dc660ed5f332988a722cd5b3f2959b3d5faca722a08cd65fa5f1f7c18b317c6ca6629d8b357c5ca567c45eeb06f88a5790c96e790585b33d98597b8c1067db5ed35e3973e13f98a1795c0a27955e772d78411791cb1678847332af8731788ccb2340867e7685df371f9c1d207ca5a2075db71519d8f0268385762c7b62d05d7711d94b5750c09a0de5d233348cc66ed5cf37c19c1d738c3aa0eb80c67195cab0b08961716cdae1bd564f05284111d4c7525935c430d3835610c5c2b1e79ce1708cac20e15c0b01e8aa61c58eee38c833d6f0cb5e2eb5bb32ab9e6e2cd5b3f29a8bad6c5d9027f25ae302c8109685c69a73c59fb32d8cb2539597b2968a7a325569b2f1969916ac0966fd45a716a85a625859633338d95647cc4e61459032978a7a2eb56d328996d153bdf6a53b58fb1f6885a2f19c7a35958f33d698df2169fe11facda61fa58db2b28385632ccb27ba47eb2f987e9630c69a276cda61bd47eb0da9f9227687ea2cb9e2162ec85a20058b325e89f231d8b25607d81e3ee58ab19e8289622cb7a2a2588731a8b2561bc67e787586721d8289618ccf20a2585b7248a0231a8d1d2c9c86e1c38b2628d58532b28c9960dc58612358278009ba22eb581f7299e01605c8767f8580f1a88809601c67e7e255e73f582e5520cfbe337546f195864a5794bd32f4946e52057ff1838c6e34957f713985b15fac70223189615f4d7a2216935d5f2cff20ce90695f0d36a2c592355edd0060ca90695ebc16a05d80515eac98e0979df15e8c85621b93995e6d0620ca90012dac65e2da579730d8c326c9578324a89460b9577b0a882415d7db161b89b6958bc70e2c59b9d24cc9327635613041962e584546f192946d5d4c7ce1f097472ac9bf55cbc0b201f810d5c6cd062fa8d9e362570b3f68eaa17d44d340b902a01440ef134877903ac0ea00080ed337ccde2428ce95c0ccb22808c6e1839c855b8cf9672996595b6cd667459e055b4c2ee79d56cf32d9d227cf56c70aa80f60b9482f26089fa1c38c7620b56c33338cc213856bf280870e21256b319386424c256ab29d83520d58a7e2ff848d51bc642193946d5a8c32e0cd91315a6ccb27f0568b0bb9f595a0cda27d1567b25e9db5129c65a12951bf46e91bd505d4163549f1934bc9ee34b567333c9ca159acaee6cf45af03185ad3dec2be791436b28b8f790cfc33e0da56633158a7a29b8c063168d9923cc98a23c565b340864e2d856573328cc27368bd6364564f2309c21212cc6a20bdd42236475f218874620b4143279814221240bf02f87921d7563f1f69fd558bca722988b3e5668b35238cc7a2384f2b25989fe31a88e33ca88e156ac6fe2a08a6226388f6730826e326559b22895a9130d94256684c267e83d665856131bf870226487c9581d06a0c98ff157fcb9206555bb28b88c61c09503333950156ac6fe1c0810626487c1567c8921c187027aa559b650997a68583c269d55030ab8961532dc0a7cf4d2f2598a35348cd222668d2d522c13e7cc548728d9caa35854732619ed2741473f0258abe1cf5457006801e079541b0c79f7904dc1367b8540b71684cd46dd1b65674ebb0098195024c0926b84e6f2ad80920e04dfb28c91ce36ec32a49a4c93710a0312b9c592253cafa0eb46cb31084cd17bc3da48245df2ad80860e045273788e31128c31a47344732a884a1049c3264d1400b00285ee16d8472049854a14995aa27291b5149c126152847217b85b600296565d4959e0f089ca5e6446b39f8eba184412711c85ee1b281261b4843600284ee11a983e149894e612841a17797e9253c5ee11a8db9149d6565d4959e0f0979a39b987511ac47217b86ca049800a149894e10c95aa46d846a39b86f5253c47217b85b61b2800a25396620f283e25ea98c2272cafa24b494f2728526151895214882420dc834e0d7847217b85c216d812610d800a13b894e24b8afa56e847e0688dfa0f88c9258b492f03083b50ffc4020ff95ba24b494f1b4841a25383ca58b964e5229659253d7965a8948a5e8492f2b983b5149c47217b85b600289c625389b224b842a56a835246d8afa2aa83b62cd801a00e95022de8b9a2a29bf6317852673251b7)) (q (ReplayFast.packedGroup 6 0x25e8a363d48f465b48ce533aca0a26382ae2308a2e33395ba2588742426933a25e886e27c8a3633a8f51426cd062638a0a1d88b1642694f63679be27a14ceb2638ce9776c86677693457afdf062cd5ddb776a0ae219933a219934a764810626488664d59ebe4c358fb27c98f97afccb227c897a6019ebe78860af2199335776c8664d19dda2199339776d71a776a08f2199349776ddda15885c5776c8664b9851a3678d063338d8a3e78bbe82389f225e9dd9823c8664cf5ddb2169e063d58a352f5cb8a7769cd62f5571b219971a4d1608b2c5a07b3409c7d5c6d71a2609d92219a0724ce886e7f88f523d19e5a487607316e92e5621c2a209682e55c6c8664d2851a2199d9281c896e5c6935632c98857afcb122169ebe4cf588781c85ba4ce93464c392e627e98060a79d9e2168fe64cf8e1a621571b146886676482fe718971a24d89564cd810622887ce1f09e662cb9f115c6c5ba5c66073718934120cc14e20c4f9f3418f9d7dfc13206556573418d9e2e296557d6dcca240898a38056575958d8d77eceaa17e5da32af9bf5764c86657d5d4f0268285751d2f61c392ed5eddf764f356cf23d9dfa732486721997b65b38b16260832a4f39e224c85c7f32c9da15edc32a4f0832a14696ce2c5876236797b64c8864a71f9b9217186ae4a784926c95c7f3678d0671f8b8a2cf57b7146a0960bf97b65e685ba7759719722c62a49a40a7264826a029585b0d6835216c56cf8258f320ca81065b3938224892695b3c51a1fc96ce4f04833089885220c56cf2288b9676555df25b8c765b3546f199946d3ccc32a4d94cdb0f28415248c89a82347f74c6885a4c5451b146935261687f61468f324cd96d24c3896e31a89fe5778e0e3e68f4e3369ff24cf8922621c2ee06f830219d9289577ccf627f8d1f7248d1d3ccdd92616851a1fd896e31a89fe04189923cc92e60ab85ba0b992ba0919d467228fc67534f3331a8f311fdc51a764934283087f622795de621851a61692e64cd9f5a4ae9f6a4c35f5b4b98cb627d897a82b921e3e58faa3a48f5a75b9ff24a281be4cf55df71a826a09b9cc67df95de2ab9f59621c2ae6b285ba1fd889e146985a40e92ba48789f631b95de4cd8d228318f99577c98e28188c271a871e041a08a09787c22529c3604c87e681c477f1d188561df47f761695de1469d921fd933a4d098864b98c6a0418f3332d8f311fddd92577851a4ce851a16e92ba4d087f64c3588727d897a4d098864cd5d93764851a45b55df616a0be14695de4ce92ba81e9349831dc92753dd4e4c3607b31b898e40f903a27da0c64b98cb681e9ee5831d03e40e89f625e82ae6b2a0c63ea8f5a28d886e21693364cf810606981b2832d7aa01460c7263921e0ab9aca31b903e40e88c23378ce23488b1232c93364d588a20418f8628b87ce1f197aa1d39c361c888ea73681327b860bf82fa0c3146934975bc29e1a09d6d82fdd92146985a45b933a40e903e25e89f6263a0ae3ea8f5a28da07b21b885a4cd933e04197aa81e60bb2af8aba73060b731b9db982bc5ba09b921e4b99d067968b123e19335764c31e616454f71a854e731585b1469345577c51a57756d32c5921d3ccc99227d897a7b5884a7b982461c2885276447f722f8c6e27d897a1fd48db7548b1652047f7754985a3ee8fca3d396d23cc8a361fd88d9238c9fe2386073226871e20856bf02c8051146e072078e09682b832a4be81e24eb896e27f8c6a76e8f9a7249cba4c841e30ca81e24e08656146826e71a92324d99e5a3e5a0b64c841e35af86560ca81e21b9a0571819321078c32a0a786563b481e24c882ee0c056bf2808cb60bf8b6a0caa0564eb896e5af9ed62129366091870a26481064f08932819c8a21f060571b882fe5e697b62da832a146826e48c926a4f09322263829e1958cb60bb8cf68159d3231884ba73289c25dea0b63e59e5a4d996c68195e5b2609e5982dc2ee0a781e20c060b3227822582be09616e851982acc6a72e60a72988051828ccce1ab9d5d827c1ae5eb60932a6836d81fc4ce290836d7adc96e7ad418b7eb8189029c7263f59fae7f480a580fc49248d5e5f2159e5d79ccbf680b451b81f851a81c4d232c58cdd146e0961468c6e0ca8d2280f9e723f78f463378b12197898225b93ae4e093667dfc71e0419f7d348c32a34893cd79cc6666324d2381f832a4f28d220ca93226e0df6a4be47671d99e71348c32a3488c9e1838c6e1b486324eb93226e289fe1929d526d78fce35e86ae1648ee26e0929e6a6844a1b94d23825a09a1838c6e146a092197889e0ca92323488cde2c48b164d9871e04187c5348cf9a7248d21826c32a4f060970c6832a46060930ca9381823c17e089608b7318c4b2ae8c49821cece38d608327d9ee725e9ee578acbea80b4e8f2439e29146e07e197832a0c693224f29182192860633d8a0231b97fe3f18fce3a38f463b8886633786e62c583da2c493c24d9851a0918f85712c8f67129cc981fc32a) (ReplayFast.packedGroup 6 0x248868216f83b626482e67c485c22cd84c21f18852337423316f85c204189920b986820a180320ed823608c88ce00f83862489f128148246584895a2d58d0e6ed8b962cda0e21f2895625289e92d5c5c20e19612256810626482e61a0828608c82362489f1223385be81482462848c9e3398b562288b7a1f18a8a2c49cd61fd9cea4b54b572cd8bae1f28b5a2d5894a2794ce704189921bb861a1f187ca22889566098dad1fdc97a7d58ce63ea8f5a38390b61fd9ed65cb92c9383c97a7f89401337d21683d923927ac5be29e8c5e1fb8c6227989ea485923a48b8cb6790495b1a0810624889922998a76009804a6fd85c225682860b9495b04189922569f828198b351d4ccb65cb4683337875222881061a097aa24885c216f8e0e41d9022009804200d909642484d1425ca862998b96326834e0d4835a40284c230b9ce9424ccb618990927d99031424d0925cb9095383c5be1708a8629f835229d8a660d681b606e8e0e43890d643b909e43d90fa43084be216838e6a24e0f06e85be17080260108e0e43290ba43190ce434a0d619a8cb663e90dd383c5be2e590e632d8e0e5cb907d439c02601080361344e0f43990ea43c885a5684cdf41886811d4c6820d3835229d8a660418b3613090091a0d6121a046db40d902e19b9005149c5260cf468304197aa2648e0e05d816a5eb9c36593826e83f86828278b9603082aa16f81062308992838821a1f39c1e59a9f063d786da7bd98e91a0c1065ea8e0e5eb81b216f964e09b817605a9c3624886821d48cde50892fa4f292ce7da9321508d40227c897a50893064bc92b21f68c6e28da0823d2891a79f542327c81062648cb683d88a21f38b12501c97a67b54034e392c24bb8c6e32da081337c7521a081065ea8e0e5eb81b2264964e09b817605a9c3616f892221487ce7e68b12337897a5008cb63398f963a4940621692922449225501d2962449229500d2f221692ed42dd38e21693a5337e0f24be47531a081065ea8e0e5eb81b2264964e09b817605a9c3683f85be2489f9a06a875221487ce1f080c22c48b66337945e511942252c93fa0e38c6e69e99fe0f59965337d43a42d89f631b8cde3e69c92754947a216947542dd49e21694951d4c10659389921d488a21f387c20308b122d9940250a946a50b94060e390b550ac97a27d8a363d48f463398cde31b9435500d45e511942252c93fa31b838e6ac475347d948e52e897a7f88f523d1946282d94491a0c99204197aa38397ae593826e05d816a70da0fe2489f9a16f88c2041899206a94021a09ce20eb8afa46d92391a0c2aa0538106264821a06c87c21c2923a4c095ae1d492a60a7868275b8e963a78f06386830226793a24f198ba4e2540316f88c204189925009466524942a0e3949a73883ae2be91b5526c21a06c949a52b885a42dd95e67d83d669c4e0f04197aa24889927b88226214a0ee17085be56f9f9a84085fe1ba86f21369faa8419646383940251990b650a838e6a34e0f16f85c27b88e0d841c5c283ec5be83e610373f813e70d8b5e2eb87226cf9c1e1f260ff37583862ad87c983ed2fe4f0a0f74f58cb68208c6e4b45bb304f841156fc10626487266b2826a23f9bb27e055a331ba081383d2fe83d95a256f866e38360f71a093de4ca8e0f33d82ee8318e0e3aa940e17d60f34b39f664c860ef04197aa23c8a0a0299f9a71886260e19f4d838d5ae73cdcf213055cb32c8cb657260d716f82a61a9831227892b248492d23698fd2835a0e249f60eb3f28f5a34b50bf3f18f467ad50bb06d81aa42f90ba01460a70d3a0a60e15b936c49aaa0f383ca0ef9b926659a42839c0862ad8385838c38e19a9aa9837c13e72b60d716fa0d64b460db23388c20a15e0f3529e0d835c0c23b982a628c83b60ea8afa06d847e0748c3e0c486f62759c6626488aa2e48b9a18e55e7263826a57960d331384dd833c17a08960c70bb829e19b8301763cd063679575156c55a76360c38309d7610c60c30269c2175ac98e75a44670e3846582fc06605460af15298d9823c3da80555cf23585165735f3b32f857d329c8c22328ca57abc6d2146491332d9d6d20ac91220a8f357a3ccce36649a7269830179cc7721c4572f25e9f3951bdcda79c4bd351b8bd13f4c6a23f4562325996215b1c2165cb564f26496c52dbcb6e59343ff0d483fd3fdc8c23fd5e872829e85776ccce7a35d932038c3d73fdc2210c4d2b33c8d296f8c8ce23284e13f4cda63f456d32cb96d11a3c68e780571b27d9d515b4cb2a2a255bb2319ead1d4ccae1d454f727d9c7123dc8ca328488731d9db91cbc72e23d47e31f8888679a4ceb333869a36548673538b8a328451b82388662e48519219ccea2199345426c9460aa9cfd1d5c7562584ceb219933a4268cea776886662c934133ac8664ce897a27c9dda21b8a3676488661468cea3d48f462638a0a1d8897a4b99dba3189e85426c8665c692b933ac8664ce89f22199d92776851a33a935632c886e)))) (q (q (q (ReplayFast.packedGroup 6 0x54f4dcf170920a06d9a26548838e346819e72b856254a8dce7699cbe54b9a8e698863a6a785e6494552f06d95220679cae1bb86f249499425c24dcf2d08dce6979aba1bb9aa210f9a7554ac1b61589645548d52e54a95321d49521689d27605b99d1687c1ba30259d3674927667fcb9249b59ef29e8c11677dd9e49459d349a927a49781b64919252340867a43c81ba49855933f88f167974fd732f8cb65644fc33f08fd604259cf1ac82be0c489e282859c309b88fd20cc2a60c481b61af477f215877e03388310e2dfd20e240ef25a870e215874603b59bb1ed88b566cde9e30f59af0a68f8165ec68619c9529659c332442595f0c99109527c0625274bdf1a699622f79dd9382c4be1829a821379cbe3828c4e67099f21459a99650c38e19a9a5a1799a915c2c38e5c257530e3975163dc33645651ab16491a963ac33649541e722881e5046c6a63f4811a2789e3562edd2e15c58270eb91aa3329be55d4c4be5c2c66a6a155bb011804e0be95b95a0caae325964f29b8b3d57ec64272d55f32828d067e94bb32aa8c162ec55ef14784dd578c81270a55db2ac9e3d575c98e730407701d9c311b2c22a1b255d30229e81571d11231b913d31fc8d601d822a310850631f55bf59884e5540cf7a2789e310aec2ba25848331d187da20c8801358cd0235854ff25e886252f9fd63c38f163d28fe228d899a2d854bf25e8cb226a89960a254bb25e94b331a8cb277a54af7fc8bc63d28f0e7299e261d754ab7459bcd529c66263e50f327c885a43c54a32049fd92b2cab67af455b2b28559527ca9679c549b32c8d65525c6622f18cb27c354930eb91aa7e3548f2aa8bad51edb866b784566a7545332c945151dc9fe31a9d3551acda680a41e334681e1119c4961195467030846e0ea545331d9e41510d4665104fbb23284e53bfcefe75f4eaf33d8c6e18384be32d8eae26797fe7558fba2439e093abccb617d9d3280e8ead513d46651354435109451519d46652f8c7a528546731b8c7652954636f68161510cc6a510544b28b9501511cd76258543b65e9e11426c2a242654372f1958550bcaf26f28b4150acd0677c40f303c81060b59e790e7c05e0e79c3e6eb5423738859e7114ef72f18ef6356540b3c39ca66f3891a356483b1d18839500cd0219c84be5c29d9d43ed8f67389aa943dc6ea1bc9b1143ccbc61f69c7a8014f1b55d8e1f2788f79269ca263c48f1a2498e1e26940cb03283b143bc8ca2584eb733d8eb634950eb0e38ed23a48571439c48a30f41833f596cd05cc1720608051438c2be0c450df19ea079435de8e333a03616c50d328f8a4e502836d433cd7a1228c09432c46e431cafa3da50c32ac873942dcb422ab823a14a8c4e2cd9f062628ca1427c93a16780c5362ce5a6f48e8281f45ab2ac85a9031dc120ed80c62584b6b1eb8d89049cb6a19781264474b6b2da91e1144c41a177450f144909e42d850e13c99d142ed1124b38326475451342e851268e8506687451313d851268950bb66b99b213e99b942dd09e6738502677509f145850a13f9b35425c02e0078109424cc46315855d383cc421324527018852603841e70799d95362cab22cf4ce72649c3601480f61f0416f1a98809029c1062648a061c79c6a22680a61f0825e70d816e7864cdf3418142362424f08a824d256c3c20f59a7d248c92225699be13d9a29256c50a13c99d5248da3e67884fe6ce47f766487726db468300680320a1964d08dc5c233781e604189221a0895a1fd817648c9612339824657485be57195d632d89920a1803208d88ce0b495d67b595da7be8b968384cdf079810624893821fd86822569612339824607985be3374ce7041899259382e60a897ad337ccde4f195f27bc93ad337c1767f793c633795e27bb95f9337d2fa47d95de4eb49eb18293291fdc95a170961227a86263379ee216f81e61fd94a9337dda606d8cdd1fdc7f65894cdf067a0c27ea809a2d5de7610c49eb07993c604182261709ee2214a0f908dc3b67c582351fde0f257b41e7256961207982a20aa97ae7b893d225e81062488682256961207982aa0a897ae08c82262149ee20ab8a363d48f464ec897a4bf888617092d108cc9ee27c937d079c99204185be079801a0b9809e08d817608988527b8809a0918682248823108ddc120ed8afa1f2423317085be08d84c283899422aa9c1e26d894223289d22759b3e32886265a08d4e1bb9df608c423748e9216484922e7bb9225079c5be1708682041892226481e608d8ba27689c222e387c61f2885224f9c128388cdd08dcaaa079423347e92d24f493da25e967a788931d079c5be170810626482e61a089227c48386079874e1f287c22c48afa21482367c18a2e56b923a08c89ee27c94fd08dc8ce0a1423367e9405079c5c20e1810624889920b986827c4a05209185be0a1803200f823608c86261ba86f20ac89ea22897521f181e62558b127ae8c9e1fd92d64e293de50393a24ed885a31e9b4527ac106) (ReplayFast.packedGroup 6 0x13cc4f217b981113cc4f25e483be48244f35fc920a0f5964a117859216197fa5fb86d613c85da49585b654e56a323288c62aa9e99584c8d66084ca73518ca557dc07e23188ce04b96bd329caba329496b25a9d29211ca2a24f884627946c71ae9fca1b14e872ab8ca1105cb4e11584163a183f557bc05a07d80e1567ccc670e555f4d191ab5a891820ce90fd427c76a2264ef331aa06138ace2a0db4c7f04b821a21080c25574917257909d20ac91620a484b27f8849226c07a3bc41ef08281ed05ec89a05e4b272a78c7d03bc9fa03b411b36981191b2c9f22c9448312091a9141c5061b24bb32d48bb1559c58257b54a308694a101dca9e01d409310a8091052c14a81155635678029212c96e21255572639e8550cc986742488725b8885199c66650c55330a99aca7ea4ef32a98ef20cf552f1af8ce21b3514b025873e2069fb67a04487121a03514bc52e08f99d9422d3c2416d1860cc9135415d2ce4588332444504f13f8506694472f281872d411d0464139a120f39a45413c3c60ef9b1d411daae69c83da67d501f67a99bd403c85a4524f570ac84e5103c01e1034f3f26481020b941ef08181ee667447b11e9f85384c5166ca4d93484838e4ac4d67359a09657d4d6747891520cd91f5356ca5e77943f31108b4e17983f1298cd063678d91287cc6231a952a44b49a71bf8c6231b8c6a409952a416490b146812500ac02a40d46db2f1866235941cf1989475013c85a27c890a2468a363d59bcd011c9f21f69c7a5028d5a3d2890a28d402b41e907241a89a60738ffe54b905600a83323fc403b32c953100acffe00a804e011803a1b68cae32d8cb2134908a1a68da636389e23de95551b6c6da40781b63cf46db1bf86da41188a225e87023cf8a1e4229532437867a2168b1241387be2e4898a42094b24164a1f22886fe1c187023699f4a7d487c21ef82162c48822501885a41346db21894062c5900d073d52e4158a62566906a25e90461d18862073908a32c86da40789a660181b640149a727c89f655946db32c8d0254c8bc62659e39073d59a411897a00a804e011803a16f84d232d81ce05b908227d85c2755a0d5073c02a013804600e84d240186da0a78746287a0c62698e120739fd554cc97a34098a9298d53254b95620a98a3200a8a72298803a17085be0e197ea0ed89920b88b3e5845563011803a369956158fc6a677d5613130900d558c11a07650bf42fa0a9349c60627f896e33d8c6a349552f558960654b96123ff552f54b903d581d7ca40f5563558907155cc64e51d5563411906a558905655ac9766378f4a3c3963d559d04e2e49081558d04e2e69015512c8c61c0898e5124d273499c9276c555f12181d92c9c9662c955570c7900554cd606401552f0cd906954ac98e670552327489c625849b326c89b67c1417b05e94bb03f8225469cb5e10251a32829cc1467cb8e62245532ae8a890dec09a1548379466c9f683a9ea5465c26e71a4ce3338869e4a850fb0cc912d338cce21a79285338d0fa1a7929e33886961a786a6170863e4ab8d0246592a6443897a2d88fe63d68b926059291465d2827678fda72492a64aa971a49f50fb338869e4a78f8345783324434e0b0cc915d338ce0a1ba869e4a9869e46592aa1a78f82457869e465897a43e8cb618f919a7808fde3d18ce231889f633c828a2149c7e2c48e9a52e86ee0a6857e15e92a24a692864838c3e2c583c60f38b524a39b0e6869cc61798ac22ee841a6b1519b1a786a64ab519743e8f821a786a618f86ee4a9897a32d92a22e2915e4a192ae483829a3409d9e71f8fde2c58e9a4a3857e0f483c60f38b96686997e03f838143ec6961a7928142cc96e428dd9e74788853e0c69e4a186a618f869e38285c24ab92a649f920e340897a6329c7e4aa8b164a8928e2e481e5382c69e4a74dcf65283ca67c456b15a81b6491456b15a920a158843637396464288f8238290ab369926d382c38e69b86f20ac8e0a0e3843615881ba8379a5a65084425c29aa613a8a6e67b50a34828dce1588436591838e6aa8f8319a9251373d20a15a863e1a98dce382d19655a829a3e08e9a3f79dfe6744dcf1a9927a18f920a0e3856a32f9d9e3f78e9a15f829a4698436482838e32f863e7678fde3a6857e0679cae15c856a0a684ba3d186a61588a32796919a46899d252e919e230898a73886ee0e3866a6a39a626aa85e61ba9a9d15acdce68981b6067920a15885c2548838e49c8cb615a959a76981067b8824606a96460239ed642a8e0a428875242c4e0b067810642a8d1a158805218e97aa382954542ad0aa832956515ada26170920a06d95220e3927232d8dce1588a3254a953a55781ba79689825588f963ea8a1e1d18e9254b856a632956a36986a67d490f915ac56265e856a591956a3ce8da65f6552f158857218f997a0ac964655a84da3699a8d54ad52a0e3866a54c84be54b553354f8982437a0d6555552f15c8e923e59e5a496552b2c595725578752)) (q (ReplayFast.packedGroup 6 0x633843a1419c020fb43b35d0975a5bd843a15083ee5e18e5a3a085050a5c12213b835e01a83b208a829509ec27a04884ee0a5806608a83b20f1975a39685423a085065e143c70fb843680d80765df43b34348d8a0fe429704884ee5c496f6150806a5cd8aa20db8e22394829601d973109ec27a14e971109ec122019827a08a806604884ee1338a4e0fe834b0938e610a5ce5239f83fa0fb8a4e10e84c6133856208a8ee65be427b3a2824f37d9bf901dc442285407301c974a093808601d853a708424f01c974a01d853a093842673d424f01c974a01d842660480725d2807614e893e24a9c0e1f28ca675098225bf964a01c974a01d853a70398021dc88c2235956d01ec46a0d2407701d8072024974901dc07a5fc80725d288c2093827a01d852215296fe5fb98220a598027959bd62e68baa4f493d631a93b10a5c8c2235931e176982a1bb97f909ed64a01c974a01e97e65a9824e09e837607c86d20d383b2604966a0a5981a5e4887e11283ca12c43b301c974a01e85465bf824e17097e60f882ca455429723288c62be9c1509ed7e601c974a48283e20f298125e48ab62be85b67a28381093d7e65fc807a01c974a093801a0dc8086482925659283e20f286d660497925fe8592541424f23088ce093827a5fc96fe01e80725d288c2148854a5fb98220a598027959bd62e68baa4d293d618193250a5c8d62c9931e1819341093d6a601e84ee01c974a251892a0b182965bf806614897ee0938dfe37c82e601997e601c974a0d388c623380b2014811e6fe429701e8072151974901ec8ce01c974a2309d4e5fc88ca23384e65fb807a5fe85da5bf84f64ad407b23288ce13997ee5fc97e601c974a01e85925e48296021809a59296fe0f284f6484429701c9c225d2407b01e96a601c9efa5d2407b01c974a01e964a0a0c086708407b23288ce13997ee5fc82825e4807a5f9814e492921273f83e2006950660442835fc88ca23384e65fb80725d288c20a084fa56398210a0d7e60f2828260480ce01c974a24f892a37598021f28772534428301c974a2308ab60a08e8676d980253596be608428301c8dd65d2407b01c974a13d84fa5bf855a608407702188c223385460b6828101cc0725bf8cda0a5407301c8076608829613c835e3298432205960901cc0726008076608807a6048296273893e26d892a60287be1da83b201f96a620887fa4d643b30d784f20a583c602c810d01cc29601d982201c88c20229e621d8807a6048a9a5f983da5f68e360ec8f425e4972224943c70858ca610c407701c807a6048a9a0a588c2145836e38c8df63bb807607a821608796a660288ba05998021fc82570229da101dc07201e98122a685160db807660083c609597920ecc07a60482960228e363d088c22af873a1d88081095c296022835202e810e1e8980a0ec88c62338296022835202e8052047807a6048a9a0db8e3237d815a09543c70a5808a23087f2768425757d96a5020ca9a0f18ad901dc07201e98122a685160db8e323bb8e2e37f8296235807501ec2962309ff6600807a2a9881202096fe31f8d5660888d6145836e38c8eee374807701d876204582c60954d571508e85020c8120a582da0209ae131fd7f213c835e10c829601f88c27fd980201e8aa6142836e38b8dfe20495f66b8835a0b1824e5fb481313c835e31f84320a588120879809204c29631f8cda5bf96a62309ff660089ce26d88521fe8822204937e1509611336c8c223382da020827931fc29613c88c2233807e08897e6602842e5fc86e231f96fe0b6827931fcaaa0a588c27fd98022a9807a232850a0db8e2a38c8d1a3bb88ba325982122ec8d61c6807621b93ad204c2962309ff66008e8657398210ecd5f607f96a50a5d7e6592805e0f597da3888e363898e3a3d08e720ec980a0838296606887e12a979210d844e5fe8ae66048a9a1dd97210a5d64a0ec980a083805e0f597da3898e7238d8f4238c8f1e378962a22e881260487760a58a3b12d88830cd80e9204d64a0ec980a083805e0f597da38c8de22308aee5a88352009979202b80e21d8876e43098010ecd64a20487625fa9812220964a20497ea0ec4813592805e0f597da38c8de220496a607c80e202b979228e98122b7caaa30c9bfd204d64a0f5821a2b7981220483b23099f5d0ecd812214964a01783d65f68e2238e89d2230981a21f979260a8afa03095060ec8c3a543859280b9512547951a27b97fa35594052b7c3d601797da38d8f422a697226068c7e5e48adb2b88b1d28ed6a67a5a01a60648131fc88122269801249c48660648833098b4121fc44a336429708383d60178a9a1dd8b1e28e887e03880ea2208ad62b78ada26187da0a589263c4883d5fac8c21d88772600880e1cc57db6eb83622a88a9a13b98223a198115f2caee5a8543b34e9439329c5423294e8723288c23a156bf23596fd13cd7e648284f260a86f249583da0ef83d66049792592845e16486de5fe553b1bc8635) (ReplayFast.packedGroup 6 0x2ac3b25e283b20fb80160d7923630d8b9a5db80aa48987fa5da43ef0ec80165e28c2e48d437734e8c950dbcdea12a435f4828017004800201c88c224f8942005836e0f2835e0fe841a2c385de5a3963230b943a0fb96850d7c00201c836e0d783be0f2963a2309ff65bd8b5e05389ce26d840e0dd8821103c8c27fd976a103948e5e28d3a5e188d64ec440f30b97890f1cdf607e81650dbc36e0ecc00201c8b5e1068ac210383810dbc01623097420f683d65f196427fd97b20db87fa5ef837730c9d890dbc4ee5d096fa0198aa60db8e323bb88c21c4871a1d897d65a08b422e5807b2e4925d005c00201c90ca0ec84b200080720f183b201e8376004800201c89d22308942005977e150978651983a216485b6366976211392464a692ae4a292a618a864e31a95a5005c06613b83da14785426248016646822a3888e7e3838562519407b0ec8376000807213b84722be84ca01e9465132d75a0f698bd01ec5621328586164975601e9761132c5620f685861649892638807b17686d601e44b312c83da0f5967512cd63a0f8977511cc3b200484ca54283ae11c84ce16484b1133c6d613c84ce5df44f30f5967e133c5b61139289132c00211b807111cc4725d6445b23288ce1169945131d24e49e868a47344b35d883d659944730f5965d116c35623288c610085510ecc00201c83b20fec35623288c62d78ac22a243b30dd800201c88c22be83b20f8854a646841a6f5926623598fd0ecc37600080720ec854a5a1841a0fbc8c26f59266235966d0ecc00201c835623188ce0fb437700080720d588c623383b20dd8afa5ca83e258c83ef02180ba78b437700080720f196320f883750f1c46e54243b35bd83da0ddd0ca5ca435f0ef83b10d2cdf63a24013000847a01c4003004851e004800213b88ca23385225d68f7e5d8827b16084e9005e0920db8aa26464003004851e0d7800200583ea0538432307926d000c0121478001093c06a01996f502ac8c224f892a09e4003004835a005812205389ce23288c626d824e5c982022d497ca5ca80aa1fc88222af8a8a2b48b025be843a0f384aa8038e76000a06902ac0120d6801609397ca5c983ea05388c224f892a02a87fa5c7827b768873202287cd02ac0aa55f8c1a5ce424f004835a005812213b97ca09e990a14880665db824e824427b0048016080835a5f2806604884ee0548dee6f4827a62fa092148975909ec12201982020548dee6f4814e13b8f7e09e834a49b8c1a82485225e2434b0d697ca13b98e214897760d883be12097c509ec3ea02ac52210c4013005801204883ea05388ca231970e02a827a623820282f8df639e8b520d284320dd834e2a297ca2c098925e7843a0f384a90d2d89e0a5cc1a49b427b00484ee5c3801602a987a3df9882627884230a90cd02ac066048824e02a40170048122005989609e970d005c52204880165bd977e09ec0660d2401705383ea00584ee00482961478432230852a09e920a0ef83da0f597d65f196427fd926623597b10a5c122625979e5d580760ef8c91005c27a005801204884ee0198296148852a14798c65d698ce01d8aa246c4297048989661e80763969bd202ac4ee14e85425d580aa626427b004812213b970e5cc8076148852a39696f65cd9bd211c40ab2a8836d005c01213b8f7e0059882164847e591401723288ce16184e9004c012179827a04884ee02a96fa0058436110a0365cc427b04884ee486827a125849282f845a184427b04883ee3e28e6212795b102ac4ee00485e6048843a005c3ee3978ec21b88611004c12213b827a17c801201a80165c4971615086ea5cd8aa20db8e2238e8e5201d973212096fa0ef843a8028a4a122839615886be35e9739005c01201a81220d184ee08a829601d8e5a3989bd23a083620db83da0ef8a422918aa2132801615880aa0fe85420f143fb5e9950662f43c764695065f5429700483c601a812213b83fa01a81220f683be5f197a635582965f543c7004806a09e85f204884ee0f198a6150829663b43c700484820f143fb093a0310f1c06a04884ee631854264982972a8836e093c24e38c415b2ba8395004c1220a583c60fe8b4e01d8e5a3988df6048834613b88c214e854a5c498ce019822a00498ae79587f2056880e08098b5004cc423a086fa2a780163d98ad200443fb09e85f214e98a612098c50f1c29609e85f2048975a5d885921ba83c61af83fa1108ee65df43fb2b99776354846a0fe977d11acb4e01d8ad63998ece2f243c711f97610a5c27a04882965d0975a5bd8542019822a5e183c611a834a5df446b17c976210e848a54b83fb35e97890f1c43a04884ee1588e0e3728e463978076802977e292966a0e583b30f397750a5c27a17c812213b853a15297125e998ce08a843a0a585623838dca3918e5e01da00a6318a4a59a83960f398bd0a5c53a5e9806604882960d2c34a01d4297631843a62998d235e848a54b427b048827a0a583b214e854a5c497a6))) (q (q (ReplayFast.packedGroup 6 0x484921a485875248f481353694e254594ee4fe47cb31a86c91cac65a7bf4723738a04d1c6c33a44246d712486e5195ca9a0f79bad192d33a4e0833645d441704883c2105463b2ea8255184c59625845f35829991154d1be46e896625c91c114acd123458bf67e744f715a924d0fbdb620fb9b39132c3520d5848d09dc4be09d43ef17c9add09dc66a0e398b9093ddfa3a5422f09d822e09383ee4ad916a4c8932a13285be4b844cb25e8c6e27d8cee76e8d1e3e643ef093827627883ee13284f658f852a15491da4c0832631b971a4458fc63d1924e08d92ea3489215154c60a33b84be1d491fe0bb866e17d8eb214ece1a831452b4f19b8247d44fb0c9911513dc4ca09d83ee08b9182459875246244cb093822e278869a3de84ca3ff8ffa4549186369946a2f7915e29586764558f6a6e444cb16f824d0fbc24e08b91620fb824e4b592d248489e208b916258f84f6132927d13dc24e40890264b3827632d8da63458cee26f86a22fa9eba7e786f624da0ba17f92ca31a8fa1132d2d647589123a490ba4928f9608d9e5a4af43ef16f92b1093c24e27882764c392ba4d393461d492e63de835f24291e10c0c31e47642930cc911908bc22e0d792cd08bc3ee132835e09d8d1234193c647d93220a49f6a4be822e79b8c9a2ab83024f044eb0c591310c0d3220bb906a4188d12369946a33a929e2ef8be619d939a0c08e163c5926a66c88527818b9a4e0422f13a84ca0d782764c893c647d9f6a4be869a333829241a90620b18d1228b84f670b93c2369946a2f78cea2958be608b893a3da85b113dc2764c893c67da92fa3448d0626f9c4a240898a4d993c21a682ee41a90623699fbe2f78cea4a7872a2ef8be619d93824e697a220e44eb0d782764c893c6182898633b88e24eb44cb0d7824e4d1435f0b1827609389e20d7934e4c392ba1d492e63de8d650fbce1e0b185cd0d7c2c60c785ce2788f7a401900247e8d063698bde6308b8e18e4277341827646383ee0d744730c792010fbd3ca34189e20c78f7a48043b30cc913d0d7c5ce09dcd064cb824e4d4835e278963e48082761a693067d993dd09dc24e341935209d89e258f92020d78cee16f93de4cb93065a285fe1bd427734189e2093935258f92020d78d1227489be28b8d6a4f793ca25e85be4f78a264cb84de4c1829e19b84be5778cb67cf987e4ee8e9e26384720b49cd23ce422f29589d226f8276730803208b872279e435f34192d9093cd0609392da093835e49f83b213289e21ad9df50ecc24e0ddc4ea4b3435f34186d218c824e005835e0ec837610d8d160fb8d726e19bb26b784426c343ef132824e4b383ee13ac32a47544cb0d79be90ecc64619495c10d7c9e23de824e4b581e2475424f1b4824e2788f7a171424f093835e13291dd0d7c3b2093860e34186d218c84ea35c84f60ca91fe1d491da1ab835e47444eb0ec824e34186d218c8d1213a84f74f184f307891f513ac60e0ca91fe31b971a6d78fc63f398523d18ee2472a05a68b44cf477832a4c8440f74f82e50ecc9e20ec8f7a10386d2359424b0929181116d2521919245103c24e116840e132c1e24ca44732639c49116c64a103c9e20ec8f7a093860e1b486de1038c6e47f440f34186326c28d0618c8d1226f8c9e32698522b18aae234898e71282da103444f6889b31103db0665b9a0a6bf87720f79c090ecc63e093860e34186d218c8d1227884de0ec840e57e9bea77d91d9103c40e0ec91dd103c63e1b489e20c482a617243fb3b99a9d0fbc9e277d43b3195864a4b843773608d6e6d8424f34180aa1b48632344932e09384de4c1864212f9b2e35c9b39093cd0609380aa341932e4aa86461b48632345835e35b8d726d69bb24aa86466b484426be435f3459b621648d826ec9479093cd0648f86ae0938d06278835e44f832243892010d7d32e02a86d218c81b6480864a09eda926be83be0f383ca68b9b568399981093c6ae341932e02a86d218c8586093920209e851a4f7427b341932e1ab858609392020c8913d093d23e06d846e44f849e6be9aee17c9ac102ac6024cb401718192b5004c8ce3ee400300080720d780121078d3e54e40130d783b2004827a23288c21578aba0dd401313b80160ec824e02a83623898e72000807200498a60569bf1004c00201c8012056c43652d401300080720ec835e004815a29588ca23094660dd9d59056c3b2004800201c8b5e0d588ca2318a8a2ae9d5a0fe40130fb84ee00583b209380aa0d88e2639c801224f89422c3815a5f397a61139c25056c3ee13b80160ec824e02a83623888e3a0048446103815a0e58ae2645440f15883fb000807200583b2482845a48343ef004894227483b20d783ee34e855e09e8d9a30b88ca23384ea16d8dbd09ec8ca23382790fbcc2e2aa89d223288ce25083ee1578dae09e8d990fbc8ca2308c950d7c35e13b80160ec824e02a800201c83623898e7263486e252d8436701435f005800201c841e482415b1128159) (ReplayFast.packedGroup 5 0x25385c22b8802216f86f618f8b922e5837e0be83aa4829cea31d9cbe13799b62908b1655b43ab4829582554955a55e958a27c9cea15a897621b84ba5048a360a78f4a3a4857a15c8fd60e3980e49142fb2e5894e0088daa170837e2e28b9216f86f62b88d4234c82fa29b8a7229d8ca228581820ea91b648243ab5ea898e2308a7629c837a0898c1e0ea826a7e687210eac98e5b3893279982e6006801e2c382a614d418326382da060437b26388c27eb9f7d0bec37a36a894e0088b720be8c1e0ea8bee1bd85be2b986cd0eac6f64398c110decdaa30f894e16f8b96170837e24b821e81342fb36a9fce2e58b72603894e0088daa558816e1bd8a2e2e28d422e48ae2170837a6f9893625789422559dd67fe80421fb82fa35f437b16f86f60de83aa0b682e203c818223d43ab30782265158fb10decd86065cc4633540f30b880f1008c0221898daa25386ea16f82da202837a482819606d844606a8a4d065c4c666590f60f59a41008c94e16f8b922b886262538daa34d8d4a2b685c20df840628989d206580224828a5e22e86ea2028aea06d819e0ea9d3e13044073528d36189894e36a85c20df8ae24828a5e22e84066f884de31584da29b80320a8823e0ed84c24fb82e2258884603c48bb1898b922dc8ebe36a95561cc9542551953e58b9551101cdaa2538ae229786263528d362b685c20df8b721ba880a3238aea06d82b215a819e10196464299d3e22e4a5f170862673d86ea20284464928aea1378a5e5934aeb1318c8d111c1b6837856a11195252b9c1ba06d8c112b8cb92253823676a494f2e5894d2b6c02a28a81ba56e48bb08984c2307848e22e4023136803e00895fd2aed14a1f14197006802e065497302b8ae23dd44e327484e1253c9722ad444710d894e1119ac669f84526c444471119aaa10f9a61111c43a1119ae51c0c7021c1884e00a4ab713da0252abc85a47b40ef4bb92ea4bc80ee4bd4a4f0ea84c1291c31e472496b27e8969290ca0a3428c823534a270108eb9285c8922f849d300f8022065497325c8b961a5a02526dd17e47c831e4eb44d713585b125ccdaa1bd86267528d1a674a02524eca6e33497f524ad2060c791910e2c98e2829c0e0e291a1249cb523058c01240c48654041df02c81de07682f677d9095238dc6654248c72aa9f1d22ec8ba53094c619c94cd22ec8ba19e866a53948bb537868653c4813472923248e82fe346832a0c78812810921d20ed2320ca921d204c812)) (ReplayFast.packedGroup 3 0x37b10ca0ba6f042fb00592b902ac60e02a401700592d9008c4e236a894e00886f60be8c32101822616f89ca2b88b8a2cf8b96170837e2e4863e48295ae0de83aa73a8535138c94e0be8c3210182262b88b8a2cf8a6e2e58b9216f85c2138437b2e28b963508d320de9f21101c2fa25380222b88b8a2cf8af629b9dd22e48daa17080fa0b682d60b889b254896ce21942fb2e5894e36a85c20df82fa1019b2a69485ee6e944070be8daa0088b9625385c20df8ae216f8b9248286f618f83aa1018537552954254f953621b89f22c5844732d9405101cdaa))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14524141822477),(2,58550957),(4,55404723),(5,17341484399156),(8,34020360849),(10,105667),(14,2292092597885236783),(17,2292128676281622093),(19,8192407150157),(21,29980974143),(28,55399466),(29,20493315102218),(30,34020350028),(32,24753123380773),(36,84621),(41,7508385767961233),(42,33839938101),(47,15833180768905),(49,4439649723683007655),(50,30922333351),(58,9293627408785417),(59,1959073029286425317430),(60,2273100658112838574729),(69,26883465353),(70,17555863723679),(73,50412688),(74,30917873289),(76,8811378329066123),(77,45700749),(78,4476745896717849),(80,4512023977606617242),(82,27702433451),(85,1804118820294498826),(86,87599),(91,34291942047),(92,3699789372880132742),(94,27567399557),(96,7755226541011593),(97,11841665309322),(98,3970782161124006538),(100,27425579149),(101,17487963212982),(102,4511425704497862283),(113,7296518385902724),(114,6837815878689924),(115,2292234983697578031),(119,14181759262857),(120,16808968735),(121,4348661491250307681),(123,27953996297),(139,66975412),(140,28507685469),(141,13838564274833),(142,64317079),(144,12252775786643),(146,10458267675157),(147,5606774698519843866),(149,28507736713),(157,1126334332071501910554),(158,3429362770556516393),(159,28501422229),(160,47270537),(162,1173570163732780195902),(164,19352810521),(165,67493548),(172,49888915),(173,12599998097555),(174,595841864647958121852769412),(176,6838365632402564),(190,17343125158452),(192,12528176622617),(196,25543128214),(207,39209685029),(208,34556985024),(210,157453),(215,25811284544),(216,20073077033476),(217,4582423495455047223),(218,17555867407561),(219,18492127989776),(221,24200643124),(222,610434014082128320308529292),(224,30646815364),(225,30648912516),(226,8916307591383705),(228,20486200776205),(229,10351222040580135),(230,10351220965264902),(231,1840990801406741001),(235,30917876903),(236,17336668045849),(237,30917873286),(238,15829952974470),(241,27841601477124),(251,4618383992321243195),(252,10492578945065515),(253,20492643227146),(254,9023648490354726),(255,1144918902468562336425092),(258,31452124839),(259,1021823418201088482419338),(260,31452649098),(261,3908425483557385),(273,4264468891607095),(275,2143251675183973431355),(278,23399006783),(279,31320526473),(281,5444222898795205137),(282,2273726899630396938),(284,17338547094041),(286,122539),(288,62750375),(289,122535),(296,23126901273),(297,13215379258935),(300,8177296181584425),(304,15965241806889),(305,17479219887167),(306,31993716387),(307,41452090),(308,6413607321012278),(309,4440104917056171155),(310,24474904210),(311,32528492723),(313,32527967890),(314,19352534553),(316,10874486308929),(317,13287331806865),(318,12526297574431),(321,21043878585877),(323,8597929985124405),(324,31317641865),(326,25807876639),(329,1299467168106156550),(330,2365785760026263641762),(331,32932980379),(334,57594899999),(339,28642218677),(340,55652441),(342,64309909),(346,13285986214455),(348,21311373730854),(349,45166623),(361,4006810751191576243),(362,16040145816205),(363,17626477186711),(375,31317904009),(378,3810949247288091113011),(379,23112999461),(380,9021243297921032),(388,4439367835580989111),(390,67490534),(398,17414533503625),(402,27430826060),(405,20080189772292),(407,37782047),(409,13218600484383),(416,14595554095751),(419,13449174320438815),(433,4620498492505021598),(434,7984500742729),(437,11263474171665961),(438,13449173369913903),(448,62496963),(452,11406618723912196),(453,11406619797654020),(454,23123247681),(458,1173569424516829970999),(459,14872049166469),(460,28507738309),(461,15695473642116),(462,15696547383940),(463,55675533),(468,4406374602403381),(469,4439684908055109270),(471,11759152459977801),(473,293118248518866041833818646),(479,809133301056243903325573700),(480,5912387943879447048),(481,5912985871642284561),(497,15970888681608),(498,4406374609230409),(500,74784054865502219011070316880934038),(504,31998188233),(506,4602165305551717026),(507,16108059989642),(509,4618595092899598908),(511,14959691087254596),(512,5984022775561750540),(514,34291942078),(516,24469109288),(519,63035113),(522,7516304312079519258),(523,4265429349732917),(524,4582425149175313041),(525,22967090191946),(526,50352159),(527,22967089927238),(530,8606205913668),(531,16383207118022),(543,20218437193225),(544,4759219047132831753),(545,25854785908277),(550,5232362016805),(556,16524807344272),(561,4331668885742391446),(566,1155105334545661848105),(567,11969020535539732),(568,4006810747964042377),(572,34017225417),(574,17418832654996),(575,16796599290004),(576,34273578655),(578,25811284511),(580,10915477798539807),(581,15835331120791),(584,9020142450190389),(585,34154074798),(586,17475993402465),(588,26749511816),(590,4168023686254242962),(595,17418424758417),(598,17614476954121),(602,23380213668425),(604,970258039749507813892),(616,24202298038857),(617,13420866105973),(619,58530441),(621,28495654996),(630,17555863731388),(634,16808704565),(643,17416687291012),(647,1811046918475095534096),(653,24202299093072),(654,2808664318248837193737),(656,17626206939836),(657,21231849497),(660,7335878509758284834),(664,17557486951614),(672,33887192756),(675,27833538974724),(683,7258851368016414),(685,13287331803281),(686,8177095005510280),(690,4331668885742373526),(695,61186727),(712,213845),(716,4620675245452675272),(718,16524007542949),(720,63034056),(721,16519559434782),(725,6626642404382858),(728,26267917808190),(729,32936921749),(730,31333124745),(731,53304491),(735,8918307175761058),(743,2254473557982238286980),(748,33885639340),(755,12885122159762475),(756,17479216169535),(757,2356526008107134444706),(758,16592989691590),(764,2365785724841891552930),(765,4602202692570930850),(770,17487022103726),(771,32123737738),(786,33888791220),(788,10464713260560),(791,17212950832818),(801,4566279105339288226),(807,33887201460),(809,64333501),(810,22967090191945),(823,1211282345797490882222234),(824,25954172462),(825,984109663875323186975876),(835,8918925657080994),(841,2256065245587210811),(842,26130479626300),(843,47270111824),(854,63824105),(855,26267917806654),(856,26267914632251),(857,50412696),(867,17626477227198),(868,12531117612583),(869,17626476174526),(870,17557085609150),(878,45122079),(881,203559),(882,204595),(883,1736990112672209195556),(885,51734693),(887,203529),(888,207625),(893,207629),(894,58546241),(896,27432946341),(897,215833),(898,11977615498257),(900,9023973933206037),(905,201509),(910,199463),(912,1803695023394660356),(915,217897),(916,199467),(917,201515),(922,217903),(923,31317904013),(931,50497644567),(932,211767),(934,215863),(936,196407),(937,211771),(938,213819),(939,2256061597810978357),(941,1155014416064855172122),(945,17483249002559),(947,208751),(952,222017),(953,62745767),(954,203589),(956,11971292707461705),(957,2292129223755469871),(958,215881),(959,13272833956532753),(960,58491432),(961,213837),(962,13378666917823035),(963,211791),(965,217935),(966,34426678943),(969,196437),(970,2256100635178203156),(972,26862453279),(973,7516303143849202714),(975,13833189533829),(976,208745),(977,215929),(981,16655662016159),(982,220001),(983,16522650639912),(985,7155734524663464994),(986,60382375),(988,203625),(990,34273574554),(992,11977627845166),(993,8495403609958545),(995,142093),(996,3501596492101915268),(999,8989433311101073),(1000,2256100638004920892),(1005,4439367835568378503),(1007,195449),(1008,595841901650061528238465161),(1012,17557084275375),(1021,2309849961116699009165),(1027,4330713531571018256),(1031,4620282295089391124),(1041,8177090298945577),(1043,9023988832691733),(1045,24199110708),(1046,32252174433),(1058,62992528),(1059,25544123439),(1060,8707264019253396),(1062,1182643179314186465122948),(1063,3699935565598757),(1064,2292091978464914997),(1066,34560901804),(1068,4476741735968309),(1069,8636695167214771),(1070,24200683572),(1071,2256065243976598075),(1073,61168807),(1074,61167271),(1077,4602480794249288854),(1078,5588725115503012374),(1079,4476744293709359),(1082,11298451443179049),(1083,8672084219759766),(1084,2292127780511710255),(1085,25953598512),(1086,14587881891865),(1106,8177094602594952),(1125,14664815962777),(1126,4404723729856053),(1127,8531210360412834),(1128,17418833472196),(1129,45176487),(1130,39919681),(1131,4438240076619926678),(1133,15972892217385),(1274,32125832838),(1275,15972892756009),(1276,33864364156),(1279,25915983165488),(1280,4472546357176858),(1281,4265431905122384),(1282,7444423398232464973),(1283,24474873907),(1285,12530340134463),(1286,20438893087),(1287,11978435248686),(1288,4006810750383381671),(1290,17626478010601),(1291,4331669505022986902),(1292,13237930111298073),(1293,8458428632325679),(1295,12390737668121),(1296,4547099902016285214),(1297,2375008110893843709590),(1298,17552106155673),(1299,4547099902016023070),(1300,4476742682307092),(1304,22344033899524),(1306,17555863727791),(1307,2356327461936969899682),(1308,4476744286105113),(1309,4477021452532796),(1311,41496696),(1312,51168733288),(1313,1173569882257803485246),(1314,62740651),(1315,17349581853388),(1316,8989220301003943),(1317,2292093078384443951),(1318,26267917540414),(1319,22279223282185),(1320,54889101),(1321,2291987043023356463),(1322,13483184410630726),(1323,2291987044768715311),(1324,4477021453331006),(1326,14320667007109),(1327,4476743352096318),(1330,13272831267465759),(1338,24473325193),(1341,13378805574976060),(1342,32252150303),(1343,4476743351833150),(1344,34288004767),(1352,17281662946454),(1354,16796192172697),(1355,17480430476334),(1356,3843905729190507153),(1363,21244199482),(1367,25809723488),(1368,34288797329),(1369,32530856627),(1370,13039868489),(1372,2292234983697578043),(1373,17626477194911),(1380,26334344288841),(1381,6414430459685935),(1382,16588422853265),(1383,4457805617201508002),(1384,4406377430949941),(1386,17346891974297),(1387,15346766516265),(1391,2356290586101800590482),(1393,8878850631330320),(1394,8949361646300724),(1396,27432946313),(1397,16797136160921),(1398,16039071025805),(1399,4263158111562271),(1400,16039741299332),(1401,15146913442949),(1403,4758656093816885766),(1404,2365785831290912209058),(1406,1755833661215256374837),(1408,8458432946422353),(1409,51216528),(1410,53549705),(1416,23380216818196),(1421,14037734197265),(1423,17549412349081),(1425,47799463),(1429,8989433307692194),(1430,26267917517371),(1432,4602237942708659886),(1434,122601),(1436,26267918565943),(1438,4263986241497620),(1442,2202018058281445919),(1446,2292234987864366639),(1450,8953350883729059),(1452,17479191789115),(1456,17556665624210),(1457,52501129),(1459,3970782161138690180),(1460,4367979984651125922),(1462,2291987936511302206),(1464,25924320133691),(1466,34560663617),(1472,2292234982623837237),(1474,1755653094604706176553),(1478,13378667594151477),(1480,12674015933009960),(1483,4406377430939189),(1489,16040145816196),(1492,1755653094604706962985),(1495,8176268602280001),(1502,12252776573075),(1504,28360124552),(1509,32401313840),(1510,42810433),(1514,28628559496),(1515,3500891359399975558),(1517,4579921135434230303),(1520,32264745577),(1524,14183081222733),(1535,6849877880154915381),(1539,34291942063),(1543,26199199117886),(1545,9024756726193319),(1549,8386961866579626),(1558,16930540701334),(1560,1173624206928308641854),(1561,600867923831183459515409),(1563,26267917514271),(1569,14867740567176),(1580,4263986240721461),(1586,4477021453319221),(1590,32930613892),(1591,24202298039885),(1594,25814942233),(1596,29493697748557),(1597,23125344833),(1598,2291987043023354927),(1600,33886691532),(1607,17350238758565),(1616,898986693980575511633449),(1619,20145011431940),(1621,23117222473),(1623,23123247647),(1624,17626474052791),(1625,23123247641),(1640,47273637),(1643,10915890115400217),(1646,8460289044455561),(1651,8989358008655519),(1652,17477874295420),(1655,51316325943),(1662,17479206497832),(1663,66427564),(1667,6696314800198183),(1669,17626477200055),(1671,8953355308711569),(1682,4620285322802012213),(1685,32265819813),(1711,31326309001),(1714,14657823253125),(1718,23126917649),(1720,20438913668),(1733,17350254500020),(1764,9020280158059561),(1768,17556546639550),(1770,14038809516682),(1771,20079519484420),(1772,61430955),(1773,8918307172866722),(1774,6625946055496231),(1775,15695473642133),(1777,16524812852395),(1778,4439755275991616150),(1780,203557),(1781,51730597),(1783,153357),(1785,17626478013678),(1787,16178931147930),(1789,15696548432516),(1794,5782117830693),(1798,62771912),(1800,47270532),(1802,16039743163012),(1808,25278367372),(1811,87693),(1812,4439755827360402070),(1813,32946377446),(1814,8954180081646780),(1815,13764335571590),(1816,34013014681),(1817,8142874722520726),(1818,28642218644),(1819,25543126155),(1820,13378805574973500),(1821,26328300025904),(1823,4476815299096638),(1824,29712019103),(1825,2292234781706976316),(1826,34006723168),(1827,2898338761752727808538),(1828,213885),(1829,8177645703238280),(1830,4439682704594263702),(1831,26267917774367),(1832,26267917779511),(1833,211839),(1834,595841864647958124672128132),(1836,25952075418),(1838,13378666921755195),(1839,24474904213),(1841,32805067465),(1842,16797136956052),(1843,16796599294612),(1845,34289608370),(1846,8989294401258658),(1847,9024755789545110),(1848,7825802244218023),(1849,13483731744220182),(1851,9024618089248923),(1852,1135419442991122282516521),(1854,5912916810046411272),(1855,6627054722816132),(1856,16524007018663),(1857,25854790905911),(1858,13237930111316021),(1859,9024618892720309),(1860,24206058500176),(1862,8989020060222626),(1864,8918645935528610),(1865,26267918560799),(1870,13237654822890037),(1871,3500503712831706249),(1873,7473130102884918),(1874,34291942071),(1877,2256065243977381429),(1879,4602555294621465775),(1880,1968078747563299769476),(1881,3843905110712587398),(1882,16797136153241),(1884,3428580797670252073),(1885,97963),(1886,17557486919327),(1888,21314999447078),(1889,11302300674706454),(1891,17557486923423),(1892,9023792653376197),(1894,23932512403),(1895,51304494647),(1897,13833995626641),(1899,25854794568233),(1901,59853461),(1902,25854794051639),(1903,22965345098310),(1904,3898442266683978385),(1905,3500504125148566660),(1906,6836922119430788),(1907,8599498025885717),(1911,10915272581729305),(1912,4477021460677180),(1915,4169151857939541654),(1917,25543128217),(1919,26267918564407),(1920,26267918594622),(1923,8916930101082778),(1925,22963063395401),(1927,26267917515835),(1928,4476744293709343),(1930,17557084270255),(1931,6837540997368964),(1932,17557083483807),(1935,15695473642125),(1937,2292091976854295071),(1938,620166903853462719644654242),(1939,16524812327084),(1940,7085755209946246),(1941,28507736741),(1942,25854782762537),(1946,16383207118025),(1947,33887211188),(1949,45700746),(1952,27432946308),(1955,17557083487415),(1956,9471478259026436),(1957,62759591),(1960,25855600683096),(1962,8988604248200390),(1963,19493323295),(1964,26267916727855),(1965,25855332248661),(1966,9024755802143919),(1968,3908838338076682),(1969,4476738245257750),(1970,13484350219510806),(1971,8735306836505),(1972,9022547631876149),(1974,20075359522853),(1975,9022548977731637),(1976,16588411839116),(1977,4265433515735120),(1978,8458639104892561),(1984,7332601490144943),(1985,8213862748890262),(1986,41775035959),(1988,15696548432533),(1990,63034019),(1991,2217814681019461767318),(1993,2292234987866715701),(1994,4477021455676981),(1995,18498971519492),(1996,63034051),(1997,8606197247508),(1998,10915891057019926),(2000,605569995123468698621129866),(2001,4006810749037784198),(2003,12942660946060),(2005,34139075191),(2006,8600133716494996),(2007,16524807346320),(2008,44908177),(2009,8322989976095),(2010,4406369501080095),(2011,33887185059),(2012,10915891057026070),(2013,4476738245257759),(2014,22962928651281),(2018,1173497366922792041531),(2020,6849877880154925628),(2021,13378666921752635),(2024,4620072972751502383),(2026,6838846670840452),(2027,15147331820165),(2028,17555863730335),(2030,27702433418),(2031,1211282128461696308429972),(2032,32273452232),(2033,9024748270479539),(2036,15147331832453),(2039,4600510672747176580),(2040,24202298040397),(2041,14045668525700),(2042,4620674419198098594),(2043,24206058496073),(2044,24202299088457),(2047,16520779501705),(2048,17349583161548),(2049,13449173906783279),(2050,10492233734966797),(2052,14389802781321),(2053,20079519484429),(2054,3912690521098765),(2055,3908838338076685),(2056,20079519484425),(2057,45169816),(2058,17626474835631),(2059,17557083483823),(2060,20073077033485),(2063,32229319215),(2064,25951490072),(2066,5496927571111316484),(2069,16802415165),(2071,4367592540481346210),(2075,62771935),(2076,13218473082934),(2077,11976533369390),(2081,188197),(2082,2292091976855090729),(2083,10281065629633037),(2086,62947871),(2089,6344545321684100),(2090,6849877807541289531),(2091,64309892),(2092,16588946610312),(2094,30793642197),(2099,14321203875973),(2100,32931145907),(2101,4600474594617620020),(2102,28367202948),(2103,45701291)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26710,get4 s26710 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26710 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd97223db8e260cf413768f9b0e2fc9b6e2a98c3222d876221483d6053a022702889a38889ee34b8e3a3948f4e3c1880638787de6e1807621f9ade6a7846e04d45a3168896132ed57e2169585319d00e4514b1b10e8ad71219a9d25cc15221d81611c5c05a37d8de225c815111acde2054800e03843476b78346048871227c821e3879b861108b4e2b5807611a8e5a3dc8eea3d98b1a1c58cba3199ee5391db0e66a9b7a38bc7fa080806e321816628f8a963799b7e39485122a39add38acc020f68e363d097226e1821e387cc1e7d74c8701b82021fe9e92059471301b94621c44bbb0f88f7237797220389b8602b9e966a74a9f1d8999207c8ac20d3806e1c29b7a1f187fa0598dee3798eea394871228f8a9e6e28a8e6b78b5e695841a2ee8b2a42b8c866684a8f048a00a0fd9a9e10d90c5149d9aa6c381f201b9a3e0f5833e1498e320038a8d37fc06e2eb8dfe37b8de63ba8e523879b7e2a5876a1c44e1f30585126e18e1b6b7812201d4e1768f833e30083be6df9a9e2cfcaaa2be8b3d055c12201b820237f81563799b7e3948b3a383c0766e14df366a806e6c39a3e37c8e3237d8dfe7ff9b7937fc2022eb816537cc33e30083be6df9a9e2aa9d012cecaee2ce4deb66a805a6c381f268f83d62a99f2e059497300395ed102c3e207ca01e6b78b5e01687722a5972225c8f6e6a78e263009a3e1068409055c76a1fe8a960554dd32af9e3d348c7761db9b7e5769b6d2ebc7fa5749b6d26ccbae52389b1210cfbe5ff46771d888a917cc8426f143bb19d917d093c24e17c81b64a781ba4e681aa4c89b0e34893461919b620ee86b216493ce6a78bc637443bb0fe9ade6ec847a0ee4d236c386f61a986964f383fa2f18d2117cd1326c381fa08185f1374c43a3484d9701f9ae10eeca6a6e183ba1129a9d362cd8a5ac933219692e1362d30e4d586724b9465336286524a186424a04d8b4c3928a19a92e5361cd86360cd8219186624cc4d834a1864e4ab469b1fd9b7d194c64619492e11a4c51a4d3424f47d824e36045fb080820e17c424f09385fa47d46774629192251918d17ed3c64f3932234082ee19f986e6d88fda3f78eaa3a685fa19d86926c392fa0a7968a7ce92ce170923246083ce51c46774f3932219f9b62362929e6c3843a1649a9d093d3c2093802260391324a79b0e1259231093d3c24f2932247d93c6093869a51a9b6219d929d093c2ee33d92fa19b9b621a8929e48c9b0e24483fa0934d8b1b39b62505933219b93090fec43a11083f9066cb5e2db819a1044d874a2930e19e9355360c2fe4f14d7f4d38c6a2fd4d6f31a948117cc5f266a4d6b2519139355dbde01d490b0f29a01114da6a1149ac10bfc2fe2424b732dc9cfd2e2c8c22e24d433a899ad348dade11e9b85347ca421379b39345cbc621796d9344c6aa0a99c825798ae9342c2be1ac8cce46b43fb0fe9b8513fdaf613f9a1933bcb1671f4ceb06e8029339c6d648241870108185337c1922818ff5336c51e7664ca36bd9a8e10e9acd326c38e15c417f05fa0b1324c4924ff9e59323d3fe76e4047216804531fc9fe42f439f0f0839d02ad442513401702a8015310c9fe82a494725b94b1245c9462454c130088f9d195c05e195453314c991d300ca9a8234bf707993411cbc98e1cb4bf302595e12fbca2e3374be325490992f7c6423ab4bcb1509d692e2c132062455771a85567314b737f484312c9c6b614a4af710c8b7a10442631ad82627ef46db2f195921b64aeb1aa85352b9dd9a1034ae32be95ad1d5ca2a33487551f9c7e671a871e225825e3394a5f1f68a5d103c2a6067840d2b6cd9e57c426309c8262072452b14a8bf1297c856785472f09a872d293c8c23f04a2773587211c9c72623f4a172f1804e52949d30979779272c1d200a40cb2589c6603249b72e9a05d26ccabe1f1495f1ad894f07482b224bc02a07248f734f8dc10eacd960ea8d99211dbe62e09d19154ca6e15447232fe802a2fd455329e8c05138c9c277d43ab3418dc1079c55207991f24c787224df93b64ec83aa4ee816e16f80224eb93be3b19f5644b89f225e8d0261943ab4ed85524c788f64bd84e24eb41e707993ae4ec80220ea41e7079892e44b41e715493b24eb93ba1c8937e4ed81e64d8886e7fb8f523d188f6211492f0c993ad23dc5be15448bb2609c7d211c8464bd486708b9a15154d3ae15493b245f93ba25390f9154d3ae219931e4ed85524b2860a31b9de24ec8da64ef45534c78cf64ed917e21993ae1c8937e280855216d92f60c78cb647c93b23698ec64ef83320a2912e21681ba4e548674eb917e4c793b622e92ca1828c6e1d4972e77889b64bd8cae21993bd22ec5b64bd829a0c791f2499861e32d86f648b863e1a98ce20e393be15f8ea2787489f33c9c7d219c2be73747231c893b1138c7521384847796922d1c8cb9a499460f3de89e23709575101d56210145370ac81c9138c5c24b244072279faa03ea0cd0eac32644b437f11f8f69) (ReplayFast.packedGroup 6 0x38581570f18e31054c3ce48d413737d815d047c7b62ce40df080806a6538c0102bc76204340630b69c5d017c7622d0405b01799926c380821fc80626de820e03799aa016816637b8de63718dde394811e04d9b7e0f8877657b80ae2b54137020805e6c3999201880de66a805a1fc9b7a083816637b8dc63798e5204781366b78a8e29284866a780ae0f2843a0e64137020805e6c3999201880de66a805a1fc9b7a083816637b8dc63798e52047841a522411f66a99926c39b8621f9a9e386841a46940df66480626de8082206842a6db876e39b87c6496406302087f220388166db99aa01881f20598dee3798dc63ba8e525279b7e2b79a9e02b83ca21f9b860379ade2a3843a2928399037cc262bb85f1017d9926c380821fc98d26359a3e01783d603799aa37a81f26db81661bf8abe37b8de637d9bd23948e7a300a0226df8a3e2a89b8a04d811e6e18b522ec8c162bb8d325229ade048a00a0fd9a9e10d83fa0d4892656785ae6f29fc1047c1f2807811e6b741376c380de66a81f268f83d610c811f05684a9037db0e68f83d61fc88162069b7a6db876e226408303780822b080860e080820548136037811e1d88e466db9e5623499aa6c39b7a17e80862b0841a73f84ee76d85226789b3a019822a0d88f8e094411f05499aa04d9b7a0479b7e02080de3808bae6db876a4d6413703780820218ac20e081561d880de020a0126db813666a806e0479b7e2a586fa2149b0e093841a0d1415703780820218ac20e080de7ff80de020813666a841a6b781228049b6e01b811e6df9b0e3079b8611080763988e6637d8ece0d88bce07a882622a413710a8222064411f0209b0e03785121779abe6b7842a6db99aa0479b7a391876237f8155047c08203785de10a99aa6af9b6e01b8cba1ed81ea08640836c380de09398d26359a3e04d9b7a05499aa01a818e6db86fe6af8abe09595d20229b7e26287621e48a9a30083da8068e3238d9b8637d8f422d489720208b1e0479a9e2b483523b98a8a3319ca9063da3e01a85fa2a987fa32181661d88dee6f48e15054d60a037413768f9b0e037818e66a81361d887b66df8a9a38a413768f80de06399aa6c395d26db8df230c9b7e0f6821e07e9105037d9920939b0e037813666a81526de82ca1029b7e1f183e2795898a72580e20b2876207c805a09383621c58dee39e8dde28e440b0549b7a6c3840a66480de04d99aa0b28a9e6f59b6d102d992037813666a81526de82ca6c381f20168ac20d3841a0d88a9e6b78de66db812239486fe79580766e18c162bba0022909bb50b2ce026db87fa1db9359054d9926c3813666a81f201680de102876212b9b7e0f884b62289a566b781220548dee3778bba03a8a962a482ca6db9b8a2d999e112dd9926c380de04d99aa07c910a07c805a10683626b78de60488e523878e0d12bd9aa2b0834e6c3824e30c9a566b781220548de637d8e5239e8a8e01d8b4a6e18aee44d90722238c062ff84362c984ae11ac32a47e440b6649b0e04d99aa07c805a0378ac23809b6e0869b7e1fd8a962ee8dee0d88bb61029b850d8c41a05481226b7421b66a9b0e30c9a566b781220548de639480767069b8504dc09203740e3497885a49840df6c3999263498d668f83d604d81ea03787620869b7a03899aa14987166db8e32300a01680c9b7e2a884ee1e9878e6e28b66248823a258858e83440e36648136037876268f9b0e09380e26df8a9a07a83d601786563908e323788881038c21a6c3824e1d881ea68f83d601798d26358e3a2d684226b7846a6db80e280883622a89b8a2d990b624840e307a8e2238c8e5237880e200380ae01d9a9e1219b8511ac1ea0f5833e38c8e263788e7228e421b1d881ea6c39a3e0f5805e08699aa1499b6e1e79b7e2a68c022ee8e3237b8469037c13666480de6de87de66a81ea6c39a3e0f5824e239935a1c5925a5f48e7a4da81ba12d8b964799372078936d239c3d6093886e48947df0379b7a6649b0e68f83d63489221037c13607a99926c39a3e0f5805e08699aa1f79b7e3008e3237d8de2054800e03780e21fd82ca2af9bbe67847df04d821a66a99926c39a3e0f5805e63498d62aa8c3222987de805833e0d88aa26db9b8a1cc9bbe23989222aa823a7c747df07a824e38c8df6378815200381ba29180dd04dd9926c39a3e0f5813666a81f2441413768f9b0e664824e1f7876204d9b7a17e9126216912a44d874a38e8ab904dda3e6c381366df8dd219547df6c3999209387de6de85fa34891211f7d99204d87de6df4b3b3098b39063da3e6c3807e0888bf204b818d2fcc2221089ade2fc8cba6df8a9a0f68e5a1d887a25c89b6e3db8e267b64e5b1108cba6df83da22a95d22099b6e2f3a0867b64cbb30c99b92edcc1e7934b5b2aa9b7a38e8bb67938b5a79a8cb938ec7620f5805e3059b8648284226b784427b084aa003a049374ca9a0f58e363d097222fcce1e6e147df68f8a9a6649b0e0f588b63079b863749b6e)) (q (ReplayFast.packedGroup 6 0x43841a11791820c6865647d445f17f929e46092fa48c86520a68cb61b5838e761441b167810e4d140d77968b160358fa639383e5043c4f217f810e106932e4aa86460ca83360ce9202463913e16e82424c19372324923d106c10e1679351090c53e769410f13c859e28b810e0908d660bf845e47491de19185fe1588cb61ae84aa47c88c226388127389d71090c10e25e84f216783360ce854218d8612090841a17f85ba40b902a194928210385123f38ee21b59215090c2a633d897a17f8cb61908fa231f8c6226986fe3fb910e287912e263826e75a9cce0b989c21479126022824244181c61b5912a63c8edd1bfccf617f8cb63e889a63188c7e1be929a32d8c7e190897a4ec8b9a06e937e4e598de3d88ee21b5922d1bec2a6263826e103952a6b29cce7699fe5184c59e13c897a04383360ce854245786121959165184c6460cd91aa33d89f625e85fe32d8fa231f8c6245f81ba45e85de3d88ee21b59155177d8de7fc91767319171150c5fe4a1916a40d9032446840e16e931e4b8865231a8c8e1249219043c59e0d7859e13c930e177a07217f8cb61be861244785620a9928a28b88c2263826e2f282e62708a0615094ea0c4933a487952a02c88760e3808a04387a21e494466ad46fb32d903e40e85fe1038611177c59e13c85de4b986572408d09177d16e0cc911e4c38cf64a2897a17f8cb619a84aa3e88bf6318921e0e3844a3a78e923d68f96796933673181ba19298de4cf440f263826e336840d13cc5de13c859e0bf9201177c6564f2859e17786564c881b61ad906246a895e0a99df60998f3e27089e248c93662f29d5e2c593ae32b8d25195c5de19586670ce81b644f465717786b616785fe0ce81b646a9df644689c22788bca757912e32b84a9177c59e4d4859e1ad85fe1779df627089e22f29d5e32b930e184c4aa2fd45df16781b6168c18e44744f319585a2167861213c89f617f91de33d812616e91da32d84aa3e891f2318826e2639cce20491ea47e81be47b885a5018b122c585dd0f8cb160f84657184832a13c4613167835d17ec32a47f45f319186d5177cf8647945af13c9345168cd66167c5c2149439b3f4839a26f95a9149c61e49a915a49b8da60c791ce0cc8526442458f0cc926909cc2722628725149cf1a2ad439b2fa86a21328da63f486a27ae852a26f839904dcbfa04d45134b88c424bd44b72e6863512bc6ae14a44ab31a89fe7ad8fbe7e543672f48365127c49e1b944a776e85ba4bf44831bc8db1117c5ba47644574f8932a19f91fd0f8cd6e0f84367115836657a445719984a6516444b32d9ddd106c5ba44541ff166861107bc1ee65d81fe64e440b33c8cb22109d090fbd17e55c91690f8c9fe7e443c74a993e22f193a1073d3764db937207393610dbc41a6f5422b08a836d0f0c59e168439b24da0b9061dbb60614393319914d0e0d602583961a215961d063d1aa063916d0dbdb7266287726d943633438c5e6ed41930d59d767fa418f0cc955d047c11e60e41870618b7e0644077063807669a43472e88845037c0de682996e0f79b050b2d1360ce934902dc0b63ed42bb02198d9063c0760639a09094c5c2422424f6a59ad61159b7508ac22a6da8776661422b1da876e663422348f92aa0e39305086c336463418f0f0996d059d2a280f934900bc02e0078111057c15e81d849a1249105057d28a4878496447415b28c82b9055c81248f41371ab9961047c0025ae40df037994a0f89a35037c3da0f5998d020d13612592a101dcdce0f583be656406f4e788624f0406b1d88735016db0e01b9b7a0379b7e01a807601680821fc809266a82020639ade2c681220578de637d8e5239e839212a83ce6a780ba4fa848216183ed037c06a01d806e6de805a6c385de10a9c1a66a87621eb8e2e6db406b68f9b0e01a9b7e0f6806e6de80821fc80dd01ada3e6c3808201d84866a783be01b9b7a1fc811e6b7813666a806a080816637b8de66f48e526eb8a3e80241376c384866a783be1fc881a6db889a1d89c19047c47a01dc06e6de9b0e6e180821fc811e0559ade02499aa080812204d8075055c06e6e1811e0558c3e106926d055c06e6de805a6c380821fc85121779ade10a8b4e66a8a8e080812204dc136398411f01b9b7a6c380821fc9a3e0479b7e0f680df03799aa206909e6db411f68f806e6de9b0e6e1805a02087f20479a9e0ef844a05599aa2069b6e22687625b1415701a82020db8165047c06e1c09b860169b0e02087f263498d64329ade04799aa01a8159047c45e2be83522aa807e04b96c60b087961ee8b362588b7633196d101bc156016808220599aa2039b6e1fc806e6e18c1e0479b7e2a5821a6b781221c4876208788b1086c05a055818f2b08086063406f0558ac20168086020881666a880e6db806e6c387f20569ade063c41a0e0415b0488d560584157020881668f99aa2039b6e01b9b0e1fc815a6df8156300415b020881666a880e6db806e0169b0e1fc87b6) (ReplayFast.packedGroup 6 0x7c68b427cc86361a081727d340ab08b94921c792d244d80aa4f292fa4c89f6a47d40fb230898e2819cce09780fa0b682d273c40ab1da832602a91d9027c09e7a0487f1519f5920cc83256d485721f88562568909220c32647e468b47f868a4c0487f21599520ef9969215d97e2569a19211d13e445910e44e87ca450484346193d64a887ca4bf4833125914d02acc9e0e384960c980aa69e481732c94311a2c29e1a29eca74948130c791651f9d9ae1a18ea277f47cb66b86863a68fde780468f0c7915e459868e3a889111eec97a632472f2608ced13ac4ea25e87961da84f21cb98c91c1c7064f1472f1a195951c7cda6589870744e832647f43b30ec918d13ed2fa47d89124a744eb4758326444437b0de941a13a9181106c4fa4be437b10691f5062c18a0de47033698865120d19612046ff16e8831120c9922e48896281871e73184822088c4a2e68cdd1b6dda6097959a0a99aca77246cb769819e099825a77146c712d8dc201646bb6879b95077c66607181dd199c69e14d46372d089922b24633021a0a518bc1b60ac964606a81ba130834e5eb82262ea88a5156d5e607940fb1568dd60268b9d03cc0fa33a8a3277d9faa27581ba29d8a8633580f118ac9c273b44831c18481063c1ea06346230858d950e2dc620e2461f2548915184c10e42445df0439d0d157c10e15744e3043862d12dc10e18c44831cb87e5098c9ca098435f18095f9090c1d224b41cf716810f0439c8a04381ce090832a18a91cd090c10e188835e073c1ce0ce8242043862a06d9109090c10e18a81ce0ca824247343ef71d9659090c10e18a9252073833a043862a442810e07383ee0ce84b61209d8e18a9c620908c12138924e499925a4988cb627b8862167d95650144e3043862a49c448317f8d82120910e450913a5968fea3b886d644144b7043862a49b4483043862a34699d1117cd9e34186c629843ef043862a63d81cd086d8de45d41cf043862218a9255043c3ee4f2810e07383ee4f941cf12083ee073832a48041cf12083ee07386664aa41cf12083ee1b48636086845e04385fe12d913e09084e22e681ba4f781ce4e393a632c86d912dc33a120c3ee4d485c2086c4820fb8219120c3ee4d484820fbc10e0fb93ce0fb84b61bf83ee4c883ee12d85fe4f19346596864e3fa8ee216791321279231167c3ee4f184b64d1864e5968fea3b881b64d185fe4a786d648c455719c867e51744b718783ee49a440f0ca91cd0fbc4b60fb840e0ca91dd12dc4b610383ee150c33a44644b712d8242043840e1b484e20fb845e4c786364c48b9a4c587ca4ca44b710383ee184440f0fb930e18792520fbc10e103854214f854204387ba10383ee12d84e216744b7150840e043859e04387ba10383ee11782424f893be4dd84b61f29391150c7ba0439356103c40e0fb85ba27d864e17f87021df440f1ee835e1ee83ee043840e44785ba4d3897a32c8cf627d85fe4b98d8a767828a3f6887a21d9c924cd933a53d855635f440f1ee903e40e83ee1178242103933612d8bf635f86ca4ce44e306d84e10fbc7ba35983ee04385420fb87ba1ae43ef0fb91aa1ee85a20fbc81219389f617f83364628cb225e83ee5969c863f98c623d685de1fd48131ee934e06d8cb227d85fe4a29eb21c0c7023f6471305d87111fdc1ba45e47bb170861e1ee87df65991591eec61e16d8ab51e5d2060c991411dfdd9e78793011dad1d20c9910d1c9d1920cc91411c5d8de7fc939205e93751c4c8a252e47037248d291bfc5ae4f14657729986e51f445f11793c1138c5ba2f286be138445f11793d5120c61e49d445f12085ba117448312091860cd9349120d326043908a117852606d81ba302861e4a88696195867a12094366e5448304384811bed10e0749129195c45e04386560cd85ba46446bb0439355195c10e4d5861e49e445f1179325184c33645a459f0ce9141150c336464445f043845e4f6851215093d115ac33a44d454341c906e0ca91fa19385fe51d833a4ec840e44d453f0ca92050a4c29245a452753e91f9117c45e187926d117c45e0d7c35e4d3445f11785261879251149d30e117c45e1498cf604389f617f934a14f9d9e3f69c9271c8c624f49f92079825233a86fa461453f17091c5149c45e4d2861e15a9965117d2e6187924d043c45e04393c5144c336461445f117810e144851f0ce9139144c45e04393de49c851217e89f641e9076090840e4db93b625d851e3d28f4e3d48f0e3c18efa4f48b9a06e938a4e8870e1df451f25d8a3621b93d22e69389144c45e04384730cd9189117c472170845d13cd2020c9913d12bc35678b4473149845f043934d04dc4ae04d8029106d1520cc91010dad16a0c791dd0c6c472463410f0c685ba043841a0c6859e13c85fe4a793ca418906a4be92324c8865232d838e1b58c7e3b48eda4eb8e923c38f46263826e2449d8215f9dba79691f62478c624d993c21039d6a733913226e93820da9f7a4e6431b16784f2))) (q (q (ReplayFast.packedGroup 6 0x5f099721a086310c5c88213c419b02a8da20c5841a2ea8d066038a2e18988c2282898e2e2819a2dc441b02a84aa752816e0798b9613c91fa0c990ba1069f664f144f344e911644495de44044ab05b845355393210ecd166244915d0c5c86617342f74ca916a4cb93324a187ca4b842bb19f8672476429315b867a4a0413b4c2813a4ab428f19c9ec624398c909cc56e4a0867a4c2418b4a192e204ec56e0bd40ab06293ca4c880aa16d85be4b391824f1898604e93ce32c9d5628093822e693c104ec5b61c093c102ac18a4be90624c8906a44c93ca02a93c60a393ce76786723f789463d181e679693660a485c2460813a0c58c6209c91f50a4d3c64f293224be9d9e3f78f464b38c6e3a39ec50a3c18a02a828e0ae93c10a3d2fa4f18cb641893224f2817220885ce58f82a625784aa156418b06285be11483b216f85b613c82920a3833217fd1927ca916113cd14244e911a5719f26444445316f85b61c090590a3c332462418b02a828e17083b202a828e11485c20a484f20628cf627d8726767867232f8fde0cc8f4646283ba796897a45c828a0de854e074887621a937913cc2924508ff244e91163fb90fe19c947204e84f22518b1631881e6448827309c8665114c0aa0a382ba094828d0aec6a204389d90a3c28e0ae86ea17f85ce11486f21e593e64c192da0c9940220c92011e5c5fe27d84ea4ac92d64b795ca25e86727e2821243d44eb13a93021c1df565cb44eb1d484be21142bb08b8fd24c993d24f580d24b4428f0ae85ce11486f213a93e64c190824f792da41f9d9e0c99ec63f792020a38f461a79df62218536156c9c215644eb11486f21c187ba1a783261e590ba13a91fd1eec7ba4b5940e4c088474f8868a50088330ba9df51eec9f625e9f565cb92b24b786727e282126be470727d822218292d64b795ca25e832619c9f8a475886a07492c51bcd14244586721c144534ca911a4cb92b67d595a20c9886a47781d24c642bb173822e3f493264f5822e3f493d2034a0d642e40d31d492fd02ac0aa11485be16d93ca4a793224b391824f1898603486f221993ce19e98c9034c0aa16d84524b393ca4f18c6e44c85be46080d24a78496208906241a996e6c2837a0ae8f9201f9f4d114c5be3e087ba11486960de47bb16f85b617f86f221987ba211849622390f51eed32a4cb93324ad84eb31b9de1114c5be16d845220c8846125889613a87b9225dafa223c67a1c94847450867a1c1483316f8291114c5be16d870208b9e8e02091360a4883213a9afa0de890211e845120cc5be1eec33246344eb182905502ac0aa13a86ea1c7d1324be929e22385db12582f70e382f5159d6466a744eb02a93ca44c92fa4a7888e4f1838e12582f61bb9b0e20885c246087ca1c793cd0bdd64669b40ab02a810e1bc86ea15987ba17384ea5919b9215b85da18d928609ed2aa1d492a5088d3064b8860a4ac40ab02a863e1bb827a1a98ce208884961c185c220c42236c3964669f82220e392e218282f617092b109ec27a1ee84ea17084f2125941d13ccc5244044eb13a84964a192aa49f91d27da92a513ad13e440913a4469f6a444427b1bb9b0e0de84f217090ba182954d02ac4ea02a827a17088321258e0920cc84643f427b1ee856e59182791eed116125928109ec27a1c184964a192aa182927d1c1d13e450913a1ee9111176c49619a911913ac0aa13a85c20bd964615b9a6e0e38f8115bc56e19a86864cc456f4a186724ab44eb13a96460ac84da15b93064b8930a4a093024ac867a1ee456f15b9a6e6bc82220e3940e4ab87ba49f456f15b9a6a69985da4cc86864a1456f0e3856e4a192ae49f9ec64a940ab27680aa1c1883243d888f4be929e19a93211c1c082159c6ea1bc810e43d888e13a82b21369af65039f56159964669f44eb13a8705223c22e7f194923639af669f8cae5038567088856625e89f64b89d564ac48234f2932218292cd1c7c6a60de40ab02a93c1077d2fa4a793225d492cd02ac0aa02081de42285c28348dae79b9af60eb86f65039a7e54b9f560888d925cb9325077c0aa42285c27db8c9e2a09e6e0eb9c5610a86a658f82a627082f257981de82b84c110ac88244d40fb4f393ca4be929e1f9918102ac0aa02080fa42242f7445818b0cc916503ec5c236b86f66c3952e03e93de27a92d503edb2a5919a7e0888c6e36440ab02a86a61bb80fa0de85c205cd1f64f292fa4c892ce7da93c503ec0820de85c26ca9b0e13c90ba1828c6e4ca40ab42280aa170822e524871e77d89c20bd818a079817220c80f905cc63610a817244d418b26395d637581891c7d3c24b491364f4817213c83265688cb6476442b20881e505cc8764e140ab02a908903ed3c64f292fa4a78c6a0e39a7902ac6f628b85c208b949203e80aa77d82b20a989d6136817207985c218d871e375842a21493c2208c9ee2088c7622348234f7919a4ca442b27789c210a8821223dee632d92fd1c7c4c20b6850d18de0d64ad4173) (ReplayFast.packedGroup 6 0xa4897a03ed7c271f40f3020802247688124b8808208d930225e97c278840ef02080ee06d85ce02080aa00880d24c9823603c897a5f093da78891f903cd40e47f93e2115829e32f9ce61df40ef034808202a802203b8cea03e952e03c85cd03ec08202a802203480ee0e385ce034808233a80aa00882362d080f21bb96466ae97c24f440f300882362d080f218b40ef15b932603b92ae49f91d232f84be0a79f0a15e40ef4c9856e0e392d24f684be7c28571034c08202a80224f080aa05b8082008923603485c214940d302a9d4a173808202a802205b9d4a368980e6099326202863e08d942a4bf93d225e97c247e9d066ae829e3e5838e3a490da49f40ab02080aa03485c216d80ee04e81b609c80fa055918e48f93064f993de4aa8d4278740fb03e9231055c0aa03485b604e808203b81b609c8156483923a49099fa48d8b9a48998fa06e9229055c0aa03485b604e808203b81b609c85c205593024c292827d588422e692ee63e81ba4bc415702080d203b813a06d85c2055918a4f887e64a9415704e80d216d9f5625e89f602a808203b85c2043827233a815605f81ca0628ce20e387e61128e9e3d68a362e6939221681ba4ea418b591818a7ea41cb043801e0dc81762bd418b0d5901a650908d05fd1924578b9a45d98fa1fd41570738ce246187e64f6413b03480ee02081b6020810e7ec81ba00a906e0949fdd03bc0d216d85c202a808205580ee4fc85b61708cf604e93c64be80fa4f3918247d8556288947272782ee2518b163f68fde07993663a6854e06f844a4e0939a0f38a021f68f3661c86ee610413b16d813a062830216d831e47f92061f294720ae9e1e4748b162518fe647981e63d681be15391ee63791e904eccf616d85c24649152462813a0ae86561a3897a06f83ba3d2917a153821903bc0d216d815617080aa4fc85b6043817e4f180ee1a889da4f040ef47d92fa03b84f905fc5b6170810e05f818a0c0810e0c791fe07286a227691f9072c31e401900227d91d219a838e1128e9e3a48f5a3e58a3679691fa4798b9a1fa8aae47a417f454918a05f86a2276918505fd1660ec80ef14e8e9d034c0aa02080d217380ee06d869606e82be72c82b2278817205f93e24f192a60f193a2340867a43c938a2e68dae1ae417f05f93ca4b393ce460929e4e68c6e062969905fc17e4f992aa4e98cb219e98fa4e38b9a4f5417f00a89f605f90224b7927e4b19faa32c94ae4af87124b4417f27d897a00a82be5c6972e3f28cae32c8f5a61693aa1c59fa905cc70256f90d503bc0d251f80d202a80ee05c93ca4b393ce46091f620586563e541730c685fe50f860a31b9de224a40ef03485ce1c093c203485ce1c08525034c0aa02085be08d819a03480ee06d81724be92b24c087064c1417316f827206681724f793c64b592a618284ea0e386ee1ba856505cc1724f292ce0a393cd05cc97a05c93e6822937105cc97a33d87524b78cee4af40ef05c81ca25e9f5605f80ee5cb9305072d3de503868a4f8417f32d897a03b972e4f99f7648040ef4b791d679192bd034c5be066808208d80aa07281b658f86a606782f2591863606e84da00a81de088930240a93064ba8c6e74f95320348b1605f80ed088c4be5c28279072c5be066808208d80aa05c81ca4ac93024c192ea31b89f623641cb02a81ca16f817206682224f792d647f8cf618282ee09d92a60e693d1088c08208d8cb608892da4dc92025329dad088ccb627d87524af8b1650192d221b8b9a4b041cb16f819a020823607981ca4c0930608892ea33d83e1072c5be05c81e627b819a020823607293de4b5940e47f860a31e82ee19b8eb5072ccb627b896622f8a1a07292da47592be31a884a0a78b161d99ee5072d5de1d4920102ac0824c8921a02a85c216d916a07282f60c781b64774253007837205d8b55072c5c2043903640c80820da86a67ea837205d9f6210c40ab4c8932e02a92b602085ce4ca93261c0933232c8b9a5689316216931a06e836902ad2b602085be08d932a4b8931232d95a221b93262e69315020c08248c80aa020833244140ab0728b9602080a9072c08248d40ab81080aa066d23a486923e48492321d4921502ac5be455408302080aa2e58251062c97e26193c504ed15245c867e1cb408302085ce02a862604e86961bd8daa422413b0de808302a85be0668626020843606286f63388b9604e418b16f8daa1bb813a0a982b277d89c2074802a5aa81ca57981e64c9818a4be93c64b390b24f3418b4f49f564bf896627b818a4f68d0219c828a21a939d062d112428914104ec45242e842a47d92fa5ed93c5020c0aa16f819a189813a1bd86ce3388b96020964669f838e4bf413b16f8daa1bb80821c7818a04e8272340984a6118316282898e738913669b83d20a982b257984da6bc940e25e9c7e68397c223c83850f4c3261da85da4764317020818a09c813a340871e07989660c582a60ac964671b84da69b9af25039c7e0f49a0e)) (q (ReplayFast.packedGroup 6 0x6d85be04e40e302a927a008864e49440ab02a91ce0388dba49540e349480aa473802219b811902ac02201e81b6494924619a86464938172495402349b927202a926a055924e32d897a01e802249d89f60389d5649440e302a924a17080aa01e926a0558ab502ad26a49c925202a925601e80ea493832a32d91ce038833631f915a49981ba04c40e349b927603880f103ad25663a915a03a840d038c07a3048b9203840eb49b80ea49d9d8e03c40eb01e81b649186063398ed6724971a16e924902ad2560cd814a49d925603a927a051924a01e832a47381b649484e2837927225e80aa4939d8e49b40ab180924615884be06086e649b8d9e02a41833b48ede3a98f5a28d899e26685f505bd0ea1b5414b49580ea49e8146492915a01e9016404832a4739252466926654c86b2493875249c4147456840e01e901640485ba1b29272493925a32d814649d9c6249989ee167414727d859d03ac0ea49540f303c807903ac40e052814606080e9051cd52674807903cd9d210340eb27d986101ed27249a80f2442814601e927a03a924e06291ce07492520cc833a45692560a9963e17086a605b9cde0bc9646492819a5b08221062d95e49a40eb01e927a051926a4428f1a6b6407b49a910a6b6926a01e924e055871a495407b051807a491925276786723f98f5a49a910a0ce80ea1a7925501ed26a25e92527678fe23f98e6a3d6926e1a1926a0629d127f8807a49d418b49a910a03c887621e925e49687e22ef846648240eb49a910a0cc915a0a980f240590120ac9df627081c657980ea34b887a082925a0409995051d26a25e910a062925e21d9fe23d29ca60519256055924e07299de49e41cb05190aa495418b49a871a03c818a49682961f8418b49a9256442887a062927636a926d062d256055924e25e9d123d48f467969209046c5be49340f3442926a6b6910a03c926249a886a051926e49a9256055924e49190164049252046927a7678fe63d681ca34b8d1a499818a28286660a995e5072c156493925219c8cbe49d89f67e2818325e9271046c11a49540f34428436163915a49a832647392721c680f1052ccb249c41471c6926903cd10a4989246495925249a81564938cb619a814649e816e49d875203c414721a8d0252f8ef504cd262404886a21880e244280a649640f3170924903ac1e649540e71e487aa25840cb3419d4a51280ea032903a4d296567639e2a039845d03acd06752944a33393c27638d9e78a845e3639062039c5822f540cb33382ae032985a1ac9799032dd4a51280ca16086b21ab846a2f5845d032d65611a95320b2409f4d292d21809325001c98e23082ae3348a567188a0a00180f20279dee7c19c662588afe03288fa57582da6ef84c234f9d9248d40cb3518005027c0063519c6228280f216f88fa0b681ca015ca3248e8f020bf93f5001c0060e28cd20ab898e23085be0279c660e88afa16480565d980ca17b98e5027c00616f809e37e9255027c0060e282ae2638a0a2309dee7c1920a13099fe060400f6939b260ef9ab9001dc6228280f22ea8b9602081ce0ab898e28288c200195d60779e81001c09e2ea8b963348a7629c81ce0ab898e0b18a0a2308d3a34c800604c9dee25896ce1d6825e5eb9ba9001c4222b485625e3987660b80ea64b84422d381462be97e20ef839638f8e4a3898e5637889ae0cf83f65a49906001800e7a08762039414764b894a3348b0e64883a20f68f5d03ad78e2b4a06e2c099225f88a9a0e789ae5a4409f28281ce2ea84320278d320518d3a2e5898e23082ae1d582c6234814a22b88a607a81061d8978e5bc98765a483d603a9c0a37699063899c2a3009921027cbaa2e580820ab898e28288c223e95d602781df77b89c60d08d4d052c98e23082ae1d581ce7188a0a34e8d32051894a61d9912635978e5bc8382080814a5cf850a4b4414b26388ee7709135051c98e23082ae1d5814a3348a7629c9dee25889e65b3875a0519d61073ca0a0ab95e5072cae246d4157055808249d85be0559d4a062c08280999d21f7417316d86960af831227882b206d81ba05c417f31a8c7a4b5415716d815627d80821c09252492927249e897a32c9d5505ec53223f4157020926d04ec27215b92e103eca0a79240f32638dd67f498da57540ef6079719032d84a61180c9035c38e034c49603540ab0fe9add020c08202a80224f0808202a802203480ee4c980f206d869606e8cea4f6906e4f492a24e79faa25e8cb219e90de63e97c205e938503cc08202a802203b85be14940ef02080aa00893c202080aa00892fe02080aa008923602080aa00880d203b85c21499326461829a03c86727678fde3a699ae7ce8ce241c92a241b93d214d94720dc9a0d03cc08200893d903bc0ee02080aa00893c103bc0d202080aa00880ee486924248592123408cbe19c84be3579ece3f791563a6823615e923a24380f903bc0d202080aa00880ee4c280f2173930a4b88d02020823606d9302) (ReplayFast.packedGroup 6 0x4984420e091f647a91e647c98b247f419b04382ae0a884da050c29e00483b210a819a00f4013004814202088f6359810e051814b08b9575050d236020801223d82de0b682d20ec885616183b202088f6215803210a819a3da81420528afa12c9c65004c08223d80820048d4612d419b351810e0e09b15004c08200484b5052da1a6ca85026bd401305282de0b483b2043804a10a9cbe004814205183ba0de82ba09489622bf8301004c42a0438012627978a1409931060c4321249425052c10e02085c9050d8a25e3850264d413b043823e13640330e0803104dc4fe67240330e1803103ec082359405733385b100cc032100403f04e9a2a0609b4d00cc03200f808210a83b203e8d4634f810e0128136015848a066845100fc08210a83b203e80323518d3e043804a04d80560de827a0c083a20529a4a00f8b0e1d38141015c3661b09b9a69085026d0403f10a83b205280323518d3e692810e012813603e839a0e7808200f8d5a086403f2be803e1b0859605087b61ec88560159dee01c97de64a96ee5e284165a341437ba88b504dc37a28982b900fcaee2be848d00cc0fa0ec810e0128082004803213684de00f823e6408c5a3528d3e0d186c2112403303e814a0e683b2043804a02084b60de8d3e0ee81363528d3616085861238586160858a043801259a82ca2ff893a00c803e08f81d60508056411821e130434728b82ba2fe8345112c10e72fa0d210a9fc60d983076e69a4214599e50b2c1be04940fb03e8401060c51667540fb34f83ba0558d4a34d818205280820b281b6074810e0c1842a22b9b4a03e833a4b984be4c3430728c8012136803e0bc9f410b2c37a043804a34f82ca0ee8156351839a1aa82be11482b20748455060ca32052839a0ec810e012840235181560de8d3e0ee82ca06d81d207088ae1fb81820c282f20c1844a11484571398a6e2ff9835114c27a0de9c9a0c0444b4c8842a04392fa13684be6d241833528d36351842a0439e0e00489e6060988e140990d0e1c08205584b5052c08212d814a043804a34f82ba0e1414b05284020e1c15605143830da8401052cbea052829f02088f5052cbea2fe8b52214810e020829e0e1844a0e0814a04185d50a7c10e012848a0a7444b0e1837a26c8381110c4321a4425f097805110cc32a1979eae4f1442b10a810e10bc0824ae442b10a86d212d442b055810e4b444270ce9111108ddb60b9441f4f2a0564d1428715182850adc2b61af441b2c381e5103c33645c440b0cd9179100c08212d43ff01483fb151852276643f747a9382059c32a4ce4147020934a4c993da05981460438dbe0fd93d618180590fdd3da0c993c244d816605193264f48dbe0cd91865968fde3d1897a0ca91fa0fd8c6212943f7043862a1bf41671939325051c3264f092d24f493da44d832a47e81b64c98166051402b1af8299008c02a00843ef2e380210c0c30200842c30b080210aec2ba00843e318e80210a4c292008427b09e80210f5c3fe008400b0028021086c21a00843d32e180210eecb8200843b310980210e7c42e008439b10780210e5c40200843932de80210e2cb9a00843872e980210decba2008437310c802105ac16a008417705d80210dacbaa00843631969f710d1c9e66fb87ed0ccc3320d0c0824d243330cc93da47e83421b48dc10d0c02241b93c20d092d24f483464bf832644d83164da8cb671893b227b97c2501886e2ea93850d1c34216e92d10d0d3c234184ee0d0856a78c86b20a981b60ac81ba15484e6435434313b833f1b485c50cccd525ba43270ce93c1092c24a4b340fb44584be446402b00a80f90c7c02a2b941c700a81c50c6c02a51b431700a86c90c0c02a0d8418700a8185064c02a06442f700a9fe9056c02a05642ef00a8d110b2c02a2c942c700a8ae90b0c02a26d42bb00a83450a7c02a14a429b00a95310a5c02a567429300a919d0a3c02a2b6428b00a8be109ec02a748427700a82c109cc02a759425300a9d1908dc02a736422300a87d1086c02a6ed41e700a8a89014c02a01441df46a85a1073c33645541cb20e91c9066c2ae359418b6139dce5c141835db9772279414b0528392217886a586414b5878c6621d9615012c082012903903bc9f625e8409012c04a41f902241890320ca900206280ee052902a2f79075012c182408906e4189076400833a3fb81ba40c804a421905225e965a3f98f5a6378b92412404b0d5804a00980420d4835a00d8d9e75e9d8e40c901a13484be32840ef42180ee41d418b190864e421814a40a41830ca906105cc08217141572e58021052ccce0d4835a1ac82be16c414718083ed04ed04e40741337108021046c4ae00ac082046802a40181ba581411b41e851a3fc832240f40f33c98ef103ac66278040e31988b6102ac9762684083020802101eccb274e402302a915a038925612880e2495802201e81b611640e301e80e2473926a05584f5038c57602ac02201e80aa038925603a85be13140eb)))) (q (q (q (ReplayFast.packedGroup 6 0x410806e4d8898e07292ea0ce91224c481b61818752190928e011826e0c7814212e816d072d0421ac829a0ce912101bd31231a936625e90424d78c423f28fc60ce8f5a3d191226379d1276e935a01b92ea1ac840505fcf4a4f493c63c890760cd832a46291fe76981ba1b682460c593a24ed9622637817e4e2814b2e493dd050c082072923611592320509242052920e073922a285838a48941cf11592320ce81ba441414b11592320ca91ca0ce81b6441414348d845648c81ce055814216e845648f900a48e92160528c6a48b898e318814209b9cce54a92320ca91ca0a9833a44183166b283ee1cd414b115923227d897a76e8f9a7249cba486414348f923a48c921205092161d49219050c08205091ca08b803205241430508457020921d050c14248f42eb30b8c320ba44530209289113c0821b1442b02093510d7c0824cd42df0b7839a0f68429063c08206342eb10983061db8349077c0824ce41c70ca93c501bc06e4da415348c808205486b64f393464c886aa4be9d9e3fa8ee218f91324f0844e127415302081de0a993224d191324189df60ac894e07481524e693ce07192fa0ba826648c8f3e4d993c63bf9e590bac08208784da0d741c72789e2a4f0415302089c257993ae0ba934605492fa16e821e4f1806725b8065054c0824d1864e3408d527288fda3aa81c601182663cf8151113c082055841d112c08217442ff02082fd08ac0824d3400f0038229110c00e113423b003823910fc00e1a641330038131008c00e008443b0038d1d093c00e093405b0038059037c00e03744330039edd075c00e075435f003835d0a3c00e0a3442f003975d10ac00e67c44270039b6d106c00e6bf44170039b75100c00e60e43f3003983d0efc00e6d443b30039b710eac00e6c1439f0039b090e6c00e69a43870039b010e0c00e6694377003993d0dcc00e68c436f00399890d9c00e666435b003996d0d5c00e66a434b0039b790d1c00e6df433f0039a9d0c1c00e66443030039b0d0bec00e0dc42e31c882e10a1c35a0a141237188122171425f09791190b8c2520ea415348c93c64d98b1605442df0039bba6c183be68d407700380750b4c08236c42c30b093c10b2c0824f0934a0b0c32a0cd833246142bb16e804509dc082370407b2508275005c2fa00580790a2c98e7eb8289097c25e4c8429f02085d501ec07a4d4428715780490a0c4123039ba109dc93e232841909ac97e25e9189097c33a4c341c71809c8d062c3364c8413b04e921d058c26a09740571ac8055054d3224f393c64d98d0222e40570af805504ed2e60e39289048cc8a3208006079411f0ce911501cc33a44f8072450410f4468606026c082447407b182930d01cc32a1b481de440807a01c911659c8fde3d1865a0a98fee27d8cf234686d2354809a44b826e26382e644e813a040897a76e9c6a1ca8c6228791262149cca1e4885a26e89c244a9df67c082b6071409b445865a35a407b16e807301180ee44e40675b88079000c11e2309e560e2811e230873e026854a1488276230811e79587f2043818a00097065ab9832019836e01c812217981620d28505000c09a1528276062810e04785222309e560d388ca00096965ad836e0b0807217985063728e5e0fc96de2bb8b025b581525a7427704780a223088ce0a1411f0268546026854a024811d062d6e60009869047c09a047818a09d80025b9411f04388c22fd931e18193ba05593b1043c10e047427706280025a588d65b2409b0a080820269782175409b026a0d908fca024f2423b157850e049421f01192b9049c42e011c3760cf92d21b480464b7814a3678125011d2ce1098046354821e4b186d206d92b649f8d8236d8d0243c8b924b04047354821e4b1823a011833a44481b649f8d827e840472ef821e4b1823a10a823e6d886d24ad82fa3408b9201192c108fc64e4ad421f08792cd08ed2ce08e821e4b1423b08e86b21aa92ce4b792b6340927e2f180460e292c108ec6b2051421f06e8425086c08218341d77088371066c85a2c5870e25e87461de89ee3be8f5228d418376e911503cc0f27804143078923904ed122441913a450913e2608b16227413704f8356046827613541273c695023068dc1044c762044403f08d8d9900ccc1a78c8db5003c38600340130208125003c14202088f6003801200c839a0ec842a020803e086819a04d818268185166ba413704d88ca31580320208139066c00e04d8c5610a83b2004803e08680320e680825ce99c6060813b160813a12d86be352836a2fb418310a830610f86de4a2413704395663d5403f08e8c4e14b95660c4400f0208d660a7801200c839a0ec808206681ca0b882d610a800e00f81360758ca60498106060400f0878126041800d060c18208f9a06680843a4a2423f0f683be5f888c66ae400f04984422d08b46003421f16194e9075c42a043803e7b48d4632994222638c9d066c19a075421b6868e1267241d700482e6264898e10a8082) (ReplayFast.packedGroup 6 0x21688a27b88186024831600541470e58145004c1ea00442072648029061db221b88349051ca7e29e8a6a0a4805a0be839229f8a7a29a818609d82fa051828629f8b52296826211f82f6011821e66582066c442870be82622158141098c3d2582414729e8a6a2968a7e0c68292051420f25e896e4eb420310983561fe834907dcd5a05f881e0a1416705991e907cc20207c838607d836507cc20e07c8381080c35a0db82020dd4217152887d084dd760be420b4a4886e4a741cb0948151060d29e474832a11440e711191d9029c0a6039410f16e8125024c0920b240e70e1820a0d640a708482060db40930248c2e0298216037c0de05040a704b8c2e0248046029821208284020fc83aa0d6807e18880b25b1899205082de0d482d67d188e20b19e520f040a730d83860508c3630b809203780e60f680a60ec40e730b80920378c360dc80a70848216011400f0ba800d026c8a200a40731d28029011c046026913201c81560a34047004828e02691323fb802e28b911a0b8912e072913e00891aa043897a02991260118c1a0398f0a3f1950206040e70a9802226288c228b8c625719d6a54a826e27082e677d8d7603940473fb8a2e029912600881ca44f898a2308332571826216e910e445814273880450ccc97a0268f0a3f18f1a060cf4606042e3055911a026913200b913e04391aa33d809a3fb82a60088c423ca8fce0918ee23cf895e05085f244342b70e383990a3c05a44d409f0e2836a0b4405b0d093c20a3809e0cd91860ca80590a3c3424f0906e051828e47e802e0c585110a3e09a0d041230bf8021016c332016408302081210a1c0820b8413b02081390a0c0820fd4167020816509ac0820ad425f020841d027c082027422b02085ad087c08236241fb0208d85071c082192419b02092e505fc08236f416f02086bd057c4c205041530208db5052c81a04c411f0208651046c08240e411702091e1041c0824d540db59e802102ec10600a4017020801501dc7c600a406f299834e2a18c960a1402301b93a208a93c60ce832a44e81ba47f400702080ca0018dbe008406f08a81c601b807647f88260f18bbe4f1808200b822a41d833a0cd950244e918a0c585c501dd1fe03693d201d80b9036d3d203681564f1838a4e2885a01b822a4a993de4ca864618183be0d28d7a10540db08a91fe02e93c601b92a64f88662285938a04580da3589329045c9f605240db3f98f5a729822a4f1806e4a993e2285938a28c80da21a913a11c93c628c822a41d80a64ed896605f40db41d8d2e28d93b609a80a7029848102ed3c601b822a4a9802a00b886225d93e219880ba1d789aa265948502ecf0e3c58f4a3f89ff2266a00501bc08201b934e4f181b61474077020934e4f188a2147406f4f185fa08a406307e830100bc082046819a00a802e050806205b89822c5806e10792fa1909d063eb81523b886d64a7406f020811a018802a050802e066806e4c1860604789f619492821b5833a3b791163d681ba7fc92f101bc11a018816e050802a2c589820879d063ea8f5a02a806e0e2938d01bc08200a806205b89820508b167418fae3b88faa3d6819a190860604789f61b986d67fc815e06e9295018c082050802e046802a10a92e601589f60978b160a38445015c0824d1400f10f8c36003402f0208142101802a066811a087825e0368cce1ac8056018807616e99ce045802e0a082160be40632cf808201581420fb802a066811a087825e0368cce1ac80de02e80621619d9a673806e110405710189021488055101c11a08b80310fbc02a0b0825d036c0da0b0cb16050425f020816e4d340db020841e25d8016097842a0b09d123d48efa0d7831e1e0814203685ba45b435f2f995010b0c0820a3c87a218911e06e831d097c606097887a218913e06e93a5097c6b25408f1a2fa8c2a30892aa1919b8d087c11a066834208786064f5421f113811b04681560d0415306d8151046c11a05582c1046c0820558d06066957604685de0878342180825e10e411b346811a341957605597c20a3802a260836a1cc9b9e7519d063ea8f5a4e1870e02a93ad0a3cd062aa8b31097c4be4bf41cb3678d06177804a0a3419b020825e0a6816e00a81ca4cb932240c835e4c693262e4828e4c5931e06681410d7cc124c9431f020933d0aec08245b429b020930d072c1ca4c840d3020814204e80d1072d32602081ca150930d072c0824c3802a06e931a218816e00a89827448f4a3c38a5e0e29315047c16e00a808234699ce07289f67fc81b63d48f4604781cf7968141072c43606d833a1be416f4f1851e04693c627d802a4f481ba4e89ff20e28f4a4e28f0e297411b4f781564f4406f046801e0a0402b01b835e4db816e4dc802a4d9806e479835e0ce81ba448416f055936901bcf320d740470e3833d00cc08255d8032370402b4d991e61039366011802a4ba937603b82b900ac08201193764d990423468562196894601c936206d8029011d366)) (q (ReplayFast.packedGroup 6 0x814600d83a200f8b060e98b0a29d896201782fa012805205a82d6042405f0f5804b0a8844900fc00223388c20f5826d00dc16e00084c200f803629d8abe01240370da8035012c1ca30f828d00fcabe0008b0e095806a086838a0da8276064809900cc0260508abe000814600f93ee130805e012844a0bc82da0b58032230807a0f8806d00cc96200c81be02f404b0008026050803e1308abe051804a23280c60be808202c8135020c002009814213093ee2af86ae0279bf601a8081031c002009814213093ee2af881a1cf9c4e01a848e020c27a0d281fd012c1e6012813216e8621017cabe017859a33184ca079405f2af817211282da18481e604c814a582403f0a3816e2af80020518352079802630f838a0559bf601a827a017803e28b8151017c956331812a00a403f05b80260e28abe6fd806a09e8c3e0558002051835207988ca031859200f8151009c1422af800205180260179abe6fd806a0d6833205f81f60d481e60a2861e0d488c2714952228b800a049829e05c8586317843202081510a2c2963158c4608e88ea1129d6a05c41f7000861a215417f0098abe0179bf6230806a6af81420008a762be831656b885605f942e07d827635ca02e0aa8a0e0a28449017c2e20e2805d0b8cabe0b8838a2cd42e30ba814a000821a0508abe2be8316215847607d40270508abe0008026025808a09482aa2158c2e07d42d30c5828d026c2d2026409f02780990aac00211d82f90a6d7aa014425302581a100fc25200f416f05b814109bc73e0be416f057836e0d9800205b84c107bc2a6063416f000815e0d982e20c6836e05b94a2068416f46d816e12c985e5d383de59441a311b82f905bc3c2738415f00081ee05b828e30c808a05781a279d41ef000816e02582f9068c01e05bcabe0a640a302c81d9000c002375409b764828d016c3720a340030d7805a0d383262b380a201a9e5609b80020a980f60ea405b0008326795835e2b380a201a805a0d3802200b822a0bf81160ce80ba06840030d783267958ace028806a09e805a05b80020ba836e008802e050834e5ea842208a82aa0bf81820148116124833a05a81ed000c16e0c99e560d7826e2b380a201a827a016800a00085ba7388142008802e08a82fe060811647684920ce838e02e9a7e24c8276026802905bc54a0c99e560d79d6a270828e0d782a60c99e5609b8ace028806a09e800a000834e16e82e60c483aa00c816e0e482510d7c18e02880fa0d381aa06783fd085cb6e085424309081250bcc2062638395099d65a00142431808005010c042009963604c40f70a9820603d98860b9826609040f7070810203d963625380520fe821106bc12247d41a35ea81ae06880510a6c80e01a422f4a7838e4be421b20682f907bc1ee011421711e884d062c39a0a340ef1818005032c0720dc9ea902bc38200d8029005d49a00840074c880164c8916a02b800502dc35e08640af0ce829900cc0b625880ae0d240170cd8299001c29a06292e216e83ba4a1829a4ad80220508492001931e31d80320058c9e0e740334c883ba0a6818a4b883b247780324cc8cce0ab8f7a1ac890276382f216c821606e966100cc29a06292e200892b6001931e0ab93220ef836a4c540070a6818a4b880224ad932240c83b247780324cc80ee00b81560de800500cc22e032803101dc09a01d43c7026828d0efccb227c945220b82460ea43bb0ee81b647743bb4c883b30ca82990c9c38a0a3418b4c8833a062916a0d0802e4c883264c789ee008832a32d91de7cd9eb60a982463ea83aa3d69ff206e93190eac20602e82e50d0c1560a3432715893220c9833645a9c6205c43274c8802e27d832600583360ca916a47782a6263826e0b9802202e81422c581ba11188624c643274c8833a13381b64a182b7158814259184920ad428f0a383260d041eb00a97460dd40af07a80ad089c1ea19d410b07a8109076c1ea0764047089804503fc0fe011409b026804502ec0ba011439b224804506fc1be01141b706d804506ac1aa01141af06b804506cc1b201141bb06e8045067c19e011416b05a804505dc17601141a70698045068c1a2011426b0bc826908fc9f208f43971d8873900ac7ce00a43831ef80290ddc7c200a437322280290dbc79e00a43671e880290d6c7a600a40ff03f80290d2c79200a43331e380290c6c78a00a43172ca80290bdcb2e00a42eb1eb80290b8c79a00a42df1ea802903dc0f600a4103040802909ec98a00a42571d38029012c04a07941373318135085c5b216e84e5016de560288ace2838216375403700d808a0168ac66fd9c6201283ba020405b00d82560b688f900dc08a0de82565748a0e0a7844a262800a055805a293810a00d8279057c46e05742cb0778876015428721e88724e0402f00b93c9098cf467968021087c03a008402f4f5838a10a832a480833a01181ba4e9938e087802e4f98a1606d92a9087c42a0ca920241f8336463833a01181ba4e9938e) (ReplayFast.packedGroup 6 0x18181f100fc34200f40430ce800d00fc02a003833a00a8026001802e18192fa0ad929d00cc18e003402b003818e0c98032027819a008805625e81de00380260b29fe23d28e9227c8a1a1148a2e001820600a811e016807202280ca08589ce1f58142738813a0938c9a5ee85e900cc09e06680220038026034845100ac326027819a008805625e81de00380260b29fe232d8f4a3c38e920c79dbe247813a047857d009c00e004800e00a81ee009402b0c986b6003804202689e23668cc23328129009c6b60c4401f004800f0c98032009800e007802a040802200b822a07889f647a80fa25e80ce02e80aa21b81423d48b163be9cfa501402b0c9801e003802600c802a0c0834200b80fa0a080ba08f814200884922c5822a07891d221b8112039402b00c8342017401f00c800605f802a0c980260078f1a003803202e81b60c0814253a84920cf802208292924a792820f3834208f8445007c326001802606e800e28b8032040802e181801e35c809204c821202c819e0c280862b09fba01488ce2798a1200a80ba2748162263806a05e402b009801e1ac8449007c326003960a0038132007808600f401f0be8b5e04f81b6104400f001800e0f18046009803200a8102007809100ac026003802a04d82d201281420558031012c35203083b6121837e08d9e8d00ac0320d0802e03b800e01d8002037400f003804a025806610980c600a40670c98065025c326012800e02580670578ab20198069025c0321b88096009404b003802600c804a1b880ea025c0966c640eb0c9815e0198abe01a404b00c804a10f83460c1815e1dd8185012c03200380220b0842e057802b0248045003c70a003802a1c2802600c86e20128097040805d00ac0322c4802a02586e265f876e0428185025c70a003402b00c802604080c600b804603b8091009c02600a81ad019c176011402b0c9802641893824f3803206e819e06d81aa4e6929e1f686622f180163f78fe23818f1639a883620f8a5e214891e241806605d80520ac832606a819e0099062014830e00c93ce06d929e19881ba4e68bc60058fde3818fe239a93823c58a5e1f68836214883e2478906019960a1d08e9a3f68b22025802a09a82724eb89fa237870a00880762c4949500ac32600c802606d93ce4a7866206e939a2f180163f78e9a4e08fe23c58a5e1f6883e1d0891e0c381aa067906201488ce3818e6a20d885224180660c2960a03a802a07a820609f402b0c98a3209e815a0dd802a2bc8ab223a9fba07f822103add9a12e836216092f9025c8ce28c93ce09183aa09a9d9a09284ba4eb836209e85a64be406706e939a4f381b64a78bc619881aa067906201180ce02e80fe460814200f805212484620b383ea091826a075403752a8015009c32600980364de93924128032025819e06d81aa4a486622f180163f88fe63c58f5a07182a601980ea05883aa2188ca903ac3260a982327fc83c602e83aa011808e014825a05c40670c982a6412803200180ea058937e16e8022019812503ac3aa53f8021025c326009816500dc32600981ba0a0402704b803214f803204b803606f818a03e81825e6802602a8f4a72980e9009c32606c81a601c80ba0818026011802a025829a16a40eb008803203a816900dc12e00d80320ca91ed04bc1b606e814e00d90524ea814a04b81aa064917a0a983aa0238162014939609681260ef8021064c33600c414b00d92964ea886e052414f00d89f206e92964ea8006053886e087414f00c83c601180ba102414b27c803b087800500dc03600c833603e81b6064403721689f255a83c602e8046053803628d897a008403755a885a27c8f4a3d38f0e3c19dbe20087421c2802500cc3260158036052831e06881de27c803a053802225e98de3d28f4e3c38f06200870a00c956a009874276f40330c980360c781de015802225e98de3d48f4600c819a07383c5068c0fa01581ba0ae897e0c981de01589f200e814e0c7814a1f698de3d38f06201403b0c9814200c819a077805600e83c602a82623d4403b0c98036015831e0778032011956a02e844900cc02200c8006027810606d8452015832607789f200e81ba052409f00c8f1a0279501052c32605241934578a164644157055817f181816b0d0802d055c3060c083ca0cf414b077885a0c7401f181802d006c01a00741470cb9181032c0ca0a341370bd828d01dc0760a3400f003828d04ac2920a34123763828d045cbda0a3411380a828d042d7960a34103367828d031cc3a0a340bf30a828d027cc1a0a3409b2fa828d022cbe60a3408330b828d01ec1d2004406f040818d018c0620d5401f00781d9017c0ee00b404b6c6997e1dc9b2500fc0b206782b2014403706e80330488115009c20602e8375002c0020508026002808a09484c1002c16e0098142000814600c80362c2800a45281a1002c002050802600c814600d83a200283a62af803e0b782f2044400b002817100fc0262af814200c8a6e))) (q (q (ReplayFast.packedGroup 5 0x8831e2f181de0038d160138055002c326000811a00782c60af8022004800a0038056089806e00c82ee03d82060b98bf604982460364023008832600680020418cb2004800a01681de01580aa3d48f4676b8141004c32600082ca003400b0c98002077805627c800a114801a00e8105002c002003800a01e831d002c00e004832600081de0028fe23f98f163d6805663780172419dbd002c032000801a0058f4a0098bbe00240270c98106077940a3408005005c002015801a041811a34b80062fd9d9e0bb8199002cf4e00280060c98f0e00081de01589f200c8016081801a0418d0276f8742241891a20a83760e09f8a58285e20208201005c00e0008012074831e0c98002077956a0154003003818e0c9800e0008286005802a1268386090804200985ba4be4027050800e000802a0358021000c326005802a010801a4f386624e0800e009885e4e6807200d803e4be800202b802e59c81423fa8ee2097849d000c326010803e4be803200d93820038026217939a01c80160458a2a418802a126843600681360b48142079832208b88ca47d82a62588196000804605c40030c9804241893820038026217939a01c801604581360b481e600d88ca28a803200f832247d82a62588c5600681960dd80020a29f1208e404705080222c480ce2da83e654a8e4e0838fa6741403f0c9803200d80424e0800e009885e4e68072005811628a90620ab803e04d82d20a590ee079403f0c9801601093820038026217939a00d8032008807200a801a4f3866202b802e5c0810d00dc042003820605140270c98042009939a01c8016045800e0048a32418802a12684360069b22615815206382060a980ae25881360b4829605083ae08b9a71009c32600a804200693ce1989382009800d005c32600a804200693ce19893820038852005805a4e680272f18d162468035005c022010801a4f3898200593ae099832600a804200693ce19893823f78f4605b80322639ea231891a254a802e5c08125005c0260c9804200693ce4e0802a19880f21c389fa2149066417800e126965a038801626a8cfe33e8bc200f896a1ff8f2d00fc16e31c8c762948eca1858419009c32601093820038fde3be802500ac02a010929d00ac00e010801a0d0825e00a8152018800d00ac326004818e0a981c258d807e02380a60b981d20898205009c786050401b0c98026007800600c82a600a800e00f86b204880b65408f1a71b802e02f801a0289636) (ReplayFast.packedGroup 1 0xc98002077801a04180220c7800a0668cbe004805627c800676786723f89f8a3c58015002c002006800a11481fa0c9801a0008106)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  intro h14 h16 h22 h56 h64 h71 h78 h84 h88 h92 h93 h112 h118 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u7 := (R u71 (m.sepC 6 (by decide)) 71)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26710 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1072,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1072,Z1072⟩,⟨Z1965,(zp false [20,33] [40] 1 0 (by decide)),Z1965,Z1965⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z182,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z182,Z182⟩,⟨Z1316,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1316,Z1316⟩,⟨Z2206,(zp false [33,57] [46] 0 1 (by decide)),Z2206,Z2206⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z369,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z369,Z369⟩,⟨Z1520,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),Z1520,Z1520⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R Z750 u7 7),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [9,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1152,(zp true [14,25,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u71 Z2032 71),(R (zp false [23,30] [40] 0 0 (by decide)) u88 88),(R u71 Z2032 71),(R u71 Z2032 71)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u71 bk65.2.2.2.1.1 71),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R u71 bk65.2.2.2.1.1 71),(R u71 bk65.2.2.2.1.1 71)⟩,⟨(R u92 Z1346 92),(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u118 (zu 61 1 [57,53,45] (by decide)) 118)⟩,⟨⟨Z455,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z455,Z455⟩,⟨Z1573,(zp false [3,18] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1784,(zp false [17,18] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R (R Z2679 u84 84) u124 124),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1192,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1192,Z1192⟩,⟨(R Z2075 u56 56),(zp false [24,30] [40] 1 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z292,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z292,Z292⟩,⟨(R u92 Z1387 92),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z509,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z509,Z509⟩,⟨Z1589,(zp false [3,54] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1862,(zp false [17,54] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R u118 Z2769 118),(zp false [29,54,57] [] 0 0 (by decide)),(R u118 Z2769 118),(R u118 Z2769 118)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R u71 bk65.2.1.1.2.1.2 71),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u71 bk65.2.1.1.2.1.2 71),(R u71 bk65.2.1.1.2.1.2 71)⟩,⟨Z1275,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1275,Z1275⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u71 Z340 71),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u92 Z1451 92),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk109.1.2.2.1.2,(zp false [9,18,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1621 u93 93),(zp false [5,30] [40] 1 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩,(zb 29 3 (by decide))⟩,⟨⟨Z992,(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u112 112),Z992,Z992⟩,⟨Z1885,(zp false [18,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,(zu 54 0 [50,62,22] (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u22 22) u78 78),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z1094 u93 93),(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1982,(zp false [20,51] [40] 1 0 (by decide)),Z1982,Z1982⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z191 u84 84),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1326,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u84 84) u112 112),Z1326,Z1326⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z373 16),(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1540 u14 14) u22 22),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,(zp false [9,29] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨Z2628,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),Z2628,Z2628⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1159,(zp true [14,25,61] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2049,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2049,Z2049⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1350,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u124 124),Z1350,Z1350⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z484 u14 14),(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1577,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1577,Z1577⟩,⟨(R u49 Z2505 49),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [29,30,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1206,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨Z2085,(zp false [24,51] [40] 1 0 (by decide)),Z2085,Z2085⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1391 92),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1603,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1603,Z1603⟩,⟨bk49.1.2.2.1.1,(zp false [18,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z957,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z957,Z957⟩,⟨Z1867,(zp false [18,20] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R u118 Z2774 118),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u118 Z2774 118),(R u118 Z2774 118)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [25,38] [16] 1 0 (by decide)),Z158,Z158⟩,⟨Z1283,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1283,Z1283⟩,⟨Z2155,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z2155,Z2155⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u71 Z346 71),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨bk109.1.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u92 Z594 92),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1625,(zp false [5,39] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨Z2575,(zp false [20,29,30] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 31 0 (by decide))⟩,⟨⟨Z999,(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u124 124),Z999,Z999⟩,⟨Z1889,(zp false [18,54] [46] 0 1 (by decide)),Z1889,Z1889⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56),(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u118 Z1131 118),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1991,(zp false [20,57] [40] 1 0 (by decide)),Z1991,Z1991⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1335 92),(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54) u64 64)⟩,⟨⟨Z392,(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z392,Z392⟩,⟨Z1558,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1558,Z1558⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,24,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1771,(zp false [9,33] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨(R Z2653 u56 56),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1172 u7 7),(R (zp true [14,26,55] [] 0 0 (by decide)) u56 56),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2054,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2054,Z2054⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1360,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u22 22) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2241 107),(zp false [3,18,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z495,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z495,Z495⟩,⟨Z1581,(zp false [3,29] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 4 (by decide))⟩,⟨⟨(R Z904 u22 22),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1837,(zp false [17,30] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [21,25] [16] 1 0 (by decide)) u22 22),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1222 u22 22),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2094,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2094,Z2094⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1395 92),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1607,(zp false [5,18] [46] 0 1 (by decide)),Z1607,Z1607⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 26 5 (by decide))⟩,⟨⟨Z980,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z980,Z980⟩,⟨Z1876,(zp false [18,24] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨(R u118 Z2778 118),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),(R u118 Z2778 118),(R u118 Z2778 118)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z164,Z164⟩,⟨Z1304,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1304,Z1304⟩,⟨Z2178,(zp false [30,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u71 Z351 71),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z351 71),(R u71 Z351 71)⟩,⟨Z1469,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1469,Z1469⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u16 Z1639 16),(zp false [5,54] [46] 0 1 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,30,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1008,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1008,Z1008⟩,⟨bk109.1.1.2.1.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 54 1 [55,50,38] (by decide)),(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78) u93 93),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1142 u88 88),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2018 u7 7),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R Z2018 u7 7),(R Z2018 u7 7)⟩,(R u118 (zu 55 1 [53,51,39] (by decide)) 118)⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1342,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u124 124),Z1342,Z1342⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u118 (zu 61 1 [60,57,53] (by decide)) 118)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1568 u78 78) u93 93),(zp false [3,9] [40] 1 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1778,(zp false [9,54] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2675 u124 124),(zp false [24,29,51] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u56 56) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1187,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1187,Z1187⟩,⟨Z2062,(R (R (zp false [23,63] [40] 0 0 (by decide)) u64 64) u88 88),Z2062,Z2062⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z283,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z283,Z283⟩,⟨(R Z1381 u28 28),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z505,(R (R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u124 124),Z505,Z505⟩,⟨Z1585,(zp false [3,39] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z926,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z926,Z926⟩,⟨Z1853,(zp false [17,39] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R u118 Z2762 118),(zp false [29,39,51] [] 0 0 (by decide)),(R u118 Z2762 118),(R u118 Z2762 118)⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨(R u71 bk65.2.1.2.1.2.2 71),(R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u112 112),(R u71 bk65.2.1.2.1.2.2 71),(R u71 bk65.2.1.2.1.2.2 71)⟩,⟨(R Z1226 u56 56),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2100 u112 112),(zp false [29,33] [46] 0 1 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u71 Z333 71),(zp true [11,22,61] [] 0 0 (by decide)),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1412,(zp true [22,31,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1617,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1617,Z1617⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨(R Z985 u84 84),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1880,(zp false [18,33] [40] 1 0 (by decide)),Z1880,Z1880⟩,(R u118 (zl 53 1 [52,55,49,61,21] (by decide)) 118),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z172,(R (zp true [28,61] [16] 1 0 (by decide)) u93 93),Z172,Z172⟩,⟨Z1312,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),Z1312,Z1312⟩,⟨Z2202,(zp false [30,57] [46] 0 1 (by decide)),Z2202,Z2202⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z365,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z365,Z365⟩,⟨Z1477,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk45.2.2.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 5 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1664 92),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z1064 u22 22),(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1943,(zp false [20,29] [40] 1 0 (by decide)),Z1943,Z1943⟩,(zu 54 1 [52,62,22] (by decide)),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z1090 u93 93),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R Z1967 u54 54),(zp false [20,33] [46] 0 1 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z185,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z185,Z185⟩,⟨Z1317,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1317,Z1317⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1523,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1523,Z1523⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u71 Z761 71),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1153,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1153,Z1153⟩,⟨(R u71 Z2035 71),(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),(R u71 Z2035 71),(R u71 Z2035 71)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,37,55] [] 0 0 (by decide)) u56 56),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1347 92),(R (zp true [21,25,41] [] 0 0 (by decide)) u22 22),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u118 (zu 61 1 [57,53,29] (by decide)) 118)⟩,⟨⟨Z459,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z459,Z459⟩,⟨Z1574,(zp false [3,18] [46] 0 1 (by decide)),Z1574,Z1574⟩,⟨bk49.1.1.1.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2680 u84 84) u124 124),(zp false [24,39,57] [] 0 0 (by decide)),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u71 Z1193 71),(zp true [14,31,62] [] 0 0 (by decide)),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2076,(zp false [24,30] [46] 0 1 (by decide)),Z2076,Z2076⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z294 u78 78),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1388 92),(R (R (zp true [21,38,55] [] 0 0 (by decide)) u22 22) u56 56),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.2.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1590,(zp false [3,57] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1863,(zp false [17,57] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R u118 Z2770 118),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R u118 Z2770 118),(R u118 Z2770 118)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [25,26] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1276,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u93 93),Z1276,Z1276⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u71 Z341 71),(R (zp true [11,55,62] [] 0 0 (by decide)) u56 56),(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z565,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z565,Z565⟩,⟨(R Z1622 u93 93),(zp false [5,30] [46] 0 1 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 29 4 (by decide))⟩,⟨⟨Z993,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),Z993,Z993⟩,⟨Z1886,(zp false [18,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,(zu 54 0 [62,38,22] (by decide)),(zb 61 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(zp true [14,22,26] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u118 Z1985 118),(zp false [20,51] [46] 0 1 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R u118 (zu 55 1 [54,53,51] (by decide)) 118)⟩,⟨⟨(R Z192 u84 84),(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1327,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1327,Z1327⟩,⟨bk43.2.1.1.1.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u71 Z380 71),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R (R Z1544 u14 14) u22 22),(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨Z2382,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2382,Z2382⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1755,(zp false [9,30] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨Z2648,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),Z35,Z35⟩,⟨Z1161,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1161,Z1161⟩,⟨Z2050,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z2050,Z2050⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z269 u14 14),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1352,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),Z1352,Z1352⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 62 0 [58,54,30] (by decide))⟩,⟨⟨(R Z485 u14 14),(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1578,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1578,Z1578⟩,⟨bk113.1.1.1.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [29,30,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,61] [16] 1 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1207,(zp true [14,37,61] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2087,(zp false [24,54] [40] 1 0 (by decide)),Z2087,Z2087⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1392 92),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1604,(zp false [5,9] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z958,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z958,Z958⟩,⟨Z1873,(zp false [18,20] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨(R u118 Z2775 118),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u118 Z2775 118),(R u118 Z2775 118)⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),Z160,Z160⟩,⟨Z1296,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1296,Z1296⟩,⟨Z2175,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2175,Z2175⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u71 Z348 71),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z348 71),(R u71 Z348 71)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1627,(zp false [5,51] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨Z1001,(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1001,Z1001⟩,⟨Z1890,(zp false [18,57] [40] 1 0 (by decide)),Z1890,Z1890⟩,(zu 54 1 [55,52,62] (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u118 Z1139 118),(R (zp true [14,22,55] [] 0 0 (by decide)) u56 56),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1996,(zp false [20,57] [46] 0 1 (by decide)),Z1996,Z1996⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk1.2.1.2.2.2.2,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u92 Z1336 92),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2225 43),(zp false [54,57] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1560,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u112 112) u124 124),Z1560,Z1560⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1772,(zp false [9,39] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2654 u56 56),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1173 u7 7),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2056,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2056,Z2056⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1371,(R (R (zp true [21,28,41] [] 0 0 (by decide)) u22 22) u93 93),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,18,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z499,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z499,Z499⟩,⟨Z1582,(zp false [3,30] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R Z905 u22 22),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1838,(zp false [17,30] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk113.2.2.1.2.2.2,(zp false [29,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),Z87,Z87⟩,⟨(R (R Z1223 u22 22) u56 56),(zp true [14,41,61] [] 0 0 (by decide)),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R Z2096 u112 112),(zp false [29,30] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u71 Z330 71),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1398,(R (zp true [22,28,61] [] 0 0 (by decide)) u93 93),Z1398,Z1398⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1608,(zp false [5,20] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,30,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 28 0 (by decide))⟩,⟨⟨Z981,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z981,Z981⟩,⟨Z1877,(zp false [18,29] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R u118 Z2779 118),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R u118 Z2779 118),(R u118 Z2779 118)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),Z165,Z165⟩,⟨(R Z1305 u93 93),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2195,(zp false [30,51] [46] 0 1 (by decide)),Z2195,Z2195⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u71 Z352 71),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z352 71),(R u71 Z352 71)⟩,⟨Z1471,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(zp false [5,57] [40] 1 0 (by decide)),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z1014 u28 28),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨bk109.1.1.2.1.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 54 1 [55,62,38] (by decide)),(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1148,(zp true [14,25,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z2020 u7 7),(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),(R Z2020 u7 7),(R Z2020 u7 7)⟩,(R u118 (zu 55 1 [53,63,39] (by decide)) 118)⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1343,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1343,Z1343⟩,⟨bk107.2.1.1.1.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u118 (zu 61 1 [60,53,29] (by decide)) 118)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1569 u78 78) u93 93),(zp false [3,9] [46] 0 1 (by decide)),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2456 u64 64),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1780,(zp false [9,57] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨(R (R Z2676 u84 84) u124 124),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u71 Z1188 71),(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2064,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z2064,Z2064⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z285,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z285,Z285⟩,⟨(R Z1382 u28 28),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u22 22) u56 56),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1586,(zp false [3,51] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.1.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z927,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z927,Z927⟩,⟨Z1856,(zp false [17,51] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u118 Z2763 118),(zp false [29,39,54] [] 0 0 (by decide)),(R u118 Z2763 118),(R u118 Z2763 118)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u124 124),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z2101 u112 112),(zp false [29,39] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u71 Z334 71),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u92 Z1440 92),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1618,(zp false [5,24] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1882,(zp false [18,33] [46] 0 1 (by decide)),Z1882,Z1882⟩,(R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),Z176,Z176⟩,⟨Z1313,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u84 84),Z1313,Z1313⟩,⟨Z2203,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z2203,Z2203⟩,bk45.2.2.2.1.1⟩,⟨⟨Z366,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z366,Z366⟩,⟨Z1489,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1489,Z1489⟩,⟨bk45.2.2.1.1.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1675 u80 80) u88 88),(zp false [9,17] [40] 1 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨(R Z1065 u22 22),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1944,(zp false [20,29] [46] 0 1 (by decide)),Z1944,Z1944⟩,(zu 54 1 [50,62,22] (by decide)),(R (zp true [7,21] [16] 1 0 (by decide)) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78) u84 84),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1091,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1091,Z1091⟩,⟨(R u118 Z1979 118),(zp false [20,39] [40] 1 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨(R Z188 u84 84),(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1324,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u84 84),Z1324,Z1324⟩,⟨bk43.2.1.1.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u16 Z371 16),(R (R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1526,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),Z1526,Z1526⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u71 Z764 71),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1731,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1731,Z1731⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1155,(R (zp true [14,25,55] [] 0 0 (by decide)) u56 56),Z1155,Z1155⟩,⟨(R u71 Z2038 71),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R u71 Z2038 71),(R u71 Z2038 71)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,38,55] [] 0 0 (by decide)) u56 56),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1348 92),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u118 (zu 61 1 [53,45,29] (by decide)) 118)⟩,⟨⟨Z475,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z475,Z475⟩,⟨Z1575,(zp false [3,20] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2681,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u71 Z1194 71),(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2081,(zp false [24,33] [46] 0 1 (by decide)),Z2081,Z2081⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1389 92),(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1591,(zp false [3,57] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨(R u113 Z2521 113),(zp false [18,24,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 24 4 (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z934,Z934⟩,⟨Z1864,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1864,Z1864⟩,⟨(R u118 Z2771 118),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R u118 Z2771 118),(R u118 Z2771 118)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1278,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u84 84),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u71 Z343 71),(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [25,26,62] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1623,(zp false [5,33] [40] 1 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,24,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 29 5 (by decide))⟩,⟨⟨Z995,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z995,Z995⟩,⟨Z1887,(zp false [18,51] [46] 0 1 (by decide)),Z1887,Z1887⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56),(zb 61 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u118 Z1128 118),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1988 118),(zp false [20,54] [40] 1 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u118 (zu 55 1 [54,53,63] (by decide)) 118)⟩,⟨⟨(R Z193 u84 84),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u84 84) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u71 Z383 71),(R (R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u93 93),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1756,(zp false [9,30] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨(R Z2649 u56 56),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1163,(zp true [14,26,31] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2051,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2051,Z2051⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z270 u22 22),(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1353,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u124 124),Z1353,Z1353⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z488,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z488,Z488⟩,⟨Z1579,(zp false [3,24] [46] 0 1 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.2.1.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [29,30,54] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1209,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1209,Z1209⟩,⟨Z2088,(zp false [24,57] [40] 1 0 (by decide)),Z2088,Z2088⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨(R Z299 u78 78),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1393 92),(zp true [22,26,62] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1605,(zp false [5,9] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.1.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z959,Z959⟩,⟨Z1874,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1874,Z1874⟩,⟨(R u118 Z2776 118),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),(R u118 Z2776 118),(R u118 Z2776 118)⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z161,Z161⟩,⟨(R Z1301 u93 93),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2176,(zp false [30,33] [46] 0 1 (by decide)),Z2176,Z2176⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u71 Z349 71),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R u71 Z349 71),(R u71 Z349 71)⟩,⟨Z1467,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1467,Z1467⟩,⟨bk109.1.2.1.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u16 Z1628 16),(zp false [5,51] [46] 0 1 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.2.1.2.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨Z1002,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z1002,Z1002⟩,⟨bk45.1.1.2.2.1,(R (zp false [18,63] [40] 0 0 (by decide)) u64 64),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 54 1 [55,52,38] (by decide)),(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u118 Z1140 118),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2008,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z2008,Z2008⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u92 Z1337 92),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54) u64 64)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1563,(zp false [20] [40,46] 1 0 (by decide)),Z1563,Z1563⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1774,(zp false [9,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨Z2660,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z2660,Z2660⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1185,(zp true [14,26,61] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2058,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2058,Z2058⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z276,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z276,Z276⟩,⟨Z1372,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1372,Z1372⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z500,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),Z500,Z500⟩,⟨Z1583,(zp false [3,30] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 22 3 (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1849,(zp false [17,33] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [21,28] [16] 1 0 (by decide)) u22 22) u93 93),Z88,Z88⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R Z2097 u112 112),(zp false [29,30] [46] 0 1 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u71 Z331 71),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1399,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1399,Z1399⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1615,(zp false [5,20] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩,(zb 28 1 (by decide))⟩,⟨⟨(R Z983 u84 84),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1878,(zp false [18,29] [46] 0 1 (by decide)),Z1878,Z1878⟩,(R u118 (zu 53 1 [61,37,21] (by decide)) 118),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z166,Z166⟩,⟨(R Z1306 u93 93),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2199,(zp false [30,54] [46] 0 1 (by decide)),Z2199,Z2199⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z353,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z353,Z353⟩,⟨Z1472,(zp true [26,31,62] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨Z2329,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(zb 5 1 (by decide))⟩,⟨⟨Z618,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨(R u92 Z1652 92),(zp false [5,57] [46] 0 1 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1042,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 54 1 [55,62,22] (by decide)),(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1149,(zp true [14,25,37] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R Z2021 u7 7),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R Z2021 u7 7),(R Z2021 u7 7)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1344 92),(R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u93 93),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u118 (zu 61 1 [63,57,53] (by decide)) 118)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1570 u78 78) u93 93),(zp false [3,17] [40] 1 0 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1781,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1781,Z1781⟩,⟨(R Z2677 u84 84),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u71 Z1190 71),(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2067,(zp false [24,29] [40] 1 0 (by decide)),Z2067,Z2067⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z286,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z286,Z286⟩,⟨(R Z1383 u28 28),(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1587,(zp false [3,51] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.1.1,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 23 4 (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1858,(zp false [17,51] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R u118 Z2764 118),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R u118 Z2764 118),(R u118 Z2764 118)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [22,25] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1254,(R (zp true [14,55,61] [] 0 0 (by decide)) u56 56),Z1254,Z1254⟩,⟨Z2102,(zp false [29,39] [46] 0 1 (by decide)),Z2102,Z2102⟩,bk43.2.2.2.1.1⟩,⟨⟨(R u71 Z335 71),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u92 Z1442 92),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.1.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1619 u93 93),(zp false [5,29] [40] 1 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩,(zb 29 0 (by decide))⟩,⟨⟨Z988,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨Z1883,(zp false [18,39] [40] 0 0 (by decide)),Z1883,Z1883⟩,(R u118 (zl 53 1 [52,49,61,37,21] (by decide)) 118),(zb 61 0 (by decide))⟩⟩,⟨⟨⟨Z178,(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),Z178,Z178⟩,⟨Z1314,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1314,Z1314⟩,⟨Z2204,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2204,Z2204⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R u16 Z367 16),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1490,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1490,Z1490⟩,⟨bk45.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [9,18] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R Z1067 u22 22),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1956,(zp false [20,30] [40] 1 0 (by decide)),Z1956,Z1956⟩,(zu 54 1 [62,38,22] (by decide)),(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1093 u93 93),(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u118 Z1981 118),(zp false [20,39] [46] 0 1 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1325,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u84 84),Z1325,Z1325⟩,⟨bk43.1.2.2.2.1.1,(zp false [39,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk109.2.2.2.1.1⟩,⟨⟨Z372,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z372,Z372⟩,⟨Z1532,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z1532,Z1532⟩,⟨bk109.2.1.2.1.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u71 Z767 71),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1742,(zp false [9,24] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨Z2626,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z2626,Z2626⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1157,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1157,Z1157⟩,⟨Z2043,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2043,Z2043⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z247,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z247,Z247⟩,⟨(R u92 Z1349 92),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u56 56),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z480 u14 14),(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1576,(zp false [3,20] [46] 0 1 (by decide)),Z1576,Z1576⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 19 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.2.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [14,21] [16] 1 0 (by decide)) u22 22),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1196 u88 88),(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2082,(zp false [24,39] [40] 1 0 (by decide)),Z2082,Z2082⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z296,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z296,Z296⟩,⟨(R u92 Z1390 92),(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u56 56) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z512,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z512,Z512⟩,⟨Z1592,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1592,Z1592⟩,⟨Z2522,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),Z2522,Z2522⟩,(zb 25 2 (by decide))⟩,⟨⟨Z941,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z941,Z941⟩,⟨Z1866,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1866,Z1866⟩,⟨(R u118 Z2773 118),(zp false [30,39,51] [] 0 0 (by decide)),(R u118 Z2773 118),(R u118 Z2773 118)⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [25,37] [16] 1 0 (by decide)),Z141,Z141⟩,⟨Z1279,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u71 Z344 71),(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R u71 Z344 71),(R u71 Z344 71)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(zp true [25,37,41] [] 0 0 (by decide)),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1624 u93 93),(zp false [5,33] [46] 0 1 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z996,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z996,Z996⟩,⟨Z1888,(zp false [18,54] [40] 1 0 (by decide)),Z1888,Z1888⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56),(zb 61 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u118 Z1130 118),(zp true [14,22,31] [] 0 0 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1989 118),(zp false [20,54] [46] 0 1 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R u118 (zu 55 1 [54,53,39] (by decide)) 118)⟩,⟨⟨Z194,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z194,Z194⟩,⟨(R u92 Z1334 92),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u84 84),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54) u64 64)⟩,⟨⟨(R u71 Z386 71),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1556,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z1556,Z1556⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1768,(zp false [9,33] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2651 u56 56),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1166,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨Z2053,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z2053,Z2053⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1358,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u22 22) u93 93),Z1358,Z1358⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z489,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z489,Z489⟩,⟨Z1580,(zp false [3,29] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 3 (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨Z1833,(zp false [17,29] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [29,30,57] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [19,59] [16] 1 0 (by decide)) u84 84) u124 124),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1218,(zp true [14,38,61] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2091,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z2091,Z2091⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨(R u71 Z328 71),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1394 92),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1606,(zp false [5,18] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z960,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z960,Z960⟩,⟨Z1875,(zp false [18,24] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R u118 Z2777 118),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R u118 Z2777 118),(R u118 Z2777 118)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [25,62] [16] 1 0 (by decide)),Z162,Z162⟩,⟨(R Z1302 u93 93),(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2177,(zp false [30,39] [46] 0 1 (by decide)),Z2177,Z2177⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u71 Z350 71),(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u71 Z350 71),(R u71 Z350 71)⟩,⟨Z1468,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1468,Z1468⟩,⟨bk109.1.2.1.1.2,(zp false [9,29,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u16 Z1633 16),(zp false [5,54] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.2.1.2.1.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨Z1005,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1005,Z1005⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 54 1 [55,50,62] (by decide)),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u118 Z1141 118),(zp true [14,22,61] [] 0 0 (by decide)),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2017,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2017,Z2017⟩,(R u118 (zu 55 1 [53,51,63] (by decide)) 118)⟩,⟨⟨(R u71 bk65.2.2.1.2.1.2 71),(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R u71 bk65.2.2.1.2.1.2 71),(R u71 bk65.2.2.1.2.1.2 71)⟩,⟨Z1340,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),Z1340,Z1340⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54) u64 64)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1566 u78 78) u93 93),(zp false [3,5] [46] 0 1 (by decide)),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,29,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1775,(zp false [9,51] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨Z2666,(zp false [24,29,30] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u56 56) u78 78),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u71 Z1186 71),(zp true [14,26,62] [] 0 0 (by decide)),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2060,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2060,Z2060⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z277,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z277,Z277⟩,⟨Z1377,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Z1377,Z1377⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z501,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u22 22) u56 56) u78 78),Z501,Z501⟩,⟨Z1584,(zp false [3,33] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.2.2.1,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨(R Z908 u22 22),(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1850,(zp false [17,39] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R Z2099 u112 112),(zp false [29,33] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u71 Z332 71),(zp true [11,22,31] [] 0 0 (by decide)),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1403,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(zp false [9,17,24] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1616,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1616,Z1616⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 28 2 (by decide))⟩,⟨⟨(R Z984 u84 84),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1879,(zp false [18,30] [46] 0 1 (by decide)),Z1879,Z1879⟩,(R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z167,(R (R (zp true [28,59] [16] 1 0 (by decide)) u93 93) u124 124),Z167,Z167⟩,⟨Z1307,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),Z1307,Z1307⟩,⟨Z2201,(zp false [30,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1473,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z1473,Z1473⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1658 92),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z1063 u22 22),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1939,(zp false [20,24] [40] 1 0 (by decide)),Z1939,Z1939⟩,(zu 54 1 [55,38,22] (by decide)),(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1150,(zp true [14,25,38] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R Z2022 u7 7),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R Z2022 u7 7),(R Z2022 u7 7)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u71 bk65.2.2.1.2.2.2 71),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u71 bk65.2.2.1.2.2.2 71),(R u71 bk65.2.2.1.2.2.2 71)⟩,⟨(R u92 Z1345 92),(R (zp true [21,25,35] [] 0 0 (by decide)) u22 22),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u118 (zu 61 1 [63,53,29] (by decide)) 118)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1572,(zp false [3,17] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1782,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1782,Z1782⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [24,30,51] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u71 Z1191 71),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R Z2074 u56 56),(zp false [24,30] [40] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z289,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z289,Z289⟩,⟨(R Z1385 u28 28),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u22 22) u56 56),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1588,(zp false [3,54] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z931 u84 84),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1859,(zp false [17,54] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨(R u118 Z2768 118),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R u118 Z2768 118),(R u118 Z2768 118)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [22,25] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1255,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1255,Z1255⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u71 Z336 71),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u92 Z1445 92),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1620 u93 93),(zp false [5,29] [46] 0 1 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩,(zb 29 2 (by decide))⟩,⟨⟨Z990,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z990,Z990⟩,⟨Z1884,(zp false [18,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,(m.sepC 54 (by decide)),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z180,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),Z180,Z180⟩,⟨Z1315,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1315,Z1315⟩,⟨Z2205,(zp false [33,51] [40] 1 0 (by decide)),Z2205,Z2205⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1519,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1519,Z1519⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [9,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z1071,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u84 84),Z1071,Z1071⟩,⟨(R Z1964 u54 54),(zp false [20,30] [46] 0 1 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(zl 54 1 [55,52,50,62,38] (by decide)),(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
