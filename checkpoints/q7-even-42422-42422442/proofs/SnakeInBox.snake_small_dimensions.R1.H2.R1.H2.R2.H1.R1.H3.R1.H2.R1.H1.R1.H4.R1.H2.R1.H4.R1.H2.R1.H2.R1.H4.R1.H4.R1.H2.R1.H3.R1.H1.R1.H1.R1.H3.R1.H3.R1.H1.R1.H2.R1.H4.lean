import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s11968 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 974937) (lf 3408225) (lf 139654889193596)) (node (lf 954846693886673028) (lf 1826975) (lf 13826023502) (lf 954846693886673028)) (node (lf 828755251310133384) (lf 16175177957) (lf 131954281480216) (lf 828755251310133384)) (node (lf 1663171) (lf 1121530463204868280) (lf 17047027838) (lf 1663171))) (node (node (lf 13221601413) (lf 5973385241) (lf 3449251) (lf 81373255860236)) (node (lf 10330428896601853558792) (lf 1876163) (lf 116561320263764) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 132507192058063) (lf 13422362652) (lf 9076653869361651925142)) (node (lf 7969930299079227113608) (lf 1139544861982818492) (lf 123157517533280) (lf 7969930299079227113608))) (node (node (lf 80396297311661228071944203) (lf 16711884953) (lf 107214598766616) (lf 80396297311661228071944203)) (node (lf 33537050976269) (lf 15906676933) (lf 1135030264486920288) (lf 33537050976269)) (node (lf 1116994424628641944) (lf 68727329300565) (lf 1144052852273938460) (lf 1116994424628641944)) (node (lf 131405666967695) (lf 3375389) (lf 15033876576) (lf 131405666967695))) (node (node (lf 927828394254614662) (lf 8389369941) (lf 10603749406) (lf 927828394254614662)) (node (lf 105563922088088) (lf 136905372803273) (lf 1144006674530418712) (lf 105563922088088)) (node (lf 140200686117047) (lf 16712130743) (lf 123155906297886) (lf 140200686117047)) (node (lf 942163) (lf 3227973) (lf 16107814990) (lf 942163)))) (node (node (node (lf 1335429) (lf 581655) (lf 3539297) (lf 1135043457754038392)) (node (lf 1237015) (lf 1585320401457348696) (lf 1966243) (lf 1237015)) (node (lf 1053936882281627786) (lf 16175177901) (lf 1134993975837704220) (lf 1053936882281627786)) (node (lf 15369674949) (lf 17114816755) (lf 1491116) (lf 15369674949))) (node (node (lf 9597689991) (lf 8120901705) (lf 3391869) (lf 134149948997646)) (node (lf 10330573028832560971784) (lf 1892515) (lf 116561320345684) (lf 10330573028832560971784)) (node (lf 20938432536) (lf 1080995317913796814) (lf 1966108) (lf 20938432536)) (node (lf 8560262142083443753096) (lf 14093884496544365527102) (lf 139650191949950) (lf 8560262142083443753096))) (node (node (lf 1155085) (lf 1007691) (lf 107212987154460) (lf 1155085)) (node (lf 1302559) (lf 9003074085041038983332) (lf 94568200765464) (lf 1302559)) (node (lf 1126004373065121946) (lf 139104664461525) (lf 11544018974) (lf 1126004373065121946)) (node (lf 1712209) (lf 3522845) (lf 17047142526) (lf 1712209))) (node (node (lf 5435940877) (lf 1843421) (lf 900827138461597726) (lf 5435940877)) (node (lf 417827) (lf 9150666052579048063176) (lf 1008900884732313624) (lf 417827)) (node (lf 17114325151) (lf 17114783927) (lf 139648580960286) (lf 17114325151)) (node (lf 1728659) (lf 3359055) (lf 123159530176596) (lf 1728659)))) (node (node (node (lf 1597575) (lf 1777815) (lf 3178861) (lf 9371873840927309676616)) (node (lf 2080563207) (lf 8302034753247350751392) (lf 16912769148) (lf 2080563207)) (node (lf 7449600043) (lf 16980484269) (lf 138549740404764) (lf 7449600043)) (node (lf 13893181639) (lf 2056427) (lf 14228488276) (lf 13893181639))) (node (node (lf 13356032135) (lf 14564368585) (lf 3359103) (lf 9003056024455457079316)) (node (lf 7969822190145161576584) (lf 1990819) (lf 139651064529022) (lf 7969822190145161576584)) (node (lf 136902151184567) (lf 132506990739664) (lf 12886392860) (lf 136902151184567)) (node (lf 15772278987) (lf 9408965512754617893054) (lf 138554572636284) (lf 15772278987))) (node (node (lf 1171471) (lf 2056413) (lf 13087801372) (lf 1171471)) (node (lf 10551960982613777367054) (lf 15638257831) (lf 756691609017630744) (lf 10551960982613777367054)) (node (lf 16980123837) (lf 1117027414004498644) (lf 1116987276192055326) (lf 16980123837)) (node (lf 15101206735) (lf 3473695) (lf 15033958496) (lf 15101206735))) (node (node (lf 7748434236364146507923) (lf 2072797) (lf 1135014319085289502) (lf 7748434236364146507923)) (node (lf 1466531) (lf 16040960235) (lf 123155503644696) (lf 1466531)) (node (lf 106115624304824) (lf 66528306077753) (lf 1116998271308333086) (lf 106115624304824)) (node (lf 102762974726248130400632852) (lf 3375445) (lf 139652204838996) (lf 102762974726248130400632852)))) (node (node (node (lf 1597587) (lf 9076798002143725928598) (lf 3391859) (lf 122606285078542)) (node (lf 10671546515) (lf 106994141370981130044981282) (lf 17046683715) (lf 10671546515)) (node (lf 16308953267) (lf 8523735119) (lf 16107536412) (lf 16308953267)) (node (lf 99135164195684672269221896) (lf 1139548161054703804) (lf 16912842876) (lf 99135164195684672269221896))) (node (node (lf 756688309476966532) (lf 16711950553) (lf 3539327) (lf 104466221613116)) (node (lf 1302683) (lf 7315693637) (lf 1144024269602144328) (lf 1302683)) (node (lf 106115288604825) (lf 9224480056519836713138) (lf 131955220398108) (lf 106115288604825)) (node (lf 1062970472298791052) (lf 3522833) (lf 1573046) (lf 1062970472298791052))) (node (node (lf 5301854223) (lf 1810525) (lf 123158389325852) (lf 5301854223)) (node (lf 106113677910169) (lf 1908841) (lf 11275534360) (lf 106113677910169)) (node (lf 12953575607) (lf 8523817079) (lf 12886196254) (lf 12953575607)) (node (lf 16174948553) (lf 3178809) (lf 17047224446) (lf 16174948553))) (node (node (lf 46731190509573) (lf 778271) (lf 1491011) (lf 46731190509573)) (node (lf 1035920284480454790) (lf 9224444023324234301610) (lf 139648178307096) (lf 1035920284480454790)) (node (lf 565315) (lf 1121531563521933496) (lf 15033761888) (lf 565315)) (node (lf 9003002018649834406036) (lf 3539285) (lf 16644964472) (lf 9003002018649834406036))))) (node (node (node (node (lf 1106053) (lf 729111) (lf 3440993) (lf 123158188703840)) (node (lf 116558434312338) (lf 1843297) (lf 14228676692) (lf 116558434312338)) (node (lf 1044936279962468516) (lf 132507057823917) (lf 92369580179484) (lf 1044936279962468516)) (node (lf 1613893) (lf 8523849851) (lf 109963377967176) (lf 1613893))) (node (node (lf 11074183301) (lf 6510288969) (lf 3187075) (lf 747685508603494414)) (node (lf 10330573011789929414664) (lf 1876131) (lf 123158390030432) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 140203907735759) (lf 13825064988) (lf 9076626847213796245654)) (node (lf 8560226109437932765320) (lf 2089087) (lf 16107618476) (lf 8560226109437932765320))) (node (node (lf 11476787339) (lf 761931) (lf 107215269855256) (lf 11476787339)) (node (lf 10478164980977407000588) (lf 16443547845) (lf 138554572824700) (lf 10478164980977407000588)) (node (lf 855787295240175770) (lf 136905641320661) (lf 11275583518) (lf 855787295240175770)) (node (lf 113813078204559) (lf 3391773) (lf 1966262) (lf 113813078204559))) (node (node (lf 113259295359110) (lf 6241820701) (lf 13087522846) (lf 113259295359110)) (node (lf 123156108132504) (lf 136905372803241) (lf 11543969816) (lf 123156108132504)) (node (lf 140200686117023) (lf 17114783987) (lf 16107421726) (lf 140200686117023)) (node (lf 1745107) (lf 3424585) (lf 136353267253326) (lf 1745107)))) (node (node (node (lf 1597573) (lf 974871) (lf 3162467) (lf 1144050657008795768)) (node (lf 1677910035) (lf 1585320401457348688) (lf 1966275) (lf 1677910035)) (node (lf 1062952877763674276) (lf 16980484325) (lf 1376284) (lf 1062952877763674276)) (node (lf 14295801989) (lf 17114816747) (lf 1573036) (lf 14295801989))) (node (node (lf 11208302727) (lf 5973286937) (lf 3416479) (lf 10738630676)) (node (lf 101715631349909) (lf 1990891) (lf 16107724992) (lf 101715631349909)) (node (lf 20938948665) (lf 1144045712696983758) (lf 16643981340) (lf 20938948665)) (node (lf 12175328513094792527882) (lf 1148555360443547838) (lf 1135017068803883080) (lf 12175328513094792527882))) (node (node (lf 1946263563) (lf 614427) (lf 1597468) (lf 1946263563)) (node (lf 10551960965571011592206) (lf 7449944167) (lf 954846689523630104) (lf 10551960965571011592206)) (node (lf 1126004372394033306) (lf 9298276040563618513108) (lf 100067102146590) (lf 1126004372394033306)) (node (lf 5436465225) (lf 3359007) (lf 13423345736) (lf 5436465225))) (node (node (lf 106505) (lf 16980386013) (lf 954870333990141982) (lf 106505)) (node (lf 1351843) (lf 8855486620552901755048) (lf 12215058456) (lf 1351843)) (node (lf 106115691421857) (lf 16577781943) (lf 1008906382693105694) (lf 106115691421857)) (node (lf 1744981) (lf 3440975) (lf 16107864148) (lf 1744981)))) (node (node (node (lf 1204363) (lf 1728711) (lf 3195245) (lf 1117024663211278420)) (node (lf 10268893331) (lf 1013431976714764448) (lf 16913031292) (lf 10268893331)) (node (lf 7449600039) (lf 1957999) (lf 139649252048924) (lf 7449600039)) (node (lf 15503843527) (lf 2072701) (lf 15033794656) (lf 15503843527))) (node (node (lf 1122313) (lf 16711885013) (lf 3383707) (lf 12617777212)) (node (lf 2080612379) (lf 8929278100447367282850) (lf 954873085252239432) (lf 2080612379)) (node (lf 101717107875993) (lf 111830139851395719213236274) (lf 136351656640540) (lf 101717107875993)) (node (lf 15906513037) (lf 3162371) (lf 1135043457082949752) (lf 15906513037))) (node (node (lf 253967) (lf 1810587) (lf 109964249595932) (lf 253967)) (node (lf 8191210140627843104918) (lf 16040911015) (lf 774706007527112728) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 1135041812513980628) (lf 1135001674701570078) (lf 16980091053)) (node (lf 16174948559) (lf 3490079) (lf 1966272) (lf 16174948559))) (node (node (lf 1220629) (lf 794719) (lf 1144021518340046878) (lf 1220629)) (node (lf 125905692598437) (lf 15906726059) (lf 16107372568) (lf 125905692598437)) (node (lf 869299194305118368) (lf 13872496543863466164312) (lf 9371900839435329765406) (lf 869299194305118368)) (node (lf 134705007206549) (lf 3391829) (lf 136354475212896) (lf 134705007206549)))) (node (node (node (lf 7158066364012550996100) (lf 6510288981) (lf 3252619) (lf 720657313366704136)) (node (lf 12282224791) (lf 1892581) (lf 17047249022) (lf 12282224791)) (node (lf 1089971177395601554) (lf 140203907735787) (lf 139649520484380) (lf 1089971177395601554)) (node (lf 99135754527527676485877768) (lf 1139548161054572732) (lf 17047060606) (lf 99135754527527676485877768))) (node (node (lf 900803497552822404) (lf 15101272217) (lf 10200834072) (lf 134154378182736)) (node (lf 1269907) (lf 16443580645) (lf 1008922877850550356) (lf 1269907)) (node (lf 136902151184553) (lf 2007157) (lf 1135023662652096540) (lf 136902151184553)) (node (lf 100948774286038799349235726) (lf 3375385) (lf 13423263816) (lf 100948774286038799349235726))) (node (node (lf 113810124955787) (lf 6510321749) (lf 16107724828) (lf 113810124955787)) (node (lf 123705863954585) (lf 1621353597059760200) (lf 100066833661976) (lf 123705863954585)) (node (lf 12953575583) (lf 16712130803) (lf 109961766567966) (lf 12953575583)) (node (lf 16175079633) (lf 3211577) (lf 16107765832) (lf 16175079633))) (node (node (lf 117108257235091) (lf 1843423) (lf 1597622) (lf 117108257235091)) (node (lf 8486322021408760414342) (lf 200118431989860) (lf 1008906382290452504) (lf 8486322021408760414342)) (node (lf 614467) (lf 1121531563521802424) (lf 1966248) (lf 614467)) (node (lf 9002984002601856041108) (lf 3359067) (lf 16913399932) (lf 9002984002601856041108))))) (node (node (node (node (lf 1138821) (lf 778263) (lf 3490145) (lf 136352328237176)) (node (lf 116558232961156) (lf 12986944728738600517712) (lf 15033983072) (lf 116558232961156)) (node (lf 1044936279962452104) (lf 16980517101) (lf 10603446300) (lf 1044936279962452104)) (node (lf 11953940559313576148996) (lf 17114833147) (lf 139650191917182) (lf 11953940559313576148996))) (node (node (lf 13221666949) (lf 8120967257) (lf 3219847) (lf 1071944681774759950)) (node (lf 10330573028832560988180) (lf 1990887) (lf 138551552819324) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 140203773485263) (lf 14227767324) (lf 9076653869361651826838)) (node (lf 8560262138234951729288) (lf 14093884496544902529118) (lf 136351657066616) (lf 8560262138234951729288))) (node (node (lf 13624270987) (lf 1007709) (lf 900827138058944536) (lf 13624270987)) (node (lf 10478164998020038606868) (lf 16443547813) (lf 139654084452478) (lf 10478164998020038606868)) (node (lf 1126004373065187498) (lf 139104933028053) (lf 100066833711134) (lf 1126004373065187498)) (node (lf 8781650092566125297862) (lf 3440925) (lf 16644489336) (lf 8781650092566125297862))) (node (node (lf 1006739465) (lf 8389369885) (lf 100066498166814) (lf 1006739465)) (node (lf 123158188531870) (lf 132506789159081) (lf 100067102097432) (lf 123158188531870)) (node (lf 12819292319) (lf 16577880247) (lf 136350046027806) (lf 12819292319)) (node (lf 1728707) (lf 3490121) (lf 138552290541646) (lf 1728707)))) (node (node (node (lf 1204359) (lf 1777863) (lf 3309923) (lf 954873085050912840)) (node (lf 2080579607) (lf 1585320401457315920) (lf 16644333688) (lf 2080579607)) (node (lf 1062952877763625100) (lf 139104127590573) (lf 12215189532) (lf 1062952877763625100)) (node (lf 8412670170696942895236) (lf 2089211) (lf 13423181896) (lf 8412670170696942895236))) (node (node (lf 11208351879) (lf 8120901657) (lf 3441021) (lf 103364025614356)) (node (lf 7969822190145161576596) (lf 1925315) (lf 136352529645688) (lf 7969822190145161576596)) (node (lf 106115288719529) (lf 1085498367919587536) (lf 16912449564) (lf 106115288719529)) (node (lf 1695947) (lf 1148555359906676926) (lf 1008922876307046484) (lf 1695947))) (node (node (lf 1946263557) (lf 1007643) (lf 12215148572) (lf 1946263557)) (node (lf 10551960982613777399830) (lf 16040927463) (lf 131951596109848) (lf 10551960982613777399830)) (node (lf 1548349) (lf 1135043461982863588) (lf 1008900885134966814) (lf 1548349)) (node (lf 6510223439) (lf 3408159) (lf 13825998926) (lf 6510223439))) (node (node (lf 1225023080049508360) (lf 1810645) (lf 131954482855966) (lf 1225023080049508360)) (node (lf 1368227) (lf 7449976939) (lf 12886147096) (lf 1368227)) (node (lf 106115691389089) (lf 9372063017957968363702) (lf 1116992773750194206) (lf 106115691389089)) (node (lf 102762974726248130400632900) (lf 3457359) (lf 136353669906516) (lf 102762974726248130400632900)))) (node (node (node (lf 1597579) (lf 2023623) (lf 3244397) (lf 9298276022413756923988)) (node (lf 10671562903) (lf 1013431976714698912) (lf 17046683683) (lf 10671562903)) (node (lf 168228701880338) (lf 8523735147) (lf 1409052) (lf 168228701880338)) (node (lf 1646665) (lf 14020088513050675347548) (lf 1966252) (lf 1646665))) (node (node (lf 4899151881) (lf 14564368537) (lf 3408255) (lf 1098982773421408318)) (node (lf 1946378251) (lf 7315726437) (lf 131954818703432) (lf 1946378251)) (node (lf 136901614297257) (lf 16846332147) (lf 16107700252) (lf 136901614297257)) (node (lf 1062970472298791108) (lf 3293443) (lf 1144050656337707128) (lf 1062970472298791108))) (node (node (lf 5301854223) (lf 2056347) (lf 116559171977244) (lf 5301854223)) (node (lf 8191210140627843104910) (lf 16577781927) (lf 86871619387416) (lf 8191210140627843104910)) (node (lf 1564735) (lf 1135043461982748884) (lf 1144008873956327454) (lf 1564735)) (node (lf 132505178595529) (lf 3522847) (lf 16644571256) (lf 132505178595529))) (node (node (lf 46731190509587) (lf 778319) (lf 1490979) (lf 46731190509587)) (node (lf 1026915284114751620) (lf 16040943787) (lf 136349643374616) (lf 1026915284114751620)) (node (lf 106115624304800) (lf 13872496543863466033208) (lf 1409192) (lf 106115624304800)) (node (lf 9003002018649834406084) (lf 3424597) (lf 138553498501216) (lf 9003002018649834406084)))) (node (node (node (lf 1089541) (lf 5973385289) (lf 3408249) (lf 81372987424776)) (node (lf 1253401) (lf 1925349) (lf 13087801526) (lf 1253401)) (node (lf 7010591510958326464662) (lf 132507192090831) (lf 1490972) (lf 7010591510958326464662)) (node (lf 99135754527527676485861384) (lf 1139548160517701820) (lf 109963377999944) (lf 99135754527527676485861384))) (node (node (lf 900812294652502150) (lf 16711885001) (lf 10201096216) (lf 134156391448686)) (node (lf 1269899) (lf 15638241477) (lf 131955624009812) (lf 1269899)) (node (lf 136902151184537) (lf 68727329415253) (lf 1144030862041055260) (lf 136902151184537)) (node (lf 100949364644900102929465358) (lf 3408153) (lf 13825917006) (lf 100949364644900102929465358))) (node (node (lf 113810124955783) (lf 8389402717) (lf 138551552344092) (lf 113810124955783)) (node (lf 123708011454623) (lf 136905372803303) (lf 1116985076766146584) (lf 123708011454623)) (node (lf 17114341567) (lf 17114800375) (lf 113260301500446) (lf 17114341567)) (node (lf 132506252353737) (lf 3547567) (lf 136352864600136) (lf 132506252353737))) (node (node (lf 117108257235077) (lf 1827023) (lf 1573027) (lf 117108257235077)) (node (lf 1035927981061849222) (lf 132507057873069) (lf 1116992773347541016) (lf 1035927981061849222)) (node (lf 1614019) (lf 9187586568371679461560) (lf 16644374648) (lf 1614019)) (node (lf 9003002017000365523092) (lf 3318163) (lf 17047617662) (lf 9003002017000365523092))))) (node (node (node (node (lf 1204357) (lf 974919) (lf 3514795) (lf 138551351492732)) (node (lf 116558434312324) (lf 12986944728738600517712) (lf 1966115) (lf 116558434312324)) (node (lf 15772000427) (lf 139104396091565) (lf 131951998779420) (lf 15772000427)) (node (lf 14295834821) (lf 2072827) (lf 1144052855092527228) (lf 14295834821))) (node (node (lf 13221798021) (lf 6510288921) (lf 3375485) (lf 10738581518)) (node (lf 10330573028832560988168) (lf 1892547) (lf 139651064447102) (lf 10330573028832560988168)) (node (lf 1515577) (lf 140203773452495) (lf 15033171996) (lf 1515577)) (node (lf 8560262142083443769480) (lf 14093884496544902398014) (lf 138550680322172) (lf 8560262142083443769480))) (node (node (lf 13624500363) (lf 761883) (lf 131954482806808) (lf 13624500363)) (node (lf 10478164998020038606860) (lf 15369543845) (lf 92369177509912) (lf 10478164998020038606860)) (node (lf 1126004373065187482) (lf 136905641205973) (lf 131952670916638) (lf 1126004373065187482)) (node (lf 8781650092016033906830) (lf 3490077) (lf 16912924796) (lf 8781650092016033906830))) (node (node (lf 122893) (lf 15101305045) (lf 107214598815774) (lf 122893)) (node (lf 123158188531864) (lf 136904835670185) (lf 954857689203769368) (lf 123158188531864)) (node (lf 17114325175) (lf 17114783975) (lf 138549069316126) (lf 17114325175)) (node (lf 1990867) (lf 3293515) (lf 139651802185806) (lf 1990867)))) (node (node (node (lf 1335431) (lf 2023641) (lf 3211625) (lf 9150512912042392404040)) (node (lf 1677910023) (lf 1013431976714764496) (lf 16644595832) (lf 1677910023)) (node (lf 909375) (lf 15906676909) (lf 136350717116444) (lf 909375)) (node (lf 5302198343) (lf 2056435) (lf 13825835086) (lf 5302198343))) (node (node (lf 13355835527) (lf 15101272277) (lf 3506557) (lf 9002893894868871446548)) (node (lf 7969822186296669536392) (lf 1990851) (lf 138551552901244) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 132507124990160) (lf 17046683676) (lf 106115288719513)) (node (lf 1925323) (lf 1148553160883421374) (lf 136355549380728) (lf 1925323))) (node (node (lf 94567463469188) (lf 104576584825608356753915930) (lf 13087719452) (lf 94567463469188)) (node (lf 10551960982613777399822) (lf 15638257863) (lf 1134990677302804504) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 1135043461982863572) (lf 131952939352094) (lf 12953559213)) (node (lf 6510223433) (lf 3440927) (lf 14228652116) (lf 6510223433))) (node (node (lf 12013707411) (lf 16980353237) (lf 1134996726899245086) (lf 12013707411)) (node (lf 1400995) (lf 7449960523) (lf 116558433779736) (lf 1400995)) (node (lf 106115557171361) (lf 2039929) (lf 1135007172259708958) (lf 106115557171361)) (node (lf 102762089264516544363790356) (lf 3539279) (lf 138552693194836) (lf 102762089264516544363790356)))) (node (node (node (lf 1335443) (lf 2023575) (lf 3482023) (lf 1135043461646352504)) (node (lf 12282175639) (lf 1013431976446263456) (lf 17046986878) (lf 12282175639)) (node (lf 12282388627) (lf 8523735143) (lf 12215222300) (lf 12282388627)) (node (lf 57729259970569) (lf 14020088513050675216444) (lf 16644407416) (lf 57729259970569))) (node (node (lf 110512261243017) (lf 15101272265) (lf 3506559) (lf 16375873652)) (node (lf 10671579283) (lf 7047258181) (lf 1135017070347386952) (lf 10671579283)) (node (lf 136901614297241) (lf 16443662515) (lf 131954817695772) (lf 136901614297241)) (node (lf 990906280788394124) (lf 3358987) (lf 1144052855360962684) (lf 990906280788394124))) (node (node (lf 647183) (lf 9224371956932425629850) (lf 116561319460892) (lf 647183)) (node (lf 8191210140077751713934) (lf 15503777959) (lf 819742003800817688) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 2023543) (lf 12215107614) (lf 8523341855)) (node (lf 15101206729) (lf 3162419) (lf 16913006716) (lf 15101206729))) (node (node (lf 46731190542357) (lf 1040479) (lf 1491107) (lf 46731190542357)) (node (lf 127005875314855) (lf 15772246187) (lf 138548666662936) (lf 127005875314855)) (node (lf 106115490054304) (lf 13872496543862660726840) (lf 1491112) (lf 106115490054304)) (node (lf 8117540287063797563540) (lf 3490133) (lf 139653010145376) (lf 8117540287063797563540)))) (node (node (node (lf 10000343173) (lf 8120901717) (lf 3424633) (lf 9002866866674037407752)) (node (lf 31337759301641) (lf 1990885) (lf 109964250497096) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 140203907735783) (lf 1572892) (lf 9076653869361651925158)) (node (lf 8560262142083443769540) (lf 9335178535360133824700) (lf 113261912883278) (lf 8560262142083443769540))) (node (node (lf 900812294652502148) (lf 14564270233) (lf 13087473688) (lf 900812294652502148)) (node (lf 33537051025429) (lf 16443613413) (lf 131956429316192) (lf 33537051025429)) (node (lf 136901614182553) (lf 68727597867093) (lf 1135043453861691420) (lf 136901614182553)) (node (lf 100949364644900102929432590) (lf 3424537) (lf 14228570196) (lf 100949364644900102929432590))) (node (node (lf 86871016292486) (lf 6510321693) (lf 10603487262) (lf 86871016292486)) (node (lf 123708011454617) (lf 132506789388457) (lf 1134999475275661336) (lf 123708011454617)) (node (lf 106115691372703) (lf 16712130791) (lf 116558836432926) (lf 106115691372703)) (node (lf 696403) (lf 3195205) (lf 139651399532616) (lf 696403))) (node (node (lf 83572884127876) (lf 2089183) (lf 1597632) (lf 83572884127876)) (node (lf 128104447402121) (lf 139104127639725) (lf 1135007171857055768) (lf 128104447402121)) (node (lf 1630403) (lf 1121531562716496056) (lf 16912810108) (lf 1630403)) (node (lf 729159) (lf 3375457) (lf 139654620758136) (lf 729159))))))
set_option maxRecDepth 524288 in
private def p11968 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7c20ccc3dd0335029e115833b03fa060c0ce80a703311b6e02980ca8db305a436946d780761b56006807e8da70e341d546d187da0f42207c20b06e90fee12483a485b70bb415a82db05f60fec20746cf87060d641d246cd80a6055c068814304ed1b2e009807e87ef010c1fb43eb879e0fac13a40a784120dc405346c984120662363c35904ed1b161ac869e8d5b06bc12b43d387a60342219c43307e1193613280770c9a1aca34bc1570d2d1a8604680b301951a6605c80d68ca3096c19f86410ca207b234ac25f051202cc337c3ff0867196c06543b18c9e1004144437d86fa0ec2215c359084b0e0c13b437d862606fa0d2c23d05ce0df40d24423885a0e5a1aac1ad03890d3e1aa829f069d1086110833f04c207c433b864f04161ab220fc24b0375000600083b688330da41d54377877e0f9c11683770d45104e11680770d660fce1f980a2881b099c117828e858f0d641c18666804f009c16380f486fb08541be440b84d20a3a0c8c191033d101e133829284f30624330427584ea1a5201fc279007d0ff6131866e874f09cc34c428d84e61a82067c279019d0456139828c81d303a408a418582f206120ddc275037507c60ef81f083db077c0f6428b84e60a2a13bc277074d032e13c80ca81a309e406843a984ee0ea21d2c277074906fe13a81be837b09d40de43e5880e0f921efc42507bd0fee212841287cf108420f433388560cca127c433049d0106219804083570ff40d5429988460a621d9c42307650cce20c83328533102c14c43b7881a0a62127c3fb049d06ae1f381aa80830edc02040cd84f20332143c273050d07d6118826d03e919ae12086c48cbf04dc335464781da197a19cc27f0c8d03d607580f4831b05f40c641e983ce0ce2038c1e900e103ee07680fa81fb03b407e429584f60a52149c27b05250a3e13d828e81f303b407c41fd83c607f20fbc1e303ed07ee0f181fa852f09ec14b410981de04220e2c27d0389071e13e81c6876309fc1d843ad84fe0eb208dc0f1023518fe078863e81a70a0406940d5850203521d5c27f07550ebe13f83ae852308dc14846b982ca1ae2332c3850cc91ad60b086b48c8b08dc32240998502026206bc28101ad1a56065824b03750a161138273014e1a5414243e182ca026c090429184f609a40eb829087af0f5c1f043e987d210ba34ec27b0d391a0613986808d6708b413286b2851309cc144466782ae051206dc0db0d050f8e13c808d01990f7621083e287930f741e443cb84f6199a100c3cb040608040a246c586c204dc1bf41ef83be07ba1bbc20b06ed1b0e17884168d83063c0cd46b186ba0dea1dac27f0d621682000c00107fa0ed234bc25f0166197613c869687ef03bc32e43e9880e0fda1dcc3dd07710bce21983e8815303bc17940a18152080c05041f583c607d220dc28102ca106a351c2210d451afe03b80c4828b09dc0a246bd845a09940ef8077067e07c420ec41d06e91aee0b0827f08351ace0ef80770d651ae6140809b0172035a35bc27f0d611a7e139825d07061a7a08fc15904f6106a08ec11d042e047a1e3c3c7080e10ba0a2c14501991ad61b486a984fe1aa2359c33f03e11ac60b3841a8d5f09ec11d82928d070a04341441d8c9e1072336c273044a097433646ad883a0dd220bc36306ce0aca1f6c41707d91aae19d86928d530e141d546a7806a029a352c26b0d251a8e03b80a48d43089412f82888d3f0e9c34582888d3b09a40ed828e8d270544349469b806a028a321c2810c851a6611181cf050d190e0ad86428d03097c340438183c60e0234bc681011a102406683d587ba0f5234ac403077f10841df4693870e0e6a12ac27f02c6034c12a83aa8d230e2c1c482b283f3078c13681f88d1f078c0fc41f5830e07d2330c1e303e910162038404807f02cc0468661019900f601e8003007d19d613c805301a119be03b81df0cdd10c61bf82bb06a50c7e18d831f05650f2e13b828907fe10cc1e584310ce919ae120866a8cff09ec33f46778442077c33b468d847a0b841bf468b87fe1a2621984308cf7077c19d867a8d0f01940614685870e09c4182839c8d07059404d86428d03089c144467f8466099c14946498c920e5a214c42b085119f6200864087eb10841fa467b83e219443204679885210ac21a467783e202941f9c3f308560ef233ac0cd04160e9a339c38d06ba19c613f815d075519be0f883f508420f14062466d872e0a24324c649085119ae04b80ac87a7101c1e9466986c20dea325c64b01890f0e21583c28ccf09ac149466584fe0d741d5466387060e5a330c0c5079610cc1e042d784660dea16ac2d705aa086220dc38d06d20eaa20ac2c306990e0613381f886f30de4107838087670ecc00043d7883610521d0c42307ad0e661cc82510741197e01680f885e70bcc084465d85ea042232dc4330795196627a80350bb9195e02382568cab09ec0f1822f0431194e13d823905250ca617a832883530e441c782b2834706a410681a2847f08fc05746518802193e21583f28c9b030c1fa84210789192e1e1864988561002102c20b040a0e9a323c38d0759191613d81d704d20a3a186c387073d05161d3814387a6101c21b40b7828a09540a14099813202dc06b42ff85fe0c3415946438172034a320c2730436096c1444285844e0a1231fc06f0235) (ReplayFast.packedGroup 6 0x8bc190412d847604b2069c0dd01a502b6097809701590fce06f840681b30364321431f86ce0d8c348831f07590f7e05c8281070e09c412b43cb83ca05fc120835d04310ec6241833f09250ea611782670cc10e160be82af054208d41a6866086ef0c6426240cd84160332170c17d02fe0b821bac23303ed0d1612081e502fe0d8404b82188643099c0fb430b800601fa180c22107f90bde11c835d05ed0bee059820085a702cc1424245848a093432e40fb85a603ea176c2ed05f50bd601582f185a203e2161c58502ae1512158c2230c190a161c1820084a3086c376423184820dfa0e2c319075102b611d80df0159064e119826f068a19820c8c321032607120c4c26d035a074c18081890369061e35483630cca05440c38399046206441508385073a09bc1a841878462064415680150622042411881910d5200641b186b50236061a118c0ef02a203c405b419182a20e140c881fd84e20c2c1ce419182a21aa41c283ad082e0bc417a82510739061e0a880b682730744147412d81be0f2a052c14100cf04e4033842c80df06f4035c243050d019e21a80a500d6019c09d812d024e171403781c9039e07342e185bb032216f2037c68108060efc1ee83e704be089c136818703fa01cc03780a1041600d41ba85bb067607d20c3c2270306061c2dd80350d920a120fec22703ee07f4118833b0b760dd401a83f285470a8c00482b100fe0d34347419185ca08c40c840a580ce04b4052422d81e203bc05b40a5845e1a742e1406f845a0292012c22f04ce009419b863f00dd094e0b7829280df0d3416181f6804b1a3c330806f004a01fa128c25104a60522035c12d0b81019e033813b025a1712033c06b00ce04b42e3406b883a01ac0968127084201dc28e41b3871a19c2035c1390859019e09c812d09d604b4033806b0b81035605c80d480d704ec09685c5025a16fc11383df025a049c12d83b10676147403b86810802100c32783bf06ee07bc05082d9032e060c01985bb034618ac0b7839900d606cc31044e382b605d21d8c3b100ee10d6096851c8763096c11383b0877b0aac1a843bb84b60ec215fc15b01a90956188839c80cf04b428e812d027213ac096825501ba0afc03385be871702ec08d42bf811a155a033c07704c6049c096813b04aa171411680dd014a19dc1dd83bd06760cfc32d83c300ce1a942b340678166032c03380c284ab04b409d82bf0a6604ec15f85ed025a04e409d83df057e0e2c27e40d381a60a4c107821104a9034e129825102c6034c219c163075510b609684ea825709a409542bf883a0f7c09d8139057e0d3c219838b085a13da219c52d085b0cfc31b42bf825a1474135841d027604e40968127057d0e2e03b862a857f098c10f8151070e1a4c1ce833b057e0d4415882af0b4e13ac2e480770715107609685be87d702cc1f143e9860e0e621efc139000d03d60c783de8047008c16280f487bf00d41f543cd87d2198a1c5c35908390e26046856c864f041c159412b83b60a5201ec03d0b21021e0a886f6807b138c2c5803d01ba1454043812b07161522095c58b04c60e2419383db0256154c2a886f30d660e0c1ac833f086a0fd413b842d02aa0e5c2ba814d0ddd04ae0ce808d0166088403b812b067e055c1f183cf077e028c01a859c82570234059822100ee098c2d983410dd60f341e783c30c9e0efc06181ef0d46028c026812a87b708e434e432787b6152c0ce83270b490e2621983df09ce0fc419d819d071215521efc4330b3e10cc1ef811f0b6d139e08f85b4886710cc32685a4810f03742a7819d0676021c35285b0810f067419d83df0b5e0fc42d1403d89c600f428a858b0b2a164c03b84e704c6054433d866881070f0c33e4007810e001c0414669860a0e622d5c15b02e100f628a858b09c6165401e859885c308f4170819e807b00f42d58592807b164c273858902620d84346807704c6190437a84010a92193c0af809b03e2048419d837905c600f408b858d010600d430e464d8ce616a22d5c6410de610022d3c38502a20574361869287f304641a9438b84d61aac0ce438986d205841d5838904720e2a1f8c239079304c4334419d811a02cc110807704c606740f883f107f2196c1e486870195167e08f85548b3b19142d544338a96169c1efc08d01661934359841300ca10ca1edc54b0472088403b82690c8a0a3c2ce81c903a200d42cf818f07d504ae01a812b030a0f7c1ed46f782b205c2379c64f0de51bd606480e28de71acc2cb46f18302095a377c12d02e119d60ab86748ddb096c1434431811a0e0c1ac86cc871704c41b484310d610bde1d583af0d620dfc1c58389059a0aec159404785ee011c08446eb82ae0f8a361c39d057e1aa436183ac8dd30e340a346e785ce0dfa2d6c0550195139e37384e7044e16b2373c221043613a2193c33f0b4d0c96193832505650f961f2842e8dc31b8406542a5854a0d3219ac335069902c604b80b08dcb02cc06246e384820b8c09f837e87630ec40f842c1831a0b040dc41e9823207a2057c241027e02ba370c20903751b7e0df81bd0412092c0654407845e101a14bc23703ba0a5a329c2690ca51b6e04680b30db51b7617183788323061c0c8441d883a07c21f5c08d00aa028c1df83ea87e7082c14240d3842e034a0ccc18f00aa06641f5419d87e6)) (q (ReplayFast.packedGroup 6 0xc0c03084810016006402b8619068a03f404484210902015c0e682830016006400a801104b6082421640fd89020c0c02b8011002a01841538619068a03f431182ad07960cac31281cd0632044c23984c500d60b8425c430381b20904143c303093908f621f848f047a004414380150b460dd400580190102004401d8015093e10b42508035083908f62478287047a0b8418185c2850f0a0c24080150022018412d837501c60a1c170846d00aa189a143c227039a0a1c1ff865b00160064040828301c6004401d8415011a16b413a80b308a51056234844908d600d420a42e183b20b8220ac0770c35016602c841486eb05f4005801900fe09b41ba4585811a02cc2d644c181720afa037c25f0166073402a806f03fe161225bc0150022168a22ec25f0d7d116619f80df0c6d10d619f84b6836f015431440238642008c1d4419182fa05fc11b81dd0321013e0be800b03020054134869d0c8a076c11781b7036a0c2402740d780c6035a20ec0770c39064e0be800b00320054008846b0326107212dc25b08b20994131845c84b7097412f825b086912ee1ed8645096911760be84c1032612ea21ac17d0016006400a8011086a064c22e45a7870e0e7a2d2c17d0016006403f8320812708cc1b080928b47018c35c439f850202e41cf42e7844a0b9a042c00b00320214056438584ce0e12181c3610502026c04942d382ae0b4a0ccc08d03310bf618182fc8b3f16242cc858b0aea05640a886ee8b1b037420340b1825e02c2148c2910b19167603b80070c5510de115869a85eb09a40094199845600d40cc40d181fe0bd2035c05500d610dc06842dd86be0b741bf401f803e1b5a2c2c0cb07fe080c143418984da06222a8c0dd0d05108e0ed840c848f098c12343f581c2101a1b8c0e701ca025434c42cf83c608cc0988219024a0dfc16782e30c8d06fe01a81cb00d9063e0c781cb037d07be03b81ee85cf0cfc1dd424d84c6154208ec3f5049a108a053c26300ee030a050c2e70239027e05380730142028c1b8809e86f709bc12b431184e20c441ce40c7818e198a0d3c0530829047611e81a681e303c4076811c866f0d8409b82410cd60dec15d833680cb01940514045808a018a226c44d0ba910ae21585f882f7030c025817a830f05740c3413f848204fc37342bf81ba0afa2aac13106c204822a9c15708ad05160ab814487f30d840ac813d012e048412083c90cd60aec1fc4457844a1b1222ac20f0db10fee35682b2806300c407c43f786ba1b621f7c26b060f0c1c1cec38702a60e720c6c2bd03190a2e11586a68027037c357400d801a004c0314209816619bc145419b82d202e43698339042e0fdc06b4029805200ec0028062813f08ac104809f03350fb606f803c837b0bcc34481bc87a308d413683ae86a709041bd41e783c6079c1a941bd837e06f410383fa822b07340ff83ff08ae0452068c3ff01a10d1e09d81768547097c144424780ee00fa068c0d1019e080c2a941ff85e6196c0dd406f87a201bc1f681ff037d0456145811504860fba122c1cd048a0ffc1234279868e08cc13c40bb82a21a12038c0bb00e107b610d81ec83d30d940f44017802e0a8a20fc13102e101ae11181cf00aa01aa19bc33706a510661ff820582ae196c22a8204848f01540e6841f022a091c12181ff019e1b4420c43ef84060fba22ac05308a9115e123828a87df01541f781bc80d7063c0354437839a091220fc1cd051609141ff4275839a015411183a7031e0ffc03582f304e90816344865b02ae081433a406980d20a2a1e9c3ff051509561c38254838b055c1c181c507a610dc1018405081d0f4e0e2843700b20f4a0fcc23303f10a960ab85c8848b0bcc32d805501a2033c104841e828b0914046822506b20a940a2439f83ca1bc2196c25d0cc501c608b807084930c441cf41ed84b607b20e9c1d90659067e0e9818902fe0d520c8c2e5033d06260f1827d035a074c0c8818883ef073402a82f30cb6093412486e08317062c0fb41bb80aa1b7a035c3d10cb60fb41ff806b037506260c484568aa7091c143406f87a2196c1f683ff00dd154603b81f08a8b01cc0f045338d6e16e218fc31f075510560ab80ce87df0fbc1ea80ca858f023416342c186b2199a0dbc2c1036d05161ff8415028913f6112840e89cf1adc2e3448381e60b2220ac2470511103e12e8288878f080c20743af83ee105434743698d6e1702063c3c7018d08fe35b85f082cf0da40b383ae8267025c01b8133047d115e0d48256870308bc1c0442b88ae17ea1cbc33f072d0f8e0ab842a854b196c34483e285370a6c152434d85420abc1a6436d854e0abc1b6809288e30a8415382e888cb023436642ab82ba1194149429d853a0aac1a6441980aa06ea0b0c161083100ae081802b020909de1ac815704ed05b60b6863288df057419c42fd85fa0aca233c15d02e1119610786d284ff09fc1c686570291115e19f85ea805700ac07e4335866a0d3408c8146877b0a741de4277848a09da22ac24d019d0f8e363824d07c511362eb833f0b9d024e0bf81e5043101c60498070886b115422b801a885b113c226801a88431194233801a883b11bc238801a882f0da41b1811a8667086c32841e184be1b920d5c1e1066505ee0bd81aa879709fc1e5413984d204e21fec2390d61036604a80d88643) (ReplayFast.packedGroup 6 0x27e114809e83330d84167417b849605ea0c5c2cb05b5018e0e58198804f062405c80e0800b0014006830b00c5008e013802280f7062c174407180f601c2017c02f0ca9050e18e8107028502260e683190111024e1a4830c80fb002c13e8092803301f400c40b7816e0e2c0a440998d6e155a006c00d013105ce05c828106c205ca035c2d503c601ac13681a907f500de10a8036826b04d436e41ad80ee18b20b9c1730d7104760e883548063086416a80308103098c180811d0101069e1e681f082430d8404b8137066e04820d0c15307d105a60b4833883031b640b482170d31052e0b480b9029500460c08010833f1924207419b8042173a0b9c02f0431050e0d882f88247037c0b94115829e05c2081c65b02ae0faa080c393022900860108101025617aa080c02101ba157c01085eb07b617b401085eb03b6102c10781b30176037c08084cb0a7610c429e400f83420cbc00781ad0335040601085eb03b6102c05d80b3041e06cc2f7803b0be103b6059803b834e050c1f14021810e17a2007c331036a00840dc400984720bdc1ae8103001e0aa4076800901d60dfc175803b0201034609180d10cd5067609b836106a5066e0d7832a810f021c29240a182a6067201bc1d9006e0282043c5cf0336021c06c855e810f021c2df823f036e03d40cf8614836f02ec309819f88320a32043c5bf025e025c0ac8555010e0cda0cdc5250336173a073c0e70d05066e0cd84ef0b7e067c11f8683036e1a041ff86890bde17b40dec457021e1b3a0dbc1b7029e00f20dbc1310ded067e2df819b036e067c11f41b78ce617c42f780f50abd066e27785bf0336057c1c381510172051c08c8151070e09c434981fd083e0d420cdc68107fe196c35a819b0db615ca0cdc6970abd00fe0ab803e81eb097c1694045829e066a017c02f0426095c07a804483430cbc1668330833f157c2f6814509dd06360f1837a804300840c6419d870e09c41244197871a0c7a0c9c40307ce1004327822303da065c1b9406d80da09420c8c2390271013e027810882ff0d5c103837c81af05a406b400380061b5207bc0f70249020e041845c800b0014365401182fe002c0088323038d062e15e82bb0cc105f612f83a682070d7411c83fd05760dfa07ec22f075d0336066842480bf040c2ba40158b2e0cfc2c840118022005402f40f9867e18ea07ac27d0426070c12b40d781721ba2061c21b01ad02f611580f4810b08840f7405984e20162040c221049901ae136827880c309b40cf405982a20952027c0bd04fd01361af82d1046100e61c781e8803309b40c5401384c6013403c80c2801703f400584af00161274240806b0016004c35b81c50961004e07e800b095e002c00c8443093a1204009806b0896002c2c283d508720f8c35b84b080331214240801300d603f400580c906de0abc00a82a100220e141a58061095e0204254400b80260064005844b00d6120424280590935006635b847a80170abc07e82a100260dbc005817d06960c84039838504ce08bc027828f00d6004c24081d7088e12d411480f4801703f4005803909861204009806b0016006400880c9002a0184040c33f036d006601c817d075212f2005c17d075201ac22580fd0026002c04284a102fa0ea4225801300d603f40058085094a004c03580fd08961164005c17d0752002c22280f9033a12ca005c17d07520ec40c8804f0986002c0be83a9003202041b78471088e023403b84130c5e065c318419182fa0ea402784bc81eb072c07a40fd81fa04b6188858a81fb02ec07e411b8476038208ac3110b3d03f607e84aa80b3089405982a307fe196c02c40fd822a01ac0c380fd090104560a8838700d612fc135812d07361694223845b0676067425e40fd86ee0452035c06b08c6005400885a308c602e400a8011093a018c15f406b80d6118c00a80110b46128a035c46300d603640098015002202e40ad819300c61ae408d819301fa064425041938226056c009836f002a00440318699042201fa08dc2af0032046c1d8838702a2051a03fc17d0016006403f834d03f50646009822501ae12dc22740fd802a00442d1844081af01dc1dd406b88c6004c140836f0902005400880d700d612c40c884430226114434083ff0d120c6407e4191812a08d42d1836c822709bc2d3406b8902004c06b806b09620abc1b782a106960ab415384a9095e0cfc19583190c7903f636784ae81f310d425940d586e2035206bc6b7089e1adc06b838d073e09b425040d7871a0e7c12c8013044a0a24200864f00d61adc06b86b30949035e220816901720054008809501ad01ae0c081e507bd00e611b817d001605fc0088297032207740d080df0071004e07c846300d609a4009806b091e0f6c2554013891e01ac00985a501fa0f6c25e40fd889601ac247801304720a3c0e4848100d6123c1ed8447044201dc07a84ba819f02cc06740f9891e01ac07c8239050d03e600a801100c61302035c06b090902260de83d280db10241dc806c80d712042478283047a0c0c07e81930226096c0728209098a04f40e682a700220b8425c806b04ea055404484a706c2049437180f88413044c24083190229044e141830301fa064c2408473022611b20c9c67301c9044e17084690446073402b8319031e0bcc1ff8251081e064a07ec011002a))) (q (q (ReplayFast.packedGroup 6 0x2e4040868107fe1a2412f86b900a20224017802100660c4c0de848d00c2178a019c6cf091e12340c485e2805f097c04483830d02100c1df84010c9e0ffc344822700ee1acc04285e3030600bc051820b0d3e043c1d2402f806619642be82e503aa068a016c00101021a041ff8689037a17e2000c15b01021a042008429000200742bb813b0dba05c419d814d024500760ad8281013601fc35c40018002170c119815b01720a0404d807d02620d8409281c701e200ba000c5c301021a04200864f004202140c1817901860cf41a0833b00ee0e0c0ad8403077e0f0c1ff8689044e097c04d86b9026215541b0805101e2045c0928089005a122c24385e100b6006c00e80ad0416022c047869f074a044418b8315076e000401e80b500960102056c0a3086e00cc2ed81a50af501fe098836103320494010802d00fe030a022c14b008a035a03fc33b00fd020627586b7010202ec2794081810213d427b84f9051a0ffc34481bc81030204275809f82b6054420f408189d60d840ad809b0262049407881c701720a0421f84f701020084119802e810313e41c186b906c2056c04d8131024a00b410d84f301020cec00f814d02e10206098807f826a0bc41bc407b8d9e1712035c07f0bf9018e27e840307ce1004214822504be0cfc1ca81af06e5017e1c8814280930d6c058403d848605ea018c0c30041009602481be8047086c158401f84ba067a005c1e3046600c2004c035013d000e004800305ea14ca004c10100060bd411d869d0a69000e1348645000608e41ed81390526007c129816b004605340058009099a0a0c00240238006007c1348239052605ac12983db0c8a04e40058009020209a400182390526007c12983db0c8a04e406e85c30a6e0d841bf82d90a72018c283401f84d2000c11c829301c20fdc141814d000a000c1ed8534800709a414180250006074409c8295041e008c00f814d000a14aa011c16b0da5007e001802503a21034056831302a200840a681010a5a14bc1c180d10d9d000e001806b004a09a4322803d081a101c11781db02de05440b58101071a0eac1b3836300f603f400f814f0046041426c403d804a040c134814f007a0aaa001c003004a040c069806b04d219140a6805f081a101c0e4815102d60204132838d02c20eac1d6838906c60c4c07e80730ada02cc06283c1078a07fc1df84370c1d020620681db0c2d017e00180250206034c0358645004201dc05e4003804a0204203816b02a205bc20681db045e040c1348645071a0eac1d6816106ce0d8c03d80fd0006007c0a78023020a03ec02f4081804a01ac0818151004205341c681610102171a081c10100d503e634e820f036501ae2958529004a191434e81db045e1484291802102a2072c1a780f90a5900962e9802504d20c141ce858a804b04740818269029a1adc01280e1080e0a4c0cd820f0da605542988501048e04ac2b8402582061adc08e8269029a1b640c08169041e0d9c147806b029614c4012819b0a021814095c0810c0d0476081812b0d3a115407041038a3e040614180db829a001205ec5650bba02f42f140d18cf2031e130839681030cfc04040b186860b5a056c11d041a04e204bc3d7030901ae0e08328807f09940634027858217ca00bc09b02e500160028017004e166c2c9806b007e165a035c0b30b3e16242c5808d07e20cec09184270cb616b40c8858e807f02cc163859e804f02b40a78005002e009c01f8157012e1bdc2e0403f807e053c03585c707de170a01fc265007e01cc03b802107020cec0918103084d009e05680170bee02c40a78026816308bc34e85fc815b001400b85d90ba202b42e78157048d02b604e80c907e901ae0ac80da802f005c2c9806b000a005c2e08159035a17da04bc16d0c7101ae2e880178202001400b80b101a208ec06f80ad0cfe025c0358588815b037c1f9802104c601ac2cc8291002a08740d38073015a1622068c01701a213dc11c80c909d60f2419d81230372109a0d6c14f01b7055c31c40d189ea03b427b40b1800a005c27c806b0b35025e09e809706c202c419b80d080d7037c0a78632802f005c2ec85d7016600ec2ea400582020012013c09d0359001606d8005004e158403581d380ce15e2035c5c100d6057c0b841b1835206c2035c14f0b2500be0f1806a804f00bc01385670ad208e432281910816156c2ae81c9045600d42ab836102620fc41bf833b05b2048c1f286c0835b008400381ac836b053c37b4027813a037433f802680ff0c642f0402f805e15942b3856904ca01fc0108077036901fe2118562805f037404e858d004f16740104005800a174400bc3db0ba5001606d85590ba216e4002819b089a02042eb40058ba6099c117809d002e01fc04d80b90d721a0c0b2802f01fa009c002402f84ce09ec1b2838f005d071e1b2811907c1036e06d858b038e13a406c854c838f036c2c581c701b215220e3c58b09a61544272412384ca198a06dc1c701b613c42e880d90ac1036e0e980db0ab20564097814f0245074e276855109a9071e0e981c709f603642b541d38c06071e2dc814f038e135c06f8632838f037431940f786d603da0e2c3190b79070e18481d28373081426a41b78d6e13e20dac21f067e069a0d8c327029106be15a82ec82970e340a5408584c6021200cc2350031) (ReplayFast.packedGroup 6 0x1462005c00b0026056400082830045002e004800b02a21662009c01102a205640978170802300242cc800b80160036004800d0a29002e004851500121aec2a480f50b35002602c8009004e171a004c0270012170c21185c30012000c0088467001d002601385c1005e000400d814f0052170c00c834701c60044003823305c60dfc1ab800b022a0554000826500120e0c34f82fb0446156a004c011000e08cc171800b05ba00ac08a8155009200043398569048a004c32d83ff02fa184425c80088037009c0a7801b005e004401681710b82055400e8556805f009c28e402d8022053c2d540298aee009e00881b48037053c0088466803303ac07783090215004602c80190022037401440198022019c00c812f023e04c400d80270a8615fc059857d00761602013c5130a061444218850e8037131c26e84e109a203b426f40198022019c093801b01be006426d802707b619cc16186450a8e02341f583cf077e0a2c2c1402780ce1432007c64503b60c24134800e8037004432980198022019c17a81408023074c00880670002142a008c01100360064016802702621702016c527003300b40178131003600440188601003215ba018c5c901ea155a017c02d00360044033802e805b00b4098851c805b004400d802d0a0a00c4297401b825e1704008813d025e14742ab85c901ea006c30440278bee1584278808d0bea02cc1c18026805f15f4146868b005d00b629f8541005a1422018c5530a5500be2a1802f0b0e09dc26f402f81ea1602016c145099d006e14683ff0d12006c2e440118d6e00442e080070a39004633980670022036420d814080231adc016814f02ba08b433985c30022065c0ba829f01560f42016c673014900a60a784e2803b02cc12f82850c16007427e402381c605d200fc3c30a8a197a00bc0b304be0e0c196803f003e109c21782030cb6101403480ca800f001c05d8017005d00761ff865b0025005e0c380068027014c06740078042086c12f828907fe00040038567040a139c30040078052005c003815d071a1adc1d68313064601bc2de40078042097c00b80b3000e00b400985c500461722009c21b04be0a2420083c30166004c20183e7013a007424a84990bfe014c173833f0d2a01cc03a83c7041602442c0812902660f642ef83b3039e064c025806c805b086c14483ff0d12196c09e83f90b1204540aa80cd0b91005e0008017013215a200bc00108be1184010821b04be0a2420183e7080210a41ff80070706155c1fc80170ac900a62fd80210436097c144840307ce00b4014802f0ce60d3c2ca848b091217e4215805306661a542e181830416059c01c8373064a0b642bd80f3061e0b22017c0210436097c144802d07fe08142fe40298042086c12f8289005a0ffc179865b005e05741c686730bc207340dd805503ee05fc01485f8805f0bcc32d85e1039a01ac0dd402d8002158a00bc01705ce02fc063401d8436097c20c8288800f001c010821b0c8200b427580210436001c320802d07fe100401784f508060f9c059801d036d00be339820509f100b620183bf08020f0c1ff865b016601dc04686a100ca029a003c2830002008426a8077000d008e320840307ce10041ff80b308ea11e400b85c6803b10f427b843b002d006e1d183590b8e0a9421240198d2e13fa003c00701c618aa00bc3590d12086c0ef825f04e60cfc17386cf06660e0c1b9807505960adc127806305de10441d0829901d206aa004c2fd00be0022000c001001a14ca000c001001a1762005c037027d0006006812d0746003423e800d0bb200342eb802300160034141801d08ae055406a8001002e017402d85b908fe01c400c801a8053097c144840307ce100421482e7067e031c060839506e601b40c9818a8047002c00680230bae065412f8383003a0d6427e83ff08021a2421486cf010e0ccc173833f00f20e5403182b9012d008e005800d0bae097c006802305120ffc34481bd003b00342ea4017801a097c2e680570111002e000800d0b7209041b780950502007409b8361033a19ac0b281250576048400580ff009a079c05781a903e6005a00ec3450959003606c8001800216e4000828301cd0006000838d003a058c21983ad0646003420b8044803b00742e14025841e0d8c1d7401d8d76000600080bb0b86057c0008081004a02e40a883870d720524021801d03420c1c19d826f006100960af800102a202e41c381470232052435c8043045a020404d857b00ce03dc00e81070052008401280c28053044c13782ff01260aca00ec09f05020072012c33b0141007602380a9021206341de8398801303cc159400180021804000800902b602e404086810802193c12f8493092200742e3809b0d72014404485e5004a00841a780850072060c2bf806701ee16640a781b105fa0b7c24140258922124c0c4401d803a171a004c5fb0003020434084010c9e0004016802f0bfe1acc010815b0b36053c2e484030bfe126c24b80b90312179c0e680090612015c20483b90d7200a414e829b066a0cac15d82c50386043401285de8053179c02b83ff05e607d42ef8029006a063c087861e801309b41df83dd067607d400485de805f00742e4402d8bfa000600080b901021a04200864f07fe1a24016802f0b8a01ec23b86b3062607140308020805f)) (q (ReplayFast.packedGroup 4 0x46008801a8033001c1b785d7029a00342ec83830cda113419d84fd08020f0c06480190b7200e428f81e100e60f4200ec5330bb1003600385328017000400d80b3000e053432080830b72100400f84ec800f00740ae8673001a006c0058151029a14742e385c5000e13f420083c303c201cc13680250da50076006801b0016054428e85c70b92097c0598383054a080200dc559000615840058556803300242ac814509d90046000851e801f003c008401582a60042009c5d300130024008c01d0b2600441ed85948023162c00e801b0042166400985930b2e166c00881eb069e16240ac8593002207ac00c833f02ae18d2009c0210b160e3401181610026166400c834f002a18da011c01d076900861c9859e8037007428a858b0042006c2c985510a9100862c5838d004205842a54021803a162c06986bb0b41006e2c580db0b26165c2a480d9003500762c5800b0b11006e2c584e500360d5c1ac81b30b51006e2cf801103d600642c586bd024e05da00cc3ed0b15004600880190036108c2a7401b8b1a162a00cc58b0032047c2cd801b016600ec2cf401b8b16167c28d838306b20fcc23284c88033004c2cf8517016600ec2d4401384ce162c00181e302ba0e340d9846f06c6170c18d804f016d0046010858a8017004405d800b0012) (q (ReplayFast.packedGroup 2 0x175a000c0050ba2147c000855901ea0072002c69d000a08bc00740058d3a083c13481db01f21b64147811b0529000e0018007029a149c002800306d2001e0038011000e147c0648007002a175c12e80190baa00342ec8003029a005c05980e50676002c2e781f503f2172c039864b02f9006600a80070032) (ReplayFast.packedGroup 0 0x26002400180010d0a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11968 : (runProg 5 (evenMask 217) (s11968,get4 s11968 0) p11968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h27 h64 h72 h78 h87 h90 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u24 (R u23 (R u8 Z1204 8) 23) 24)
  have u20 := (R u24 (R u23 (R u8 Z1207 8) 23) 24)
  have u32 := (R u24 (R u23 (R u8 Z1209 8) 23) 24)
  have u56 := (R u24 (R u23 (R u8 Z1211 8) 23) 24)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11968 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u43 Z2213 43),Z3759,(R (R Z5652 u26 26) u90 90)⟩,⟨(R Z507 u78 78),(R u109 (R u107 Z2421 107) 109),(R (R Z4444 u26 26) u90 90),(R Z507 u78 78)⟩,⟨(R Z1036 u88 88),(R u102 Z2772 102),(R (R Z5017 u32 32) u56 56),(R Z1036 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z3104 u128 128),(R (R (R Z5351 u20 20) u26 26) u90 90),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u65 Z68 65),(R u43 Z2246 43),Z3861,(R (R Z6916 u64 64) u128 128)⟩,⟨(R Z586 u16 16),(R u113 Z2509 113),(R Z4492 u27 27),(R Z586 u16 16)⟩,⟨Z1409,Z2819,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1409⟩,⟨Z1885,(R Z3210 u128 128),(R (R Z5449 u22 22) u27 27),Z1885⟩⟩,⟨⟨Z218,(R u107 Z2278 107),(R Z4076 u27 27),Z218⟩,⟨Z688,(R u113 Z2554 113),Z4704,Z688⟩,⟨(R Z1463 u90 90),Z2963,(R Z5192 u78 78),(R Z1463 u90 90)⟩,⟨Z2032,Z3451,(R (R (R Z5593 u26 26) u27 27) u90 90),Z2032⟩⟩,⟨⟨(R Z348 u72 72),(R u45 Z2335 45),(R (R Z4203 u26 26) u90 90),(R Z348 u72 72)⟩,⟨(R (R Z824 u72 72) u78 78),Z2671,(R Z4951 u20 20),(R (R Z824 u72 72) u78 78)⟩,⟨Z1605,(R u107 Z3035 107),(R (R Z5242 u26 26) u90 90),Z1605⟩,⟨(R u45 (R u43 Z2114 43) 45),Z3635,(R (R (R Z5634 u26 26) u56 56) u90 90),(R u45 (R u43 Z2114 43) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u43 Z2223 43),Z3764,(R Z5705 u27 27)⟩,⟨Z512,(R (R Z2458 u16 16) u64 64),(R (R (R Z4454 u26 26) u56 56) u90 90),Z512⟩,⟨(R Z1091 u87 87),(R u102 Z2776 102),(R Z5071 u78 78),(R Z1091 u87 87)⟩,⟨(R u102 Z1774 102),(R u109 Z3143 109),(R (R (R (R Z5431 u22 22) u26 26) u27 27) u90 90),(R u102 Z1774 102)⟩⟩,⟨⟨(R u65 Z115 65),(R u43 Z2250 43),Z3874,(R (R Z7172 u64 64) u128 128)⟩,⟨(R Z591 u16 16),(R u113 Z2514 113),(R Z4568 u32 32),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1434 u20 20) u26 26) u27 27) u32 32),(R Z2836 u87 87),(R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90),(R (R (R (R Z1434 u20 20) u26 26) u27 27) u32 32)⟩,⟨Z1889,(R Z3235 u64 64),(R (R Z5453 u22 22) u27 27),Z1889⟩⟩,⟨⟨Z247,(R u45 Z2309 45),(R Z4124 u78 78),Z247⟩,⟨Z724,Z2574,(R (R Z4906 u22 22) u78 78),Z724⟩,⟨(R u93 Z1516 93),Z2989,(R (R (R Z5209 u22 22) u26 26) u90 90),(R u93 Z1516 93)⟩,⟨Z2049,Z3458,(R (R (R Z5597 u26 26) u27 27) u90 90),Z2049⟩⟩,⟨⟨(R u8 Z357 8),(R u109 (R u102 Z2357 102) 109),Z4220,(R u8 Z357 8)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2675,(R Z4961 u22 22),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1614 93),(R u107 Z3044 107),(R (R Z5246 u26 26) u90 90),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z3680,(R (R Z5638 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z2230 107),Z3810,Z5801⟩,⟨(R u43 Z530 43),Z2483,(R (R Z4462 u26 26) u90 90),(R u43 Z530 43)⟩,⟨(R u23 Z1163 23),(R u102 Z2780 102),(R (R Z5086 u20 20) u78 78),(R u23 Z1163 23)⟩,⟨(R u107 Z1815 107),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5437 u22 22) u26 26) u90 90),(R u107 Z1815 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u107 Z2270 107),Z3880,Z7285⟩,⟨Z616,(R u113 Z2519 113),(R Z4588 u32 32),Z616⟩,⟨Z1446,(R (R Z2892 u88 88) u128 128),(R (R (R Z5128 u27 27) u32 32) u78 78),Z1446⟩,⟨(R u109 Z1930 109),Z3263,(R (R Z5504 u22 22) u56 56),(R u109 Z1930 109)⟩⟩,⟨⟨Z300,(R u109 Z2316 109),(R (R Z4152 u32 32) u78 78),Z300⟩,⟨(R Z749 u16 16),(R u113 Z2605 113),(R Z4921 u20 20),(R Z749 u16 16)⟩,⟨(R u93 Z1549 93),(R Z2996 u90 90),(R Z5219 u22 22),(R u93 Z1549 93)⟩,⟨(R u102 Z2077 102),Z3464,(R (R (R Z5612 u26 26) u32 32) u90 90),(R u102 Z2077 102)⟩⟩,⟨⟨Z455,(R u109 (R u102 Z2363 102) 109),Z4248,Z455⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2708 113),(R (R Z4986 u26 26) u90 90),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1673 u88 88) u128 128),Z3067,(R Z5274 u32 32),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2178,Z3707,(R (R Z5642 u26 26) u90 90),Z2178⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z2241 107),Z3835,(R Z6108 u16 16)⟩,⟨(R u107 Z551 107),(R u49 Z2505 49),(R (R Z4467 u26 26) u90 90),(R u107 Z551 107)⟩,⟨(R u93 Z1293 93),(R u23 Z2807 23),(R (R (R Z5098 u22 22) u56 56) u78 78),(R u93 Z1293 93)⟩,⟨Z1859,(R Z3206 u128 128),(R (R (R Z5441 u22 22) u26 26) u90 90),Z1859⟩⟩,⟨⟨(R Z188 u72 72),(R u107 Z2274 107),Z3886,(R (R Z7775 u64 64) u128 128)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u49 Z2528 49),Z4620,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1456,Z2942,(R (R Z5174 u56 56) u78 78),Z1456⟩,⟨(R u102 Z1993 102),Z3399,(R (R (R (R Z5588 u26 26) u27 27) u32 32) u90 90),(R u102 Z1993 102)⟩⟩,⟨⟨(R u23 Z320 23),Z2329,(R Z4172 u78 78),(R u23 Z320 23)⟩,⟨Z809,Z2628,(R (R (R Z4939 u20 20) u26 26) u90 90),Z809⟩,⟨(R u93 Z1599 93),(R u43 Z3005 43),(R (R (R Z5237 u26 26) u32 32) u90 90),(R u93 Z1599 93)⟩,⟨(R u102 Z2087 102),Z3581,(R (R (R Z5616 u26 26) u32 32) u90 90),(R u102 Z2087 102)⟩⟩,⟨⟨Z477,(R u45 (R u43 Z2395 43) 45),(R (R (R Z4423 u26 26) u27 27) u90 90),Z477⟩,⟨(R Z985 u87 87),Z2731,(R (R Z4990 u26 26) u90 90),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z3100 u128 128),(R (R (R Z5347 u20 20) u26 26) u90 90),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2204,Z3715,(R (R (R Z5647 u26 26) u56 56) u90 90),Z2204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z2214 43),Z3760,(R (R Z5667 u27 27) u32 32)⟩,⟨(R (R Z508 u78 78) u90 90),Z2435,(R (R Z4448 u26 26) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1037 u88 88),Z2773,(R (R Z5057 u20 20) u78 78),(R Z1037 u88 88)⟩,⟨Z1731,(R u45 Z3108 45),(R (R Z5354 u20 20) u27 27),Z1731⟩⟩,⟨⟨(R u65 Z69 65),(R u43 Z2247 43),Z3866,(R Z7054 u16 16)⟩,⟨(R Z587 u16 16),(R u113 Z2510 113),(R Z4496 u27 27),(R Z587 u16 16)⟩,⟨Z1410,Z2821,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1410⟩,⟨Z1886,Z3211,(R (R (R Z5450 u22 22) u27 27) u56 56),Z1886⟩⟩,⟨⟨(R u65 Z232 65),(R u45 Z2299 45),(R Z4084 u32 32),(R u65 Z232 65)⟩,⟨(R Z693 u16 16),(R u113 Z2556 113),(R Z4716 u56 56),(R Z693 u16 16)⟩,⟨(R u93 Z1513 93),Z2975,(R (R (R Z5195 u20 20) u26 26) u90 90),(R u93 Z1513 93)⟩,⟨Z2035,Z3452,(R (R (R (R Z5594 u26 26) u27 27) u56 56) u90 90),Z2035⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u45 Z2336 45),(R (R Z4204 u26 26) u90 90),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z825 u72 72) u78 78),Z2672,(R (R (R Z4953 u22 22) u26 26) u90 90),(R (R Z825 u72 72) u78 78)⟩,⟨Z1608,(R u107 Z3037 107),(R (R (R Z5243 u26 26) u56 56) u90 90),Z1608⟩,⟨(R u109 (R u107 Z2129 107) 109),Z3654,(R (R Z5635 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u43 Z2224 43),Z3765,(R Z5706 u27 27)⟩,⟨(R u43 Z516 43),(R (R Z2459 u16 16) u64 64),(R (R (R Z4456 u26 26) u56 56) u90 90),(R u43 Z516 43)⟩,⟨(R Z1143 u88 88),(R u102 Z2777 102),(R (R (R (R Z5075 u20 20) u26 26) u78 78) u90 90),(R Z1143 u88 88)⟩,⟨(R u102 Z1775 102),(R u109 Z3145 109),(R (R (R (R Z5433 u22 22) u26 26) u32 32) u90 90),(R u102 Z1775 102)⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z2251 43),Z3875,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z603,(R u113 Z2515 113),(R (R Z4576 u32 32) u56 56),Z603⟩,⟨(R (R (R (R Z1435 u20 20) u26 26) u27 27) u32 32),(R Z2839 u87 87),(R (R (R Z5124 u26 26) u78 78) u90 90),(R (R (R (R Z1435 u20 20) u26 26) u27 27) u32 32)⟩,⟨(R Z1913 u38 38),(R Z3260 u128 128),(R Z5479 u22 22),(R Z1913 u38 38)⟩⟩,⟨⟨(R u8 Z249 8),(R u45 Z2310 45),(R (R (R Z4140 u26 26) u78 78) u90 90),(R u8 Z249 8)⟩,⟨(R Z746 u16 16),(R u49 Z2576 49),(R Z4915 u78 78),(R Z746 u16 16)⟩,⟨(R u93 Z1518 93),Z2993,(R (R Z5210 u22 22) u27 27),(R u93 Z1518 93)⟩,⟨(R u8 Z2056 8),Z3460,(R (R (R Z5608 u26 26) u32 32) u90 90),(R u8 Z2056 8)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R u109 Z2358 109),Z4232,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2677,(R (R (R Z4979 u26 26) u27 27) u90 90),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,(R u107 Z3045 107),(R Z5253 u27 27),Z1654⟩,⟨Z2155,Z3683,(R (R (R Z5639 u26 26) u56 56) u90 90),Z2155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z2232 107),Z3811,(R Z5857 u56 56)⟩,⟨(R u107 Z542 107),(R Z2484 u128 128),(R (R Z4464 u26 26) u90 90),(R u107 Z542 107)⟩,⟨(R u23 Z1166 23),Z2787,(R (R Z5087 u20 20) u78 78),(R u23 Z1166 23)⟩,⟨(R u107 Z1827 107),Z3158,(R (R (R Z5438 u22 22) u26 26) u90 90),(R u107 Z1827 107)⟩⟩,⟨⟨Z141,(R u107 Z2271 107),Z3881,(R (R (R Z7369 u16 16) u64 64) u128 128)⟩,⟨(R u45 Z622 45),(R u113 Z2521 113),Z4600,(R u45 Z622 45)⟩,⟨Z1447,Z2916,(R (R Z5135 u27 27) u78 78),Z1447⟩,⟨(R u102 Z1985 102),Z3317,(R Z5506 u22 22),(R u102 Z1985 102)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R u109 Z2317 109),(R Z4156 u78 78),(R u23 (R u8 Z308 8) 23)⟩,⟨Z773,(R u113 Z2614 113),(R Z4922 u22 22),Z773⟩,⟨(R u93 Z1554 93),(R Z2997 u90 90),(R Z5220 u22 22),(R u93 Z1554 93)⟩,⟨(R u102 Z2078 102),Z3465,(R (R (R (R Z5613 u26 26) u32 32) u56 56) u90 90),(R u102 Z2078 102)⟩⟩,⟨⟨Z459,(R u45 (R u43 Z2383 43) 45),Z4252,Z459⟩,⟨Z922,(R u113 Z2714 113),(R (R (R Z4987 u26 26) u56 56) u90 90),Z922⟩,⟨(R Z1674 u128 128),(R Z3073 u64 64),Z5302,(R Z1674 u128 128)⟩,⟨Z2200,Z3708,(R (R Z5644 u26 26) u90 90),Z2200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z2243 43),Z3854,(R Z6748 u16 16)⟩,⟨(R u107 Z557 107),(R u113 Z2506 113),(R (R Z4468 u26 26) u90 90),(R u107 Z557 107)⟩,⟨(R Z1304 u90 90),Z2815,(R (R Z5101 u22 22) u78 78),(R Z1304 u90 90)⟩,⟨Z1862,(R Z3207 u128 128),(R (R (R Z5442 u22 22) u26 26) u90 90),Z1862⟩⟩,⟨⟨(R Z189 u72 72),(R u107 Z2275 107),(R (R Z4069 u26 26) u90 90),(R (R Z7842 u64 64) u128 128)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u113 Z2550 113),Z4676,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1457,Z2946,(R Z5181 u78 78),Z1457⟩,⟨Z2018,Z3432,(R (R (R Z5589 u26 26) u27 27) u90 90),Z2018⟩⟩,⟨⟨Z341,(R u45 Z2330 45),(R (R Z4176 u56 56) u78 78),Z341⟩,⟨Z810,(R (R Z2651 u20 20) u56 56),(R (R Z4940 u20 20) u27 27),Z810⟩,⟨(R u93 Z1601 93),(R u107 Z3028 107),(R (R Z5238 u26 26) u90 90),(R u93 Z1601 93)⟩,⟨(R u102 Z2089 102),Z3582,(R (R (R Z5621 u26 26) u56 56) u90 90),(R u102 Z2089 102)⟩⟩,⟨⟨Z489,(R u109 (R u107 Z2409 107) 109),(R (R (R Z4424 u26 26) u27 27) u90 90),Z489⟩,⟨Z986,(R (R (R Z2757 u22 22) u38 38) u56 56),(R Z4997 u27 27),Z986⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z3101 u128 128),(R (R (R (R Z5348 u20 20) u26 26) u56 56) u90 90),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2205,Z3733,(R (R (R Z5648 u26 26) u56 56) u90 90),Z2205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z2221 43),Z3762,(R (R Z5669 u27 27) u32 32)⟩,⟨(R (R Z510 u78 78) u90 90),(R Z2456 u64 64),(R (R Z4452 u26 26) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1041 u88 88),(R u102 Z2774 102),(R (R (R Z5060 u26 26) u78 78) u90 90),(R Z1041 u88 88)⟩,⟨(R Z1754 u38 38),(R u109 Z3134 109),(R (R Z5362 u20 20) u27 27),(R Z1754 u38 38)⟩⟩,⟨⟨(R u65 Z70 65),(R u43 Z2248 43),Z3868,(R Z7065 u16 16)⟩,⟨(R Z588 u16 16),(R u113 Z2512 113),(R Z4508 u27 27),(R Z588 u16 16)⟩,⟨Z1411,Z2827,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1411⟩,⟨Z1887,(R Z3232 u64 64),(R (R Z5451 u22 22) u27 27),Z1887⟩⟩,⟨⟨(R u65 Z233 65),(R u45 Z2300 45),Z4088,(R u65 Z233 65)⟩,⟨(R Z694 u16 16),(R u113 Z2557 113),(R Z4720 u56 56),(R Z694 u16 16)⟩,⟨(R u93 Z1514 93),Z2984,(R (R Z5196 u20 20) u27 27),(R u93 Z1514 93)⟩,⟨Z2043,Z3454,(R (R (R Z5595 u26 26) u27 27) u90 90),Z2043⟩⟩,⟨⟨(R u8 Z354 8),(R u45 Z2339 45),(R Z4206 u27 27),(R u8 Z354 8)⟩,⟨(R (R Z827 u72 72) u78 78),Z2673,(R (R Z4954 u22 22) u27 27),(R (R Z827 u72 72) u78 78)⟩,⟨(R u93 Z1610 93),(R u107 Z3041 107),(R (R Z5244 u26 26) u90 90),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z3658,(R (R Z5636 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z2228 107),Z3773,(R Z5755 u32 32)⟩,⟨(R u43 Z519 43),(R (R Z2460 u16 16) u64 64),(R (R Z4458 u26 26) u90 90),(R u43 Z519 43)⟩,⟨(R Z1147 u88 88),Z2778,(R (R (R Z5076 u20 20) u27 27) u78 78),(R Z1147 u88 88)⟩,⟨Z1781,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5434 u22 22) u26 26) u90 90),Z1781⟩⟩,⟨⟨(R u65 Z126 65),(R u43 Z2252 43),Z3876,(R (R Z7264 u64 64) u128 128)⟩,⟨Z614,(R u113 Z2516 113),(R Z4580 u32 32),Z614⟩,⟨Z1444,(R Z2889 u88 88),(R (R (R Z5125 u26 26) u78 78) u90 90),Z1444⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z3261 u128 128),(R Z5494 u22 22),(R u109 (R u102 Z1918 102) 109)⟩⟩,⟨⟨(R u8 Z258 8),(R u45 Z2311 45),(R (R Z4142 u27 27) u78 78),(R u8 Z258 8)⟩,⟨(R Z747 u16 16),(R u113 Z2602 113),(R (R Z4917 u56 56) u78 78),(R Z747 u16 16)⟩,⟨Z1519,(R Z2994 u90 90),(R Z5217 u22 22),Z1519⟩,⟨(R u8 Z2058 8),Z3462,(R (R (R Z5610 u26 26) u32 32) u90 90),(R u8 Z2058 8)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R u109 (R u102 Z2360 102) 109),(R Z4240 u56 56),(R (R u8 Z375 8) u16 16)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2682 49),(R (R (R Z4981 u26 26) u32 32) u90 90),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1657,Z3047,(R Z5255 u27 27),Z1657⟩,⟨Z2176,Z3684,(R (R Z5640 u26 26) u90 90),Z2176⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z2238 107),Z3813,Z5860⟩,⟨(R u107 Z545 107),(R Z2485 u128 128),(R (R Z4465 u26 26) u90 90),(R u107 Z545 107)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R u23 Z2802 23),(R (R (R (R Z5089 u22 22) u26 26) u78 78) u90 90),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z1837,(R Z3179 u64 64),(R (R (R (R Z5439 u22 22) u26 26) u56 56) u90 90),Z1837⟩⟩,⟨⟨(R u8 Z159 8),(R u107 Z2272 107),Z3882,(R Z7375 u16 16)⟩,⟨(R u45 Z627 45),(R u49 Z2523 49),(R Z4608 u56 56),(R u45 Z627 45)⟩,⟨Z1448,(R u113 Z2924 113),(R (R (R Z5153 u32 32) u56 56) u78 78),Z1448⟩,⟨(R u102 Z1990 102),Z3325,(R Z5507 u22 22),(R u102 Z1990 102)⟩⟩,⟨⟨(R u8 Z309 8),(R u109 Z2327 109),(R Z4166 u78 78),(R u8 Z309 8)⟩,⟨Z774,(R u113 Z2616 113),(R (R Z4924 u26 26) u90 90),Z774⟩,⟨Z1572,(R Z2998 u90 90),(R Z5221 u22 22),Z1572⟩,⟨Z2081,Z3467,(R (R (R Z5614 u26 26) u32 32) u90 90),Z2081⟩⟩,⟨⟨Z466,(R u45 (R u43 Z2393 43) 45),(R (R (R Z4421 u26 26) u27 27) u90 90),Z466⟩,⟨(R Z934 u90 90),(R u113 Z2720 113),(R (R Z4988 u26 26) u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z3075 u64 64),(R (R (R (R Z5314 u20 20) u22 22) u26 26) u90 90),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2202,Z3710,(R (R Z5645 u26 26) u90 90),Z2202⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z2244 43),Z3859,(R (R Z6763 u64 64) u128 128)⟩,⟨Z565,(R u113 Z2507 113),(R (R Z4476 u27 27) u32 32),Z565⟩,⟨Z1407,Z2816,(R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90),Z1407⟩,⟨Z1863,(R Z3208 u128 128),(R (R Z5445 u22 22) u27 27),Z1863⟩⟩,⟨⟨(R Z192 u72 72),(R u107 Z2276 107),(R (R Z4071 u26 26) u90 90),(R (R Z7852 u64 64) u128 128)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2551 113),(R Z4680 u56 56),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1458,Z2952,(R Z5182 u78 78),Z1458⟩,⟨Z2020,Z3433,(R (R (R Z5591 u26 26) u27 27) u90 90),Z2020⟩⟩,⟨⟨Z344,(R u45 Z2332 45),(R Z4184 u78 78),Z344⟩,⟨Z813,Z2659,(R Z4949 u20 20),Z813⟩,⟨(R u93 Z1602 93),(R u107 Z3031 107),(R (R Z5240 u26 26) u90 90),(R u93 Z1602 93)⟩,⟨Z2092,Z3620,(R (R Z5622 u26 26) u90 90),Z2092⟩⟩,⟨⟨Z500,(R u109 (R u107 Z2419 107) 109),(R (R (R Z4430 u26 26) u32 32) u90 90),Z500⟩,⟨(R Z988 u87 87),Z2764,(R Z4999 u27 27),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3102,(R (R (R Z5349 u20 20) u26 26) u90 90),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2206,Z3756,(R (R (R Z5649 u26 26) u56 56) u90 90),Z2206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z2222 43),Z3763,(R (R Z5670 u27 27) u32 32)⟩,⟨(R (R Z511 u78 78) u90 90),(R Z2457 u16 16),(R (R (R Z4453 u26 26) u56 56) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1077 93),Z2775,(R (R Z5069 u56 56) u78 78),(R u93 Z1077 93)⟩,⟨(R u102 Z1768 102),(R u109 (R u93 Z3141 93) 109),(R Z5417 u20 20),(R u102 Z1768 102)⟩⟩,⟨⟨(R u65 Z71 65),(R u43 Z2249 43),Z3873,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨(R Z590 u16 16),(R u113 Z2513 113),(R Z4512 u27 27),(R Z590 u16 16)⟩,⟨Z1413,Z2830,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1413⟩,⟨Z1888,(R Z3234 u64 64),(R (R Z5452 u22 22) u27 27),Z1888⟩⟩,⟨⟨(R u65 Z239 65),(R u45 Z2301 45),(R Z4108 u56 56),(R u65 Z239 65)⟩,⟨(R Z695 u16 16),(R u113 Z2558 113),(R (R Z4905 u20 20) u78 78),(R Z695 u16 16)⟩,⟨(R u93 Z1515 93),Z2986,(R (R Z5204 u20 20) u56 56),(R u93 Z1515 93)⟩,⟨Z2048,Z3456,(R (R (R Z5596 u26 26) u27 27) u90 90),Z2048⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R u109 Z2356 109),(R Z4208 u27 27),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z829 u72 72) u78 78),Z2674,(R Z4960 u22 22),(R (R Z829 u72 72) u78 78)⟩,⟨(R u93 Z1611 93),(R u107 Z3042 107),(R (R Z5245 u26 26) u90 90),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z3668,(R (R Z5637 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z2229 107),Z3794,Z5799⟩,⟨(R u43 Z521 43),(R Z2482 u128 128),(R (R Z4460 u26 26) u90 90),(R u43 Z521 43)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R u102 Z2779 102),(R (R Z5085 u20 20) u78 78),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u43 Z1789 43),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5436 u22 22) u26 26) u90 90),(R u43 Z1789 43)⟩⟩,⟨⟨(R u65 Z127 65),(R u107 Z2269 107),Z3878,Z7276⟩,⟨Z615,(R u113 Z2518 113),(R Z4584 u32 32),Z615⟩,⟨Z1445,(R (R Z2890 u88 88) u128 128),(R (R (R Z5126 u26 26) u78 78) u90 90),Z1445⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z3262 u128 128),(R (R Z5503 u22 22) u56 56),(R u109 (R u102 Z1924 102) 109)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R u45 Z2312 45),(R (R Z4144 u27 27) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z748 u16 16),(R u113 Z2604 113),(R Z4919 u78 78),(R Z748 u16 16)⟩,⟨(R u93 Z1547 93),(R Z2995 u90 90),(R (R Z5218 u22 22) u56 56),(R u93 Z1547 93)⟩,⟨(R u8 Z2067 8),Z3463,(R (R (R Z5611 u26 26) u32 32) u90 90),(R u8 Z2067 8)⟩⟩,⟨⟨(R u65 Z440 65),(R u109 Z2361 109),Z4246,(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2693 49),(R (R Z4985 u26 26) u90 90),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1663,Z3052,(R Z5256 u27 27),Z1663⟩,⟨Z2177,Z3688,(R (R Z5641 u26 26) u90 90),Z2177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z2240 107),Z3830,(R Z5869 u56 56)⟩,⟨(R u107 Z548 107),(R Z2486 u128 128),(R (R Z4466 u26 26) u90 90),(R u107 Z548 107)⟩,⟨(R u93 Z1292 93),(R u23 Z2805 23),(R (R (R Z5090 u22 22) u27 27) u78 78),(R u93 Z1292 93)⟩,⟨Z1853,(R Z3181 u64 64),(R (R (R Z5440 u22 22) u26 26) u90 90),Z1853⟩⟩,⟨⟨Z187,(R u107 Z2273 107),Z3885,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨(R u109 Z657 109),(R u49 Z2525 49),Z4616,(R u109 Z657 109)⟩,⟨Z1449,(R u113 Z2928 113),(R (R Z5161 u56 56) u78 78),Z1449⟩,⟨(R u102 Z1991 102),Z3361,(R Z5508 u22 22),(R u102 Z1991 102)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R u109 Z2328 109),(R Z4168 u78 78),(R u23 (R u8 Z310 8) 23)⟩,⟨Z776,(R u113 Z2617 113),(R Z4925 u27 27),Z776⟩,⟨(R u23 Z1592 23),Z2999,(R (R (R Z5235 u26 26) u27 27) u90 90),(R u23 Z1592 23)⟩,⟨(R u102 Z2086 102),Z3553,(R (R (R Z5615 u26 26) u32 32) u90 90),(R u102 Z2086 102)⟩⟩,⟨⟨Z472,(R u45 (R u43 Z2394 43) 45),(R (R (R Z4422 u26 26) u27 27) u90 90),Z472⟩,⟨Z971,(R u113 Z2726 113),(R (R Z4989 u26 26) u90 90),Z971⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z3077 u64 64),(R (R (R (R Z5340 u20 20) u26 26) u27 27) u90 90),(R (R Z1677 u88 88) u128 128)⟩,⟨Z2203,Z3713,(R (R Z5646 u26 26) u90 90),Z2203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u43 Z2245 43),Z3860,Z6861⟩,⟨Z573,(R u113 Z2508 113),(R Z4480 u27 27),Z573⟩,⟨Z1408,Z2818,(R (R (R (R Z5117 u26 26) u32 32) u78 78) u90 90),Z1408⟩,⟨Z1884,Z3209,(R (R Z5447 u22 22) u27 27),Z1884⟩⟩,⟨⟨(R Z193 u72 72),(R u107 Z2277 107),(R (R Z4072 u26 26) u90 90),(R Z193 u72 72)⟩,⟨Z677,(R u113 Z2553 113),(R Z4696 u56 56),Z677⟩,⟨Z1459,Z2958,(R Z5190 u78 78),Z1459⟩,⟨Z2021,Z3434,(R (R (R Z5592 u26 26) u27 27) u90 90),Z2021⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u45 Z2333 45),(R (R Z4201 u26 26) u90 90),(R (R Z347 u72 72) u87 87)⟩,⟨Z822,Z2667,(R Z4950 u20 20),Z822⟩,⟨Z1604,(R u107 Z3033 107),(R (R Z5241 u26 26) u90 90),Z1604⟩,⟨(R u45 (R u43 Z2103 43) 45),Z3633,(R (R Z5624 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R u109 (R u107 Z2420 107) 109),(R (R (R Z4432 u26 26) u32 32) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1025,Z2769,(R Z5000 u27 27),Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3103 u128 128),(R (R (R Z5350 u20 20) u26 26) u90 90),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u43 Z2212 43),Z3758,(R (R Z5651 u26 26) u90 90),(R u43 Z2212 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11968 ok11968)
