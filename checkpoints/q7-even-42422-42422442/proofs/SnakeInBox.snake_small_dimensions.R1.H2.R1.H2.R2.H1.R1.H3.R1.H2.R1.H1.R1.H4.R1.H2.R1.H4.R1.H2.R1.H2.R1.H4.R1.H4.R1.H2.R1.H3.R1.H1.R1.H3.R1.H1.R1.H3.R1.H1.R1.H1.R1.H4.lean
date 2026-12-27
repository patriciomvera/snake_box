import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 9298113859841822457880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 8559919828922833928200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676933)) (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 129753983303820) (lf 15033171996) (lf 129753983303820) (lf 129753983303820)) (node (lf 100949364644900102929465358) (lf 17181016076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110016824881924623630630988)) (node (node (lf 1225023082331209736) (lf 3252619) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1098979476296204436) (lf 102266661453876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470204565) (lf 13154648132) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107241)) (node (node (lf 119307817394313) (lf 1008922875703066708) (lf 119307817394313) (lf 119307817394313)) (node (lf 2089151) (lf 139651399532616) (lf 2089151) (lf 2089151)) (node (lf 8389369941) (lf 936849882931986480) (lf 8389369941) (lf 8389369941)) (lf 17114816755))) (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 1134999473395925020) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 90169080578056) (lf 128107668906121) (lf 128107668906121)) (lf 16577847527)) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 130854635782286) (lf 7600923341861002149928) (lf 130854635782286) (lf 130854635782286)) (node (lf 5436465229) (lf 17181032462) (lf 5436465229) (lf 5436465229)) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 139650057355316) (lf 4362543157) (lf 4362543157)) (node (lf 1777863) (lf 6789149506826970382372) (lf 1777863) (lf 1777863)) (lf 16577896691)) (node (node (lf 12550627475) (lf 17046986878) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 123159127523406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517712) (lf 104465550524466) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1153060609606975708))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 954865381221548060) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 1153022668803866632) (lf 13893197963) (lf 13893197963)) (lf 128108608430249)) (node (node (lf 1946263557) (lf 3539291) (lf 1946263557) (lf 1946263557)) (node (lf 1089973376486105250) (lf 123156577386536) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 7584096337) (lf 6789203541226405904404) (lf 7584096337) (lf 7584096337)) (lf 13503584177088541573222)) (node (node (lf 954846693886673028) (lf 1335324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716906541208) (lf 139650460008506) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272277) (lf 107763145932836) (lf 15101272277) (lf 15101272277)) (lf 13724904574675183108148)) (node (node (lf 104464343285902) (lf 7084306412609045069848) (lf 104464343285902) (lf 104464343285902)) (node (lf 125907840344261) (lf 139653010145376) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 17181376568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1153061709118619886))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 1342130965958639626) (lf 1080973869248479260) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724033677) (lf 7674512144379207122956) (lf 114912724033677) (lf 114912724033677)) (lf 7181262891)) (node (node (lf 1171591) (lf 3228009) (lf 1171591) (lf 1171591)) (node (lf 11363716797751741530132) (lf 13691617356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1080987069898653896) (lf 11007164452) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9372026984762366017742)) (node (node (lf 10330428896601853558792) (lf 12482723875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 8855446067257749012544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 107763280150566) (lf 1810635) (lf 1810635)) (lf 974951)) (node (node (lf 10773348927599102173218) (lf 8855274908481676066840) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4899528711) (lf 12751364158) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 17181573200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1157564759124345024)))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 131951596797976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 720657313366704136) (lf 110514274869385) (lf 110514274869385)) (lf 15369543845)) (node (node (lf 110512261111943) (lf 3260741) (lf 110512261111943) (lf 110512261111943)) (node (lf 11476983951) (lf 16912449564) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 81373390077966) (lf 131405666967695) (lf 131405666967695)) (lf 139104396091627)) (node (node (lf 3422773267) (lf 3375485) (lf 3422773267) (lf 3422773267)) (node (lf 4228325399) (lf 109963242962996) (lf 4228325399) (lf 4228325399)) (node (lf 9002984002601856041108) (lf 15973220462) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192074449)) (node (node (lf 7969714099905612644488) (lf 1135023665269669972) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 113263388508236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 13959299120) (lf 8389369885) (lf 8389369885)) (lf 16846250171))) (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 112161729380380) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 747672308155727880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15503777959)) (node (node (lf 5033517067) (lf 3391829) (lf 5033517067) (lf 5033517067)) (node (lf 7583703081) (lf 7527172394363048755240) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 10738630676) (lf 62128917192783) (lf 62128917192783)) (lf 9298240007368016167116)) (node (node (lf 83417800140907063963435012) (lf 1008913529116033048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543129) (lf 9298023806540972556346) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 828752495148138532) (lf 1728663) (lf 1728663)) (lf 16577880243)) (node (node (lf 1279072873654468628) (lf 756688302966538264) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 614467) (lf 9372081009808703979598) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 130853829984306) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 1135009369000722460) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 129751499767816) (lf 59928820162629) (lf 59928820162629)) (lf 132506789159081)) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 9002839851673342902292) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735787)) (node (node (lf 1677910035) (lf 1080956277062393896) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 8265042170506912530496) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 130852890460196) (lf 15101272217) (lf 15101272217)) (lf 139104664461525)) (node (node (lf 15101075617) (lf 954857689203769368) (lf 15101075617) (lf 15101075617)) (node (lf 125908377247941) (lf 630578720192692232) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 129755123646526) (lf 1876163) (lf 1876163)) (lf 1148555360443678910))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 13690830876) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886822541) (lf 1062937482385784844) (lf 130305886822541) (lf 130305886822541)) (lf 15906726059)) (node (node (lf 3288457229) (lf 3244397) (lf 3288457229) (lf 3288457229)) (node (lf 99517816152213) (lf 1008922876307046484) (lf 99517816152213) (lf 99517816152213)) (node (lf 679955) (lf 936839992696242214) (lf 679955) (lf 679955)) (lf 62129856946225)) (node (node (lf 10330573028832560988168) (lf 918839882200645667) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523358271) (lf 9372026958916594040896) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 130853024677926) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 15570985064) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 130857722298476) (lf 7047258181) (lf 7047258181)) (lf 1157563658807279808)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 837761893560287260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 10738532360) (lf 128107132035269) (lf 128107132035269)) (lf 7449927751)) (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040419471) (lf 8855247895680004816936) (lf 16040419471) (lf 16040419471)) (node (lf 936862535504150670) (lf 91268994875406) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104127639725)) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 4228276263) (lf 113261777895476) (lf 4228276263) (lf 4228276263)) (node (lf 729159) (lf 1071961175657136190) (lf 729159) (lf 729159)) (lf 141303419347153)) (node (node (lf 7969822190145161560200) (lf 15033172035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926222979120) (lf 131955086458956) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 16375513136) (lf 14832804045) (lf 14832804045)) (lf 1711436586065756252))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 131952938975260) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 1153012773199069192) (lf 5302231115) (lf 5302231115)) (lf 62129453998121)) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 7600977385056530694184) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 6567779561946705330196) (lf 62127843418185) (lf 62127843418185)) (lf 9298226494919463764140)) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638497305) (lf 9298077849736501100602) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108004269683425430) (lf 6789203550022498926628) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 68727329415253)) (node (node (lf 10805797007) (lf 900803493189877784) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 8560226096787239862322) (lf 141302345375905) (lf 141302345375905)) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3326257) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 927847081589604380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 8781505937789120135176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1049465172316979368)) (node (node (lf 112161729912970) (lf 3539297) (lf 112161729912970) (lf 112161729912970)) (node (lf 29140480991253) (lf 1008905284121002036) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579145) (lf 114359142055956) (lf 132505178579145) (lf 132505178579145)) (lf 140203907735759)) (node (node (lf 188423) (lf 102266125443130) (lf 188423) (lf 188423)) (node (lf 11585104751532957843482) (lf 9298077853035035983936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007709) (lf 93469628776486) (lf 1007709) (lf 1007709)) (lf 1135041812513980628)) (node (node (lf 319523) (lf 1144008873553674264) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 936825693877698572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 114362363281476) (lf 1892547) (lf 1892547)) (lf 141304358904033))) (node (node (node (lf 1122313) (lf 3244351) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 13825064988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 9395634188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15772246187)) (node (node (lf 5436219407) (lf 3211631) (lf 5436219407) (lf 5436219407)) (node (lf 134702591025317) (lf 15033794656) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728659) (lf 104464342564912) (lf 1728659) (lf 1728659)) (lf 62129722695761)) (node (node (lf 88520954929289) (lf 12885450816) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575611) (lf 8855355999663247949896) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 114360618450986) (lf 2056347) (lf 2056347)) (lf 8389615675)) (node (node (lf 125906229469349) (lf 109961363914776) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 2097247) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 17181868148) (lf 7315693605) (lf 7315693605)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 927833887449874460) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 1071944681372106760) (lf 128106595131529) (lf 128106595131529)) (lf 16040927463)) (node (node (lf 900812294652502150) (lf 3375437) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040583311) (lf 102265856147496) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 101164599672846) (lf 1712209) (lf 1712209)) (lf 132507057823917)) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437512784544570687510) (lf 9371900851529957670964) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 974919) (lf 1044949473497514064) (lf 974919) (lf 974919)) (lf 1153054011731837136)) (node (node (lf 3959660571) (lf 1135039058432458864) (lf 3959660571) (lf 3959660571)) (node (lf 141300197695649) (lf 8855392031758801862734) (lf 141300197695649) (lf 141300197695649)) (node (lf 794719) (lf 140751447654448) (lf 794719) (lf 794719)) (lf 141304224719085))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 1008905279020367900) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 1044909887320358920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13282160193960348811304)) (node (node (lf 13624500363) (lf 3359067) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 8855364989270316662824) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583965261) (lf 91269397528596) (lf 7583965261) (lf 7583965261)) (lf 62129856897103)) (node (node (lf 117108257235077) (lf 116559171977244) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973658265) (lf 116560715481146) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973385241) (lf 101166076067876) (lf 5973385241) (lf 5973385241)) (lf 68727329300533)) (node (node (lf 12819112079) (lf 1080947480969052184) (lf 12819112079) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214430625952) (lf 114361557975096) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358985919))) (node (node (node (lf 2617434119) (lf 3424565) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 12885426204) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724082829) (lf 639588116121894924) (lf 114912724082829) (lf 114912724082829)) (lf 7315742795)) (node (node (lf 5301723147) (lf 3309923) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864357) (lf 12483657786) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229322191048) (lf 17181081620) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114718443)) (node (node (lf 1237139) (lf 1597612) (lf 1237139) (lf 1237139)) (node (lf 855786745484361882) (lf 8855392024062220468288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 140748628820006) (lf 1007691) (lf 1007691)) (lf 9298262528114529304756)) (node (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 855774095529721892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 127557308317776) (lf 1925283) (lf 1925283)) (lf 141304224686273))) (node (node (node (lf 1677795333) (lf 3440961) (lf 1677795333) (lf 1677795333)) (node (lf 130303739076749) (lf 14227767324) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 7674674273965792755724) (lf 61028331806735) (lf 61028331806735)) (lf 68726792478797)) (node (node (lf 5436219401) (lf 3457393) (lf 5436219401) (lf 5436219401)) (node (lf 1098979476296319140) (lf 16912842876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632900) (lf 11946688562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312605488510992464)) (node (node (lf 101715631349909) (lf 13423370312) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 116561655005256) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 17181261866) (lf 6510321741) (lf 6510321741)) (lf 17114833147)) (node (node (lf 125906229436549) (lf 113259898847256) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 630578717843881992) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1153052359644790852) (lf 16443580645) (lf 16443580645)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9371900836136794882072) (lf 1368103) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 1152998479547695112) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906676901)) (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062944631225090188) (lf 1144037459110920220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 1153035863212032012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13429788193594314408036)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 4228325427) (lf 9297996781644673400884) (lf 4228325427) (lf 4228325427)) (node (lf 9003002018649834406084) (lf 13959954512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419363565)) (node (node (lf 119309428072601) (lf 1008922877850550356) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581121) (lf 9372081006510169096264) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 1044936275599491120) (lf 6241820701) (lf 6241820701)) (lf 17114816747))) (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 1144006672784883740) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 7010501413119470108680) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911047)) (node (node (lf 5033271307) (lf 3408207) (lf 5033271307) (lf 5033271307)) (node (lf 130854635749518) (lf 8265006128515753967656) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412361) (lf 8781505941087655018510) (lf 53331750412361) (lf 53331750412361)) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 3539327) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 8265006138411358617658) (lf 3825639465) (lf 3825639465)) (node (lf 2023641) (lf 91270471270436) (lf 2023641) (lf 2023641)) (lf 16846332147)) (node (node (lf 12550627467) (lf 17046683715) (lf 12550627467) (lf 12550627467)) (node (lf 140750441873568) (lf 131955220676686) (lf 140750441873568) (lf 140750441873568)) (node (lf 12986944728738600517712) (lf 114361155321906) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1153060609606910172))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160359) (lf 1008908577555300380) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634004080183119200394) (lf 104462731952136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132506789388489)) (node (node (lf 5167620109) (lf 3318163) (lf 5167620109) (lf 5167620109)) (node (lf 1089970077883973778) (lf 9298167911833444024360) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858317001) (lf 97866467393556) (lf 114912858317001) (lf 114912858317001)) (lf 13503521126143666995278)) (node (node (lf 954862087250813074) (lf 1597468) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565532782744) (lf 7527172407557188288576) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564368585) (lf 114360215797796) (lf 14564368585) (lf 14564368585)) (lf 139104664576213)) (node (node (lf 104463940632718) (lf 7822176175558769311768) (lf 104463940632718) (lf 104463940632718)) (node (lf 112713432342661) (lf 138554572243056) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 107764890763326) (lf 1892581) (lf 1892581)) (lf 1153061709118619838))) (node (node (node (lf 11208302727) (lf 3506487) (lf 11208302727) (lf 11208302727)) (node (lf 12550774955) (lf 13422362652) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 87970325856268) (lf 130306960662733) (lf 130306960662733)) (lf 16040960235)) (node (node (lf 13892706439) (lf 3342697) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740197) (lf 1144026467081896012) (lf 101716973740197) (lf 101716973740197)) (node (lf 696403) (lf 140748495519780) (lf 696403) (lf 696403)) (lf 1974385)) (node (node (lf 10330573011789929414664) (lf 12483584058) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 114360350015526) (lf 2056413) (lf 2056413)) (lf 17114783987)) (node (node (lf 10773348921001831055364) (lf 102264782405656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6912860231) (lf 13154017348) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 129757942218856) (lf 1876069) (lf 1876069)) (lf 1157564759124213952)))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 138548666662936) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035271) (lf 81372987424776) (lf 128107132035271) (lf 128107132035271)) (lf 9003074085041038983332)) (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040419495) (lf 17046683676) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 10738581518) (lf 131405532717199) (lf 131405532717199)) (lf 132507057873101)) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7986470969) (lf 112162266251316) (lf 7986470969) (lf 7986470969)) (node (lf 9003002017000365523092) (lf 16375873652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419363537)) (node (node (lf 7969822190145161576596) (lf 1144030866671910996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028280) (lf 9298086866831360507980) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 15570108464) (lf 15101305045) (lf 15101305045)) (lf 2072701))) (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 113261241024540) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 91268592222216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1908841)) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 7822320299542938452008) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 936836693356052500) (lf 6510223439) (lf 6510223439)) (lf 9298240007368016167084)) (node (node (lf 83418980732527781374738436) (lf 1080953530968047640) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 109963645616186) (lf 3825541145) (lf 3825541145)) (node (lf 2023623) (lf 11006246948) (lf 2023623) (lf 2023623)) (lf 16846315699)) (node (node (lf 1279072873654468620) (lf 810731499300290584) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 8855446078252865290324) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 134152364916786) (lf 123709890896033) (lf 123709890896033)) (lf 14093884496544902529118))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 1144016568389681180) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 130851011411976) (lf 59928820162573) (lf 59928820162573)) (lf 1080992019110461640)) (node (node (lf 94567463469188) (lf 3473761) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579237) (lf 139649252048936) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595529) (lf 1153022669609173012) (lf 132505178595529) (lf 132505178595529)) (lf 16175194347)) (node (node (lf 1677910023) (lf 13087604776) (lf 1677910023) (lf 1677910023)) (node (lf 11584834533905444192282) (lf 109964048269376) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564270233) (lf 134151425392676) (lf 14564270233) (lf 14564270233)) (lf 139104664461493)) (node (node (lf 123708011454617) (lf 1008900884732313624) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747289221) (lf 14161084424) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 130854635290686) (lf 1876131) (lf 1876131)) (lf 141304359002353))) (node (node (node (lf 11208417415) (lf 3440955) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 1135019264605519900) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 140748226920460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846282987)) (node (node (lf 5435940877) (lf 3309933) (lf 5435940877) (lf 5435940877)) (node (lf 134702322573477) (lf 1080980470345105492) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 11409817642) (lf 1745107) (lf 1745107)) (lf 62129856913489)) (node (node (lf 10330573028832560971784) (lf 918839882200670272) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341883) (lf 138551351017536) (lf 8523341883) (lf 8523341883)) (node (lf 1728667) (lf 134151559610406) (lf 1728667) (lf 1728667)) (lf 8523849851)) (node (node (lf 95119098552453) (lf 9371810764144247308312) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 15839420524) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 134156257230956) (lf 7047258149) (lf 7047258149)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 864783491727163420) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 882793497022201864) (lf 114912455598217) (lf 114912455598217)) (lf 7449927719)) (node (node (lf 756688309476966532) (lf 3424585) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819161231) (lf 98967321215016) (lf 12819161231) (lf 12819161231)) (node (lf 1071971074416656526) (lf 9529851918) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 130307900154029)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 4228276247) (lf 8265096207105371308084) (lf 4228276247) (lf 4228276247)) (node (lf 974937) (lf 140750240350270) (lf 974937) (lf 974937)) (lf 141303419314385)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 138552156323916) (lf 106115691389089) (lf 106115691389089)) (node (lf 16980353237) (lf 2097200) (lf 16980353237) (lf 16980353237)) (lf 1711436586065690716))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 1409052) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996939) (lf 828737101985349640) (lf 5167996939) (lf 5167996939)) (lf 13282160193960349040712)) (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 7822338313941447966760) (lf 3959840787) (lf 3959840787)) (node (lf 5436448841) (lf 6789140490831622602772) (lf 5436448841) (lf 5436448841)) (lf 9298240007367613317292)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 113262180548666) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 97867541135396) (lf 1777753) (lf 1777753)) (lf 68727329415221)) (node (node (lf 12819112091) (lf 918817891967795224) (lf 12819112091) (lf 12819112091)) (node (lf 46734412161093) (lf 131955623329876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 1153035865762168882) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 115457101795695841518534718))) (node (node (node (lf 2617319431) (lf 3162419) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 954868679756480540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827885064449117683724) (lf 1153029265873731592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1080992019110232232)) (node (node (lf 918828891447050372) (lf 3162467) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 12081004596) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353741) (lf 129752305074196) (lf 132506252353741) (lf 132506252353741)) (lf 17114734831)) (node (node (lf 10268893331) (lf 1409059) (lf 10268893331) (lf 10268893331)) (node (lf 11585104749883086422042) (lf 8265069192104676802624) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761883) (lf 828753594659766310) (lf 761883) (lf 761883)) (lf 1135041812513980596)) (node (node (lf 352291) (lf 7084360455804573614104) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 1062926485121818636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 129755526299716) (lf 1892515) (lf 1892515)) (lf 141304358904001))) (node (node (node (lf 1677795335) (lf 3350935) (lf 1677795335) (lf 1677795335)) (node (lf 95119232770189) (lf 1135020364117164060) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 936825693676109836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023324234301610)) (node (node (lf 3288440841) (lf 3244399) (lf 3288440841) (lf 3288440841)) (node (lf 134702591025301) (lf 1144037462198173792) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 114359947362352) (lf 1744981) (lf 1744981)) (lf 62129722695729)) (node (node (lf 101715631349911) (lf 13087801408) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117051) (lf 112163608428616) (lf 140200686117051) (lf 140200686117051)) (node (lf 1126020867216195738) (lf 127554758180906) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 8523833459)) (node (node (lf 99517413499013) (lf 8855355973274968883224) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 5239505895649074839560) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1153035866567475262) (lf 7852564549) (lf 7852564549)) (lf 3293443)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 1008898681950502940) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 140748226887688) (lf 128107668971721) (lf 128107668971721)) (lf 16577798375)) (node (node (lf 900812294652502148) (lf 3391821) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465014505614) (lf 9297996775047603634216) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535523156041) (lf 114358739402766) (lf 44535523156041) (lf 44535523156041)) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512781245633052694) (lf 123157382692916) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 581655) (lf 1071971071261786192) (lf 581655) (lf 581655)) (lf 1153054011731804368)) (node (node (lf 1269907) (lf 16912769148) (lf 1269907) (lf 1269907)) (node (lf 106115624272032) (lf 116562057658446) (lf 106115624272032) (lf 106115624272032)) (node (lf 778319) (lf 140753863868464) (lf 778319) (lf 778319)) (lf 139104664527069))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 12080021532) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893214411) (lf 140746615554056) (lf 13893214411) (lf 13893214411)) (lf 13282160193960214593576)) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 113260972589096) (lf 133603213615283) (lf 133603213615283)) (node (lf 62128917192777) (lf 9932505108) (lf 62128917192777) (lf 62128917192777)) (lf 69826572574799)) (node (node (lf 117110136316053) (lf 116561319460892) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288604825) (lf 123157785346106) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 8560118002699601379364) (lf 6510288969) (lf 6510288969)) (lf 68727329169461)) (node (node (lf 87971266216078) (lf 10200776728) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926681115941660810297348) (lf 9372081013107238862932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214162190496) (lf 127555697705016) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 141304358953199))) (node (node (node (lf 4765048839) (lf 3506485) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1135012667535654940) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 78074720927756) (lf 130305886871749) (lf 130305886871749)) (lf 7315742763)) (node (node (lf 5301723143) (lf 3342691) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 12886310976) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080978823360118984) (lf 1153029266679037972) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 140203773452495)) (node (node (lf 1237127) (lf 12080930868) (lf 1237127) (lf 1237127)) (node (lf 1126004372998078634) (lf 116561118134336) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 101166210285606) (lf 614427) (lf 614427)) (lf 1135041811574325428)) (node (node (lf 1400995) (lf 7084387477402337886232) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 14161330214) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 129756331606096) (lf 1990851) (lf 1990851)) (lf 141304224555201))) (node (node (node (lf 2751668233) (lf 3473729) (lf 2751668233) (lf 2751668233)) (node (lf 95119165653132) (lf 1135023662652096540) (lf 95119165653132) (lf 95119165653132)) (node (lf 61028197556295) (lf 114358605185036) (lf 61028197556295) (lf 61028197556295)) (lf 68727060930661)) (node (node (lf 1225023080049508360) (lf 3482023) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1098979476296319124) (lf 17047060606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762089264516544363790356) (lf 936846589766008882) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13577312605488510795824)) (node (node (lf 101715094446217) (lf 13691543628) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564859) (lf 123158724870216) (lf 1564859) (lf 1564859)) (node (lf 8389402717) (lf 11945787440) (lf 8389402717) (lf 8389402717)) (lf 16980599027)) (node (node (lf 6641602578041397330052) (lf 8265096191712208519192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 6789032397843495747592) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1153052362060709992) (lf 15638241477) (lf 15638241477)) (lf 3457287))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 90119) (lf 90119)) (node (lf 2751782919) (lf 123155503644696) (lf 2751782919) (lf 2751782919)) (node (lf 99135754527527676485877768) (lf 639585917098639368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547845)) (node (node (lf 92919001325703) (lf 3195205) (lf 92919001325703) (lf 92919001325703)) (node (lf 129753983254668) (lf 16107044892) (lf 129753983254668) (lf 129753983254668)) (node (lf 131405666967751) (lf 1153051256375050252) (lf 131405666967751) (lf 131405666967751)) (lf 13429734148749317144652)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 3825623079) (lf 8265006135112823734324) (lf 3825623079) (lf 3825623079)) (node (lf 8117540287063797563540) (lf 15570567272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192107217)) (node (node (lf 119309428007049) (lf 14228414548) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356228145) (lf 8265069198701746569292) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 140749836845104) (lf 8389369933) (lf 8389369933)) (lf 17114816699))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 102266124582940) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 8560027915313891016712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040911015)) (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 4362477609) (lf 8855301938875533361192) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 87970862727188) (lf 62127843434569) (lf 62127843434569)) (lf 130307497500845)) (node (node (lf 46731190509573) (lf 1597475) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639449) (lf 8855301948771138011194) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 8560036937906308562980) (lf 1777815) (lf 1777815)) (lf 16443662515)) (node (node (lf 1279038238836817932) (lf 17047249022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 138552290541646) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 127555295051826) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703836))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 1080966172666970140) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 114358336749576) (lf 1679437) (lf 1679437)) (lf 132506789388457)) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 9371954888128416448552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 9002812830075578630164) (lf 123709085573325) (lf 123709085573325)) (lf 13503584177088541573198)) (node (node (lf 954862087250813060) (lf 954870334661230632) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845361676440) (lf 7600959383852160712768) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368537) (lf 127554355527716) (lf 14564368537) (lf 14564368537)) (lf 139104664576181)) (node (node (lf 12953329817) (lf 8264898033328603856920) (lf 12953329817) (lf 12953329817)) (node (lf 125908377215173) (lf 139654083887216) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 114361960628286) (lf 1925349) (lf 1925349)) (lf 1153061709118554302))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 1008918473160097820) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 10738565132) (lf 121510062301325) (lf 121510062301325)) (lf 16846266603)) (node (node (lf 1695887) (lf 3178861) (lf 1695887) (lf 1695887)) (node (lf 101716973740181) (lf 13825835086) (lf 101716973740181) (lf 101716973740181)) (node (lf 680003) (lf 91270202916902) (lf 680003) (lf 680003)) (lf 62129856946281)) (node (node (lf 10330573028832560988180) (lf 12482797626) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592315) (lf 9371954901322555981888) (lf 4362592315) (lf 4362592315)) (node (lf 1810587) (lf 127554489745446) (lf 1810587) (lf 1810587)) (lf 17114783975)) (node (node (lf 88255274414891845003001860) (lf 7379562404179991855128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181895) (lf 14161576004) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 130857453863016) (lf 7315726437) (lf 7315726437)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 139648178307096) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 1153002877594271752) (lf 114912455614601) (lf 114912455614601)) (lf 7449944167)) (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819193999) (lf 1144052852273938460) (lf 12819193999) (lf 12819193999)) (node (lf 131405532684431) (lf 140748226936846) (lf 131405532684431) (lf 131405532684431)) (lf 132507057873069)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 3825524759) (lf 9298077846437966217268) (lf 3825524759) (lf 3825524759)) (node (lf 729171) (lf 2097312) (lf 729171) (lf 729171)) (lf 141303419347177)) (node (node (lf 7969822186296669536392) (lf 15033172003) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 116561923440716) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 15838576688) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347548))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 116559775957020) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 7010510420318724866056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129454243913)) (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154984) (lf 109962437656616) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 7583965263) (lf 1098966279941685268) (lf 7583965263) (lf 7583965263)) (lf 8855504637150434525356)) (node (node (lf 83418980840614172431630340) (lf 10200834072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 9298059835337991585850) (lf 35737953542185) (lf 35737953542185)) (node (lf 1630359) (lf 1044925280483147812) (lf 1630359) (lf 1630359)) (lf 9224480056519836713138)) (node (node (lf 10478164980977407000588) (lf 837753097467166744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 17181327410) (lf 123709622460577) (lf 123709622460577)) (lf 14093884496544902398014))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 900825483422728220) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 17180983304) (lf 59928551661581) (lf 59928551661581)) (lf 1080992019110461608)) (node (node (lf 112159649513604) (lf 3490145) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638579221) (lf 9372080988917983051816) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353743) (lf 104463537258516) (lf 132506252353743) (lf 132506252353743)) (lf 140203907735783)) (node (node (lf 204823) (lf 1134999476013858856) (lf 204823) (lf 204823)) (node (lf 11585104751532957909034) (lf 7600977398250670227520) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778333) (lf 17181212708) (lf 778333) (lf 778333)) (lf 139104664330421)) (node (node (lf 123158188531864) (lf 1080958478770372632) (lf 123158188531864) (lf 123158188531864)) (node (lf 125907840311429) (lf 87970326142988) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 134153170223166) (lf 1925351) (lf 1925351)) (lf 141304359002337))) (node (node (node (lf 13356032135) (lf 3506491) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 1008919572671741980) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 747674507178983436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943819)) (node (node (lf 3288457225) (lf 3342701) (lf 3288457225) (lf 3288457225)) (node (lf 134702322573461) (lf 14228488276) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 101165807632432) (lf 1728707) (lf 1728707)) (lf 62129856913457)) (node (node (lf 88520954929301) (lf 12885426211) (lf 88520954929301) (lf 88520954929301)) (node (lf 1432213955031851066) (lf 139650862661696) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 2056395) (lf 17181229094) (lf 2056395) (lf 2056395)) (lf 8389615731)) (node (node (lf 125905692598437) (lf 7822320290746845429784) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 2097235) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 17181802604) (lf 7852630117) (lf 7852630117)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 900812289282998300) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 936836692550746120) (lf 128107668906181) (lf 128107668906181)) (lf 7986798631)) (node (node (lf 900803497552822404) (lf 3293515) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040583335) (lf 8264979106917989695528) (lf 16040583335) (lf 16040583335)) (node (lf 1071971074416623758) (lf 936826793187737614) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139104396091621)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228177943) (lf 116560312827956) (lf 4228177943) (lf 4228177943)) (node (lf 729111) (lf 936856485370658884) (lf 729111) (lf 729111)) (lf 1153054011731837160)) (node (node (lf 1946378259) (lf 16107462768) (lf 1946378259) (lf 1946378259)) (node (lf 141300197744825) (lf 139651667968076) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980353229) (lf 936853181466918960) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675347548))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 864790088797028380) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181295691) (lf 9127198728) (lf 7181295691) (lf 7181295691)) (lf 13282160193960349040680)) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 7718002739) (lf 8855355982071061905448) (lf 7718002739) (lf 7718002739)) (node (lf 62128917192781) (lf 90169885884436) (lf 62128917192781) (lf 62128917192781)) (lf 1957999)) (node (node (lf 117110136283283) (lf 102265520603164) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703145) (lf 9298086856935755857978) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288981) (lf 7674647265562168016932) (lf 6510288981) (lf 6510288981)) (lf 64329148440629)) (node (node (lf 10805764239) (lf 954846689523630104) (lf 10805764239) (lf 10805764239)) (node (lf 46734143692805) (lf 9372026969911710318676) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013430876934635680) (lf 104465953177656) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 141304358985975))) (node (node (node (lf 4764803079) (lf 3195187) (lf 4764803079) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 1008911876090232860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947084) (lf 1153051256106614792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080992018976014504)) (node (node (lf 112161729912964) (lf 3195235) (lf 112161729912964) (lf 112161729912964)) (node (lf 64324987412501) (lf 918836590108311610) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353737) (lf 130851816718356) (lf 132506252353737) (lf 132506252353737)) (lf 16175194319)) (node (node (lf 1253527) (lf 1409187) (lf 1253527) (lf 1253527)) (node (lf 94905178124557991190806554) (lf 113262583201856) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680011) (lf 11140464678) (lf 680011) (lf 680011)) (lf 1135041812513849524)) (node (node (lf 417827) (lf 7822230218754297856024) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 950360685974847502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 130855037943876) (lf 1990891) (lf 1990891)) (lf 141304358772929))) (node (node (node (lf 2751537159) (lf 3375425) (lf 2751537159) (lf 2751537159)) (node (lf 130303739125925) (lf 1008922871206674460) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 1044912086343614476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941613)) (node (node (lf 5435924489) (lf 3285391) (lf 5435924489) (lf 5435924489)) (node (lf 134702322458773) (lf 16107536496) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 127554087092272) (lf 64327403610133) (lf 64327403610133)) (lf 62129722499121)) (node (node (lf 101715094462601) (lf 954873085252239432) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 8855365006862502707272) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 129753781469226) (lf 1810525) (lf 1810525)) (lf 8523833451)) (node (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 720652915320127496) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 1153035866970128452) (lf 6778560549) (lf 6778560549)) (lf 3326211)))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 1335435) (lf 1335435)) (node (lf 31339370061863) (lf 1080956277062172700) (lf 31339370061863) (lf 31339370061863)) (node (lf 119311039013001) (lf 6125057697579801018376) (lf 119311039013001) (lf 119311039013001)) (lf 15638257863)) (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 130854635782310) (lf 7379562412976084877352) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412365) (lf 129751902421006) (lf 53331750412365) (lf 53331750412365)) (lf 139104396091565)) (node (node (lf 15944596496389) (lf 3441023) (lf 15944596496389) (lf 15944596496389)) (node (lf 11437512784544570589206) (lf 131953475846196) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 974871) (lf 1071984265401319528) (lf 974871) (lf 974871)) (lf 1153054011597586640)) (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 140750441922744) (lf 9298113889528636407886) (lf 140750441922744) (lf 140750441922744)) (node (lf 1040479) (lf 101167015591986) (lf 1040479) (lf 1040479)) (lf 9445872513900345131228))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 1144013269854748700) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 101164197019656) (lf 15772262603) (lf 15772262603)) (lf 132506789404873)) (node (node (lf 1946263563) (lf 3440987) (lf 1946263563) (lf 1946263563)) (node (lf 133603213598867) (lf 116559507521576) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223433) (lf 1098959680723877908) (lf 6510223433) (lf 6510223433)) (lf 69826438324303)) (node (node (lf 117110136283269) (lf 123156241842204) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532881064) (lf 131953878499386) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510288921) (lf 9002839860469435924516) (lf 6510288921) (lf 6510288921)) (lf 64328208916533)) (node (node (lf 104464343318678) (lf 1134990677302804504) (lf 104464343318678) (lf 104464343318678)) (node (lf 97926681115943859833552900) (lf 131956428636256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 129754720993336) (lf 843877) (lf 843877)) (lf 141304358953151))) (node (node (node (lf 79187223900077411688054791) (lf 3359031) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1342104577679573002) (lf 1144019866924613660) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 112713566560397) (lf 7674485122781442850828) (lf 112713566560397) (lf 112713566560397)) (lf 7449960523)) (node (node (lf 1171595) (lf 3178857) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 1008916279237279816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898670284) (lf 1153035863748902932) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114718439)) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 9298113881832055013440) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007643) (lf 8560118003799113007142) (lf 1007643) (lf 1007643)) (lf 2023543)) (node (node (lf 1466531) (lf 7822257240352062128152) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 116010825220144) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 130855843250256) (lf 1990819) (lf 1990819)) (lf 141303419248833))) (node (node (node (lf 4899151881) (lf 3506497) (lf 4899151881) (lf 4899151881)) (node (lf 129753983303844) (lf 1144030862041055260) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929465414) (lf 127552744914956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727060930637)) (node (node (lf 1225023082331226124) (lf 3506545) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9002839869819446395028) (lf 7379535397975390371892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 12349341752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13577312605488242360368)) (node (node (lf 119309428007061) (lf 13691805772) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114325179) (lf 131954818023496) (lf 17114325179) (lf 17114325179)) (node (lf 6510321693) (lf 12348489776) (lf 6510321693) (lf 6510321693)) (lf 16980599019)) (node (node (lf 8412490009117514285188) (lf 8855392002071987912728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 76974940848136) (lf 57729259970569) (lf 57729259970569)) (lf 15638241445) (lf 3293449))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912532487) (lf 9371954879332323426328) (lf 6912532487) (lf 6912532487)) (node (lf 128106595147973) (lf 78074452492296) (lf 128106595147973) (lf 128106595147973)) (lf 16443547813)) (node (node (lf 110511187370119) (lf 3227973) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819194023) (lf 1144046255204073500) (lf 12819194023) (lf 12819194023)) (node (lf 114912858267791) (lf 1153055654421626892) (lf 114912858267791) (lf 114912858267791)) (lf 13429788191944845590604)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 4228325415) (lf 105565196386356) (lf 4228325415) (lf 4228325415)) (node (lf 9003002018649834406036) (lf 15839002732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303419363561)) (node (node (lf 6789122479188201341064) (lf 14228676692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047669808) (lf 8855365009061525962828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 12751192112) (lf 6241755165) (lf 6241755165)) (lf 16846315707))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 109962706092060) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 1153011673687425032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577781927)) (node (node (lf 2885902347) (lf 3375445) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446953) (lf 105564391079976) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465225) (lf 828750302298963988) (lf 5436465225) (lf 5436465225)) (lf 139104127393965)) (node (node (lf 46732801187861) (lf 837759151089598488) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 105565599039546) (lf 4362543145) (lf 4362543145)) (node (lf 2023635) (lf 1153012775078117412) (lf 2023635) (lf 2023635)) (lf 16846348531)) (node (node (lf 10478164980977407000588) (lf 1144052856904466556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 139651802185806) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 129754318340146) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1153060609204256988))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 12482723868) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 127552476479496) (lf 59928820162635) (lf 59928820162635)) (lf 128108474212521)) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089973376418857106) (lf 131952670539816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595533) (lf 101165002326036) (lf 132505178595533) (lf 132505178595533)) (lf 13503584177088541540430)) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7822320312737077985344) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 129753378816036) (lf 15101272265) (lf 15101272265)) (lf 134706483601589)) (node (node (lf 15100813465) (lf 92369177608216) (lf 15100813465) (lf 15100813465)) (node (lf 117111478853765) (lf 139654889193596) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 127556100358206) (lf 1990885) (lf 1990885)) (lf 1153061708850118846))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 1080976068271767580) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 936836692819181580) (lf 130306155323533) (lf 130306155323533)) (lf 15906726091)) (node (node (lf 1006739465) (lf 3195245) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025331) (lf 1144027566593523790) (lf 134702591025331) (lf 134702591025331)) (node (lf 942163) (lf 11141382182) (lf 942163) (lf 942163)) (lf 62129856946257)) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956091) (lf 131954281152576) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 129753513033766) (lf 1728715) (lf 1728715)) (lf 139654554599654)) (node (node (lf 10773348927598900822020) (lf 7822284261949826400280) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912794631) (lf 13959323728) (lf 6912794631) (lf 6912794631)) (node (lf 7852597349) (lf 17181769832) (lf 7852597349) (lf 7852597349)) (lf 1157564758318907584)))) (node (node (node (node (lf 1335429) (lf 3358995) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 810740295393411100) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 87970057420808) (lf 128106595147913) (lf 128106595147913)) (lf 7047274535)) (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040583339) (lf 11544100904) (lf 16040583339) (lf 16040583339)) (node (lf 1071971074416656582) (lf 90169483231246) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104127639757)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 7986421799) (lf 7822347327737772490804) (lf 7986421799) (lf 7986421799)) (node (lf 778329) (lf 936853186835775550) (lf 778329) (lf 778329)) (lf 132507057856721)) (node (node (lf 7969822190145161576584) (lf 15033720928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047669808) (lf 123158993305676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 15972810800) (lf 16980386013) (lf 16980386013)) (lf 1711436586065756268))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 123156845821980) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (lf 62129454227529)) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9298059825442386935848) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 140748226986004) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368015970476)) (node (node (lf 83418980840616371656237060) (lf 10939990040) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 112162668904506) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023575) (lf 140748494602276) (lf 2023575) (lf 2023575)) (lf 2007157)) (node (node (lf 1279072873654419468) (lf 864774695634042904) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 7674701316454277955634) (lf 141302345441441) (lf 141302345441441)) (lf 14093884496544365527102))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 918839882200645660) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947140) (lf 8707718961494147710984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8855486620552901755048)) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864371) (lf 954862088592457780) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556937) (lf 107762072190996) (lf 123709085556937) (lf 123709085556937)) (lf 16175194343)) (node (node (lf 188435) (lf 98967590559796) (lf 188435) (lf 188435)) (node (lf 11585104751532957909018) (lf 112163071557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761931) (lf 1153025969217847332) (lf 761931) (lf 761931)) (lf 134705544077493)) (node (node (lf 303139) (lf 11543969816) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 882782498349154316) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 17181425726) (lf 1990887) (lf 1990887)) (lf 141304359002305))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 1080977167783411740) (lf 15772115115) (lf 15772115115)) (node (lf 8707800064226900869260) (lf 8560036924712169029644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846250155)) (node (node (lf 5435940873) (lf 3162479) (lf 5435940873) (lf 5435940873)) (node (lf 101716973625493) (lf 1144030865128407124) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990867) (lf 1310768) (lf 1990867) (lf 1990867)) (lf 62129856716849)) (node (node (lf 101715094462613) (lf 12886237248) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575611) (lf 7600977402648716738632) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 101166478721066) (lf 1663131) (lf 1663131)) (lf 8389615723)) (node (node (lf 99517145063557) (lf 8855337958876459368472) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 2097363) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 17181818990) (lf 7315693637) (lf 7315693637)) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 918826688060915740) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 1044923083607834632) (lf 119310502109321) (lf 119310502109321)) (lf 6912794663)) (node (node (lf 900812293645844612) (lf 3342667) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040386703) (lf 8855274917277769089064) (lf 16040386703) (lf 16040386703)) (node (lf 1071970524325265550) (lf 97866064740366) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507057823949)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 11437512784544570687526) (lf 9298113875234985246772) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 680007) (lf 1071964474192019524) (lf 680007) (lf 680007)) (lf 1085498367919587536)) (node (node (lf 1946378251) (lf 16107724912) (lf 1946378251) (lf 1946378251)) (node (lf 141300197744801) (lf 8265096221399022469198) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135030266232471756) (lf 140750642249776) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1711436585663037532))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 954862082686615580) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 855758700152225800) (lf 5302214667) (lf 5302214667)) (lf 108807456308923179341512744)) (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 112161460944936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223437) (lf 9002749779680795328532) (lf 6510223437) (lf 6510223437)) (lf 69826572574827)) (node (node (lf 99516071190661) (lf 109964249595932) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 8855392020763685584954) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385289) (lf 9002812838871671652388) (lf 5973385289) (lf 5973385289)) (lf 68727329300565)) (node (node (lf 12819112087) (lf 1008889885857382424) (lf 12819112087) (lf 12819112087)) (node (lf 97926090784102505085681668) (lf 138552693194836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430691488) (lf 107764488110136) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 141304358985967))) (node (node (node (lf 2617368583) (lf 3375413) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 1080969471201902620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114897932) (lf 1153052355618258952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449976939)) (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1008908582655885370) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906966728) (lf 134150351650836) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 140203773485263)) (node (node (lf 10268893319) (lf 1409091) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 8265096213702441074752) (lf 138001260109995) (lf 138001260109995)) (node (lf 679963) (lf 1044926379994775590) (lf 679963) (lf 679963)) (lf 1103514964915290292)) (node (node (lf 1351843) (lf 8264952076524132401176) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 104464342736958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 17181474884) (lf 1925315) (lf 1925315)) (lf 141304224686305))) (node (node (node (lf 4899020807) (lf 3408193) (lf 4899020807) (lf 4899020807)) (node (lf 130303739125901) (lf 1080980466318344220) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 101164465455116) (lf 1695823) (lf 1695823)) (lf 68727060930667)) (node (node (lf 5436219405) (lf 3342703) (lf 5436219405) (lf 5436219405)) (node (lf 828761849185206420) (lf 1144046258291196016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327135043605) (lf 17181179952) (lf 64327135043605) (lf 64327135043605)) (lf 62129454063665)) (node (node (lf 88520954912905) (lf 13423108168) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 113263120072776) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 134151828045866) (lf 6510321749) (lf 6510321749)) (lf 8523833403)) (node (node (lf 125905692565637) (lf 8855364980474223640600) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 6124949611188743929864) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1153049061109858372) (lf 15906709733) (lf 15906709733)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 11274616860) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 738665108900970504) (lf 128107132035209) (lf 128107132035209)) (lf 15638257831)) (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 130853293572238) (lf 7527136365566029725736) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843434573) (lf 134149948997646) (lf 62127843434573) (lf 62127843434573)) (lf 132507057627309)) (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 747687701318516772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 7852679219)) (node (node (lf 1532059) (lf 17046683683) (lf 1532059) (lf 1532059)) (node (lf 140750441922720) (lf 9371900865823608832078) (lf 140750441922720) (lf 140750441922720)) (node (lf 1843297) (lf 9002839868166017318962) (lf 1843297) (lf 1843297)) (lf 1153060609606975724))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 864793387331960860) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 9002839845076273135624) (lf 13758980235) (lf 13758980235)) (lf 132506789404841)) (node (node (lf 5167489035) (lf 3490139) (lf 5167489035) (lf 5167489035)) (node (lf 837768498751226002) (lf 8855446054063609479208) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7583965257) (lf 140747420860436) (lf 7583965257) (lf 7583965257)) (lf 69826438291535)) (node (node (lf 810731505810817156) (lf 123158389325852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881048) (lf 138550948364346) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973286937) (lf 104464611000356) (lf 5973286937) (lf 5973286937)) (lf 13724936101522781798452)) (node (node (lf 104464343318670) (lf 1143997876691763224) (lf 104464343318670) (lf 104464343318670)) (node (lf 117111747322053) (lf 138553498501216) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 134152767569976) (lf 876647) (lf 876647)) (lf 140204310388927))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966965346338) (lf 1008916274136809500) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130306155323589) (lf 720657313635139596) (lf 130306155323589) (lf 130306155323589)) (lf 7449960491)) (node (node (lf 13892706443) (lf 3211625) (lf 13892706443) (lf 13892706443)) (node (lf 11363446580124630417428) (lf 13423181896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1080987069898670280) (lf 1153055654958497812) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114718415)) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 9371900858127027437632) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 104464745218086) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040503)) (node (node (lf 10773132748219717271556) (lf 8264979098121896673304) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6912811079) (lf 950373882933149752) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 134154378182736) (lf 1597603) (lf 1597603)) (lf 1157564759124345056))) (node (node (node (lf 4899282953) (lf 3522881) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 1080987063388209180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100948774286038799349235726) (lf 129751768203276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68726792429645)) (node (node (lf 1225023082331226120) (lf 3178869) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1098977826827436180) (lf 7527109350565335220276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134705007206597) (lf 12751994942) (lf 134705007206597) (lf 134705007206597)) (lf 13577312604388730732592)) (node (node (lf 101715631349897) (lf 13826023502) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325179) (lf 138551887888456) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 855785088431358000) (lf 6241820749) (lf 6241820749)) (lf 16980598971)) (node (node (lf 8412526037914533249156) (lf 116558433779736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877828) (lf 7674476113383164837896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443613413) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p32432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3de63d087a30cc617fc3564f7789aa151c2d94f75910221fa7b9c91f114b23ec4524f718cfa030c22a4f6f9c16156c0d54f6d8ef21f0a7b5c07d02d13da63a685930f41310603e8c409ecf14ac2144f6585560e427b1c12102c931a60618c689e871d347a14f61866e0e8a7afc7ad1dc616927aec365070233fa7adc36507153d663ed8f529eaf0dfc70e4f558f9a3d4e2c785b69ea304ec28345a18a7612ec2d04f4f89de15ca7a6c58d09a616ca7a5c11f03513d2603e81629e8f14ec25e85a29e8b0dc470e4f438b26141a7a0c919122e3b6a76bc57d1dad3a7e2758e9e9e7f33f468582d919c13cf618c88619206218279dc57d0a7a3b5c79cc1651e6f232479ac90310393cce3b58ed29e631ddc7694f2f8b1e3cb63bf87a09da70da47698eda9d6b3ad448b4f2b90ea0e22787c3670b3a15f47874f2986f63ac2793c6d1091d3c961bc81bd0ae21f0a791c7830f021782790c4ef0f021cb278fc78506fe1f2278ec4eb0b22141a78dc4eb0a0d3c661df85029e2f15ec2cc8875118a24241c685a70dea1e4a78ac4eb0a053c4e46788cc9e23044415f4f0f8a7a3b942d24f0d829a0592785c19903513c260d48f079d6e206a782c36307193c0e1c08f018da61f1a04dc15b07da14c204cc0990012026a77fc3810f853bf648c887507193a3630c85f71d193bee44088d09df305e46e04ef7856236b277ac6d90dba1782779c6d30f813af62718ebc9de31dc43c84da185623682777c2b119f11b3636486cd0bc13bb619283189dd716247624ee985620642760c53909c63b02432c88110c93b9e7088ee587162334467887c9dc72314770c919122d3b7e2ca869b0f453b763b58edb8b3a1d7c1b487ac9db309bc2f04ecd9d9a20aa76bc53d0b493b563d68ed3922e246443a838a9d8b1d7c1b48ec4921724344854ed1921e22ac27e4ecf918e3842456c8ad1d9b233c48987909d97030c03e8bf4912324344484ec98f22390470848ab920622aa763c4e30a6a13f47258e109d8b16743b58eb30f5a3b0e485890d12353b0627e8165115322a4486881a9d7f0df43e14ebd89fa22ac481882703513aee3c885a51c8339044854eb98e5e1e4275bc90d10493ad648c88749d671dac3c84eb182aa3872757c19d0379078e01c81e29d5b16441df85048c5318a4313853080db0764314806c9d57099c2f0481f919e207a280c52d0849035630285010eb50346068800b01a93a4e0ee87291d260842754c61b0e521ef43b34ea383ba3a8a753c6050ea53a9632f8ea08cab148429186549d4704441768e709d4302941304e9f8b16141a74ece77105d3a6e0ee82e70e4a0b0a445c8c311153a6641d882e9d2f0fb40124e95874e13dc1dd4e93802a0b1a421c83110860ab2700c1dd1c013a462a185309d1f17dc3264e8d8e02193a036c06d0421238648088e08347068c0d080249d170dbc1ac4e89908a188c73347eb8fd6001a743c1a106b91aae30186aa9d0b1bb431a4e83920223a21ecc3ab08d20f62429c3a70be613dc1de4821920a214a3fcc1690f4f1fe4410479f8f3e158c3d34e8187560f62476c06d0a611a0e34182ad1086239a3f6c65b03a61fb2421c90710991fb6050844d0d0a23943f6884304c11fde3fb88ec9077241441d48db83ae013430481fe907f186432647f191ca1a12311c7f1107d12362e087f711b501a61d68069091a188c1f84e7f8cb6097a333c6a90ccb199433385729cfb0ab441d8905109539ee46e8634900339dc4004e798756013430483d49cef241442148558cd21ab223ac90710a911be23a856108dd201646188049ceb200c739c901110d39c639282c49cdf075c026860903f939b64748833920220ca735c5f1006a079a46bc7f111ae1702734c6850d67210c48288e48d5f162c2a085b48b8b1abc2e286b29ccf074c02b82089ccb18043ce4b8785ce0cfa5b7cb8716de2dc42508b7496df12e42568b6e970f12fc25984a7170d398e4ec807d16113986029860f0411397e547863115bd397612b824f0bfa192a72dc0b90ae5396639285f90ea119562d785ad0f8215b424746538caa170c3294e5789d615042984c25844208546124415898a10ec2484407882a101c2984e558cd61b82393c5310ae61c9c2f087830ecd394e3c487870bc1394671081c3085b06740124427885a1484213466d8f7a1f9a335c66d0cd615ca727c54b031939362a5818e9c97231c31dc90d115118e631d85bd0c7139262c184fb034e22ac723c903104d39162be81a70b46390e4128e41921a231a71fc43108a138f629887b50ae538ee19c813b031938e61f4843b0986124271bc263054138d63bf8e3384c60d7a718c3e9092938be1f484c9092138b63c287c49c57133c714c58d0b65389e3bf87a49c4b10ec235435b85220d7a0c8c199069d061e0c88525030d0d661ad857106b1388e306865f0d8538860ac819b0385387e15584b9018603f2348c6910d46178270ec19f0379386e190836505620c6270cc14d0246059a70bc2b105c138564ae895b0bc1384e37586e71bc51536271850f0a9a13f2708c5990a6a15dc2d24daf86ca0ac46d74e0f9c1e0ca41928b069c1f27a419089d89c1b16642cd8ba09c1715e425b84509c131664260853d0b51381e2bc8599096e381629e85a09c0702b405885729c0304441614dff839e078a6fec0430199) (ReplayFast.packedGroup 6 0xeac1eb472d89de1cb208ac4f1022907f60eb81fc83f7075c0fd421183b20842285c4eb0a15141627585048a1313ac2844443875e110a1e9c3ab07a50f561d583d487e30eb41f8427183b609c2162c1dd05890b1e0ee82c68587077416142bf83ba0afa160c1dd05813bf62a38efc9e431d8c7904e2b8a8e38aa7fbc14d1c0b14f42cc81691e6e38123fcc53d0ff238427f9c43b08e11fe63fc88d09fa300ec04947998f3211ba7dbc5cf0c993ebe27587491f5d3ece3a487430d991a263448f7a9ec70b6c16e8d389e1f01c41d884249d631cec7584efd8b1a133c2da4efb8b320cac7d94e838d0a221e74188869daf162478548fd8e7623f2768c913113f233c44f4eb189c61624758489187ba38fc20088911135193e2fe864e9d7f1dac2c487909d77166475d4eb18f22049c7684d818f0a3afa676c5991dad2fee3698f1e922f109c21285f90c3a193247ec5891b0923360aa8f568b4b16642d243879e120582199c1c703150a9e0e38eb082d705ac15383330f9a2bc2199ca8f15b60e1c1998cec90ff160c0908f0a854f0e1c5fd8adb151e2bd41998599054e0e444e7887f1df63b5a1c3c16b17f62b6c1c385230a6615242a58af10ef22a3c2cc857d15ea0a9c2d288cd119e21f447e838d06c61f2456f8e5f0d6a12ec37e438795b605ac1c38af1038e3d521c3ca8f064e15f42cc8fb682d72fec56d816b151e245c1c3481d822e05821c3c3871e1e2b64578854720050e1e8008ad915e20e1c57d4507822e3c6a1c3c58f06661ddc1b38af5139e0a9c1c38ed510f2147428989031fb220745698f6302ca2bb408b8506922f360448b854915e1245e56d8a8f064e245a75ac1170315245e56d8efd1b022fec5478eb515f616743bb836715e22bd42c782a7072221d448c89170f5e071c35d85b509922b9275acaf10ca6071c7e843899d6a0e2277ec16b15b136065fd8adb02d62a3c6c0854515b22bec2cc877706ce3fcc28985350f5a2bac48b82a71df91df63be877b0bc1360656d859f02d636045474ff58aca15c43d248939206224a5fdcadb02d62a3c5fd85231ffe14cc7fb85471fe9401e4688f0b105b22044164ff79fee3c3c56c8af12007150419989cf15be2bb40408583024205847838f0a9fef14cc2a48ff59fea2bc25fdcadb02d63fdc5fd8ff91f9a40045784fcd8b1e3f32800cad9139e2bec29e8ff297f73fe47fb8adb02d62a3c7879001151e05ac56d8ff71e1e0ccc578858f0b66134c04c80d115c2273c03d80c306862fea787c33315b2273c7878afa9fef05ac56d8ff71ff22a3c80187d71b01401636a8fdca00736042c78f769b032bc456c8afb0eee0d9c7f985130a6a3b54576832d1b022b4a7ffc7cb0ef23bca7fbc16b15b63fdc7ff90018fae2bc27ffcfdb15e13ff62c787d70b6d3fee48c859d122e1eb27fbcff71ff31de43e58fe38da63f8a7fbcadf0a763fd656c8afb1fe715f42cc87770b4a3d044624ff18b323fb476b4fef8d361e7a7f6c8c51232245c7f5c7770b3a0dac3af87ac9fd31ddc1b58ee89fcf1b542494fe58a8a36027f1c3810f893f862b2838103793f7e450888e9fbb039471844fb89c613ea7edc58f0a0715240e385b6878b140c78c83c50d593f6608f8fc507212b9e573881c86670ccc4e74fd78b063f560908ec09fa73adc43b4fd1951e2bd41538e5f19e93f3e3318f7a9f33160c7d34f5187ba10127a1c5871f313af609381a89b0b049c75e47f3800e230c3f94d818e9a3d426bfc4e3022e13f2412c8c7121a20940d541f987d23c9a0b5c16b03f12b9e4818f42901b220440648a1923222820b5cadb151e0c9c56d819f0efe3f2c1bd816b0b1e2a3c1a182a519da16c43e687d717ba35fc6c0857306d22bdc25684b915ce10ec5714ced86862a3c1528d8482d72a3c1a182a519d905860b5851502c13f363eb8f769f97071c7944fc98aba15440d44fc785aa06a27e2c1651f873cd443c4f1989d63c627e0c0c3094203f2756c4eb1d593efe3e58fbd8da61f1247cc8fb11f13eee06181ae9f73165434d879c9f67053479d41f99f6607e45784faf878a140a7a1c879072107e656d837f151e166419381f9139e05347d785250a523cec08b811f02422b4c7a18aec83f31dfc1bf8959033e0d740ee857d0b320d7c54781550386035c05a82a504de0384072829115ca3c7c71684ab1ef61f2c2d38fb915ea234415c8881004a20340fc813701fa03fc70f80bb00e22b841e6804e9f672bec7d98ada9f7315f45478ad3065a3ede152839110fa233c46685a71c223d1c24c84c1095612dc5768adf15ea2b945708593077e1a6c7124fb386f63eca7dac32707153ece1b48a8f1f630a946c34faf839a387242ec85d12323caa7d6c5391ec53d4627585931ea13eae46688cf10fa0e427d4c2a507213e9e09081a89f4b242c43b4fa38b12047c7a58fa19e0e0592723c5870186207472381a69dab167476a4f9f827a04d40124f9d83323d2a7cdc5930f493e6606181a69f2f1f641ce4f95887615ca7c9c6d30fd13d7e2cc857b0ed63d7a7c8c82b119e244a7c7c6531a093e362a2818a9f171f3c7b64f898ac615941ae450789d61d342834f879d6a0e327c2c0c303553e0e3b888ac90bf217c434c90d10d113e627183b309f13e0648c885c9eff1b647bd4f7d87ba22c648c88b10a3d3dee3b187650bc1)) (q (ReplayFast.packedGroup 6 0x39fc1ce501582424052886c855221717dc3cf48558efe067c1b88f2d06be1e7c2ca88549ee32ba45198f7115d9442621d910781ca125a246c48d00e6001a7b8caf115f2273c70888c91e6a231c31d88971d6e160c09084fd09f6254c4ab8737029a058c260807900fa01cc0d4855b032a065c003888d1ee20ee2882c76b1d611ade35b88b8a2070a2c3e446ab8cd21aaa880ced721ff390c67650fd864a3b0287dc5610b65435e86b839ca1f312dc72250f7864a059286bc31f066a435c0b450f5898e124a879c0631fa143c61d78572a1df181c3a850ed8fa60dcc875c6d31c5943a6468880d01fd439e1b7839ca1cb15dc2d14f798ef20e4c7bc87c4a1c71cec7784dd187663742870c52f0385437e038824ea1bb190432385e0a1b7082c12750d98bfe1d5a86bc07b151d43563c2835ca1a740ec0b4509980e2057c84c50d184de0d7a867c67d14514336157820306352ba686689c90a7a2ba2866c5390a6a272a3fcc14d00f61fe2722c07b1c89365e44688388db7365c27b8cbe8daf1b6c36b85e0a19718041ea43f187e214c2864c12719b1431e44f8920a18b1cec0938cd6a187173c3a94c858cfa3212860c34f10de245285fcf130b491c8e3918752a17b02ac06550bb8f0a1f2285cc3e9091d408675b890b204142de2ac8454a16b3c4c2d346898d2a1a22859c43110e542c6291852f03110f4e02383d2a15f1fac47250ad8ade11c2855c3dd1d8d40ae81584fca153070c853c0dd01c200927f3c4c708763f9a712c4c71c491fc62e087f0a14b196443950a3841601ba850c48301da1bf284fc5210a5a063284ec75f20491fd63fa8006921b1aec486509b8c123a0284cd09109f5425e45288caa12b05540c75093893a3b1a848c3b10851423e1f484dca11b3b84450876b0d761eac28c8482a117198c356508980c60942843c3b10e5e3c52842cf371d41420e46e88bb0d81420629584969c930efc724507f808e0f5283ec72b1c011fee2ce814d0ebe1fec49087aaa0f711f47b987aaa0f314bc0de4f4b9e9613f283bc893080141d62c081230e7613f2839c3b1022e1412838c51b02d141be0208094a0db02ec239506b81ae070a834c45520cf226c4144eff8ef23bfa832d03b1f59418e02f8094a0c3025482fc015027d41763c287c2a0b724740a6880e9aff1cbc6bf50598ed61eaa82bc0d701f54156020803b08dd414e2b6847108d6011c1eb50518b0e3adc44b81a7209f156c228504d8086032a825c8a902c1412621e85e0a08f15643d5504584da0d7a612c541184931e62508c78a087195c2f286370d0a227446f5031a06237d2820c19f038540fe01e8094a07b006c09f503b8f4e248a81cc03b08d940de2e787508a0f1cbc283448b8cd6122c2215035829a0c940b4503387ba11fa45bc635116e237a818c04107a540be14b87c8a05b10f42b947999e320efc3cc4ee39dc61692815c63b118e1692814c8c70b45409e0ac8024a04b1dac3d650238ade125a810cfc90f21407e0388162a03b1d34285501b8c0a0f5280cc43b091d1d6e35a80d707ba120a3aac75b0b8e1d5280bc43108fd40564648f351e19392e2d18e4b09f9404e0ac8114a023142c73c8300a01f19d43cf500d8fe622e2805c5fb07a93fde32484269fb316247784f4b9152058a408c7eb10213d1e7a381688403013430482009e8f3cd446485a89e771de43e04ec99f661f02763c43108f93a862be90089cff0c7c7864e6b889e15643c94e6180960f52724c3e9084539161958ff69c7700f402085049c3301942984d85822e1422612c58b0b65246633a8792921b1d7c3d543c589d60f12483c32f1fb124162c18d84920715ec76449018b323cea47dc4e31c9123de2cc8e4491eb15dc76348ef8b123d2a473c3211c2d238e29c8e1883f3132c0fc48d98b323d1a0f1c5f503c523560e88ea091a7087c61248cf844e3982461c1d31cfd23060e78e6a9103151471d45a98b3216a215bc1d5056d08260e8820884c3074c130425d83a6097212fc1d304bd0ee61d383b887770e9c1dd43b7874e0eda1dec3a7077907860e781e083cf073c0f3447f8b3611fa27ec4e309f9169e2cc85a68f5b16743d647af8b3a1eba3d5c59d0f551ece2ce87b28907166c241447d8b3611f2240c59b090107960e781e483bf073c0ef486f910221ba459c8cf11651fee46787fa9057233c41547ef92021fba409c901102522de48388b6910b241c4424831920e20c244ec90711cd017647d805c913723ec44e480b91f6202a407c903101d21664818858912b243444a4897921a226a439c919112d042e48c810a90cf246443347f590e61fd245fc87311ed22f643988e2911b21cc4464439918610e23fec8c30ff9205647a88148b8324142e047eb920a1faa45dc90511dd170646985c0917323642e048b791aa17022afc8c10abd22d645e855e916722fc2af48979172157a44ac8bb0abd147e45b851e901f22cc28f47fb916a147a21cc89508711fd644b84388217203c085405d8ff60172003c7f5000d1fbe3f780068b4316642d050098a7a168e2cc85a2a00b0b9c392811305853c662a185911e31400e0aa81bc8f6316743d84faf8b263eba800c4cb20093efe3bc8fbe9e2307747884e938c4e3a4a429c03710a53a960e98ea49ce30774738420183ae08020ffc1d703fd0f461d583d087af) (ReplayFast.packedGroup 6 0xa440e14165835a059453c41678ebe3d7a0b2d0d9035a0cec0b38164a27b066c0ac81bc82cb0cec4dd85770a6a0c7c0b2512d8e7623d2815c577205505960a68164a22b1d7c18c50d9835a053c54050279b2e0ee2809c19b20253fa61b881be9f7705647a24efb84c60a0242bce35139d06b60d6833b02ce053c18f814d1fd20e64480814d175a160c7d68efb10ae206c5df872f1d6e3e7459d8f2d0b2a3eec5c74fe9a27a0cec0b38ca89f43165435387a29e7b0dac50641ad866a0cec89e814f140a06b40b38cd890ab14d42c184b70186168c47b88c70ab6225c31d845510aa13f2003c0c1000d06b64ff85350b0606b43e78a0d0b4a23144338fe913c6067c3bf8f25a22e273a0d6c9ff02ce06b2760c8c719d932f60a690f6995f047c2be8fa11f3932b624484dc921f00ec06648e3893a10c424048b3851609f20a7c1c9029d22be34e87a2914f098c1ac486f8ada1f12435c6bb0f61215e2c18ec085c33e2c3bc87630f4243643d1416782ce29e409189ba82cf047c09389fe829f44f419d8335029e059c3ea87db0fba0b8439a8b15023e32a239ac1211951153639582c2862f056c81342e18eaa29e451d8a8b15122a1429c81230ebe1cec83a876b0b0232f445388ab1dc2243c3d586e90f19059e19a833b227a053c18f82e114f228ec0a681670e5e1cec544858f1e5a443c5238a63229e0ac4545875f06d60c64431881f00fa238a0b3c14d14f228ec091853909c61cd4531807d02ce206c3d3863b0a9a13f4896857514d216e42628a7107ba147c3af83168e6b29e451d812322990c5e7928a8a85c30cd419d913d029e0b846578b1485c30cd419d913d228e053e4ff89d91376053c17083170e5e1cec7978a0a862f0c5c1dacf590a4a3d1218bc9bb13b227fc0938cac85c327644ff81270fb606b63aa8a0b0e76335a0a7c9d9024e0c7c4f1814f0faa1f6c79e8a0d0e7644520a7c9e305620664093858309c624b4498831f05c21cbc39d87350e7a282c2c78f59221e14cc4f8914f141a16743af8fe90eee0dac437886b10da22cc49188af10c220ac3d984fb062e0c640d686130cba0ed40a7815101464032170c9e30562049c170885710ce3fa47928a0ca2b33fa4434915792363faa8aacfeb1405454e1b7839ea2a31f54792514f8ef21e828a6d10f0aea3b02792d14d0b6e148c2928f24a29b15942b1837920f20de43e14caf823e32ba8a5c375038132b63aa8cac9efb166c7be51498da61c52889c58d2225451e0908cae9fab160c0a68fd4a28719f48a151458186161c0d551438ee21e4a2ddc54709aa16ea8a0c0e5037d44fe1ed8f0ea23b048c88e513d86760cd40a1513b9166244a456c8ad09f944e613882910f061f227c1c5390b021cec7c19074a26f2dbc26f8db2a26b1a7414251338d3a09f2898c07d1c0944be2a885a4a25b15fc27e512b8836102c298461d8c3a186c298512993fe14f45d65127912e1152885c5f9221544960e981e29e7337c46d682d31a992ba63af8ae90b45381e79c8e0682cb0594891cf370b4944861ca8d0ca23f0ecc27d511d8b023bea88dc0a504b9446626685b8a22f0dbc719426b84d61782432c86512453cf658f8f3d1415445670b8feb1dc2215a889c4d30b71444640f8164a21f151c2db4f3d978e2cfc7f5836b029a0ac43af8f3d1239217e0a682b106d61d7c7f4885f063144360cc8589035543f626085a684ab09545764fa3864a3e8a87bc11f1201435e3e187c50ec61a2436690538e961e7a80ac7f70d091ace32d85ed0d0a1acc1304ffb833206aa7bcce7704c13d2e08f90f69e133f342c784d30d36414c76f425595b6072412a4e7f9e12058a12ac255139d2ba67fd88c488f720ac436425588f639fc5748a331e960952767ceb71d9d05162ca869b08d5050e0a2800d02853d2e5788adb202a0534090858321ae1cbc27e8f4b073a22bc31d8371105a231c56c8f790b45435e1ce879f06e21a6c56c8ae10332426625b80c311ed405618f814d201f0484480425584aa2bd276cc0e51c7111ee51982551db2273c23d8af49ef303d40cc81a688f72ba423d4f718fe620dc6ff4efb829a1cec87e4ed9939e39fc5748adb15e22bec1bc8af91c22232479a88c70c7641d4569814d21ad39fe12a8adb1cfe1f6457a4e7f95d228cc12a8adb139e39fc3d487df08f71674090858309c62bc457c895312ae38440a6875f0ed6231446388c91dc222c431d8f350f5613f427d81630c221cc439b83f700f201cc56f900115ca11ec35e8873117206540cb87f29cff2bd43e98afa8d1f1de41c98f791f161e843d1868f0bfe3dea12acadb0392095242ac72f201d095612a8aec8d6f1fcc35b4007818602f41dc888d000d190602280ca84ab3dc45748a33139e2b6c57881210b06138c3718e11118a231c464863b1e6a13f427d872f0762443c57d8e7f0c821e7c7708599029a3bec7f5875f02c622c45478ad900e201f41ed8371221a215456f84290c06149488882548c8340540908e7f221e2bec1cb8e1111923cd40908583118e18ec4628ee10b32138c0a68efb064a3fac3af8163116225644aa8a8f15a62b6403e83db0efe067c1ae835f15be0aec84c86410c8e3b6284cc0712132095c2929110a02b405470851118efe067c1af8289038539fe70888c91e6a39fa887ce110242232479a87cf06f2))) (q (q (ReplayFast.packedGroup 6 0x86c6144c1f9a62307a724d10b0d9a463a666c7650ec639243cf86630d223332724c60705e21d5a6e1c00d019936c63bc87cf0b263da47e74d778b2a1a843d14d739cbe2bd269ac3011167044416346d99f161f3c3bc913083f71f3c3bc87c50db23e2c3b287630f9e1de43e28f7b03f61a443cf8607116507ee3e787791f16148c732910b0d461d943b1852b0f8a0e7c1ce814f05160844004801500c61b4c36f868f0b1e16548b582c71a6a07ec17886030f3d34d61ce814f151e13742158b6f1a6a31141198db095ab12d40a69084929f002400a81408d471f3c3bc894f1ed21a8c56a4d518e023a3a56ac383073e0e7419b8254944b28940618ad4999b180c72481fc928b180c0fe46a39f161d8c3b287cf0ef21a8c3d1894f0f3625146b683111b9d25160ec821100321a423cdc33507391a8e4a782af1f161f3c3bc87c5234e1a8c0fa8f7f129e1a8c3e7879b05e20e723cdc94f0d4607a47c58765003208440fa85950b2607cc74082af1f121f3c3cf82750d3a3a3c1ce82ef12ce35cc3cd8945069235424a2cd5f1b0e33346e1822109ee25123cdcdcd069235da351c593129e0abc3e787790f8a3e2c8d486630f361a8c7248e63234946a64a78f8b0f9e1de43e2879f0e9646a436c8e48a35316548c8c27d23220a12725c5351c95469e2c981d703b6469c3cd827ca34f075c010800f234b0be417f83370281468e0a7839ca3430d246bc4d739b8e0d246b9519f901a23428cec1c50379253e4a785930f9e0e7c1ce814f038a0d028cdc0c30201253e7c585230f9e1de43e282e10f46198c4a781db1f9e0eac4a8c5051f161f3c1cf839d02f232324a7cf8b0f9e1de43e287a30cc60b844a78c8d038a0e7a4a7cf8b0f9e1de43e287a30cc6148c1708e651c9200740eb8951129e4666353919892a30abc1ac87cf0ef21e8c4a886a70f9e0b847c585230ef21f143d186631cca3924157835912a2075c00e9199819a09ea4a8c2b112a1465e26285b2a32b072c7ac5193824e21528c7d10b0c9935461888d50a2eb053c1a04fcf9f16148c3e787790f8a0b843d18e651f9d421e06f8340a053048458a4c8d8a461de42c98c8d1ccb164c3a48e651e2934de75b81a4991b34dc00f8c8c920b06644824f859d6e40a27b7c7cf0ef23ef2756c08b010a009269bc5930ef23dec3a48ead0f3934c61138d1e998b28ec1588a4699832c6c1588b3a995f053429e8cae991b148c7248e631ef600646464cb19982331469b82db1961331616c82d7198933066cf8cc105ba34c2756c52300963c543008e638042008c7bd4e49801e00447bd41af8b1615042db41a5834a154c0d7461b8c361d9a4f9c4b7098227ca646c13f004a0eac28240df86760cd406f89d89203164c34a87490f39037e06f8335147513fe2bc85a281c715e425a85a281bf421c8ba8ced11923cd4463890b112e15f427f853d029e0cec19a831f029a24040b4811712ba256c7248e630a863ab458580c31ede0ec41e38c8d1c7e0e54588913d085a038c06f80249edf1424282872f0ac615942c98b1f1fb22c041b88fbb1d360d72705c047190d32366358047019a33dc05580ed1919321e05580cc8e47231c44b8eb70afa3dba27fd08722ea053c275833b066a0c7c0a68f85147639240cf857d19da240470288c7022e398c44b85431d5a2c2c06184ff1e3614141d886051c1610bc2b9877f0e4513fe19a8a3b210e45d40a6831f1202045c0a7833b1c9215f47028e630a863ab458580c319da231c44b8eb700e23e141cc83930b263e248b5918f09fe142474d87251c421d4c32386070512094a27fc4ff078e321c8c8c0af0199463e061857d0e5e14241d88f6ea31b13648c5c71d09121c527c2c335160205348439175029e0cec19a831f147615f467689010332392446381171c0a3adc7c28e62a313012428551878092013428251858b96003c2ee813f0ea63c6a764c7a31d921e828c1c1d103aa0c6a893d127118d46062bd85a29c93126425b84c1097a12ac5858b1d16122c4432485431c913e162a18ead1f0a2c2a843c1c9066a421c51d517f8ab211f28bec1c10ade14b424b5087829e15042c585b70fba1f5435784991eb20cec19a831f13b22c7c5908b1d029a16243af876b210e14fc5848efd09922c2c58880c30cfa431a843c76b0b121abc8be8b0b0186421a8bec9d91dfa13147318b1102d21aec40c8ee10f55421e3b589d90a82162c35784990cfa431c58884c91cc605a440d88971216115c843878ca18f10c435d8455218e1eaa8bdc5410b1645b43928e0122dd45e62ff8752a2ef44f40cf917680973c540258f1aa2ef098c88b83590f0e0b0a8bac33516351a3e1cc8fbf1f161de434787630eca1a443d151739e0e3b5a8b8c2c10e561ca43e1516f8ea61814282516d9e363c54088804b809604fa8b5c5630aca0d7a8b4c26304f9459e36987c70f8a148c3b285630a0a3c6c3028f22a2cb030c25980faa2c7137c8af84dca2c31254249852d0ade070a8afc5431d59457602180470a093b263bc86891d9141f61af907d06b110b689e81c1037e056c216515b9ef61f1a842d0851f59453e791914d8f8644c67bf87c482cb12f4898414f82ca0cec19a814f13b144862b6846a829f053c0b2833522422c6a8a3c19f037d44860b28335029a2c5418f900f147543661c99120835b) (ReplayFast.packedGroup 6 0x492e08882c4a447170c3b3454f8a823a7c80d879688af075c0ed827a88a7114c2a78456a02307a413d45b78e9a40421b9c7d506e6488c2db500b83d20a12208c4112015492608882e50585491e30181fea48b19a435445cd8b9a1aa21f6c3ed011210a2921c05f012549062ff86010a1510ae1f6842aa47f127427f523d84c641f291dc44710e548e605780cea46f19d414052358c0e07fa919c72f055e0bea918c7790f4548be131829c816b02d4151522d8546094401f9062a113422412c522b9c823bc2718c7551991132e2658e30a4531b34780522783e60a12346c68d0bc142268448094a0af0a8c03890568d131a243d1522586ee0e72847c429211e109a911c52320b948860318096a43f181c3a94e5b8f0a396c1af521d8762142a808cf1b0a8640421e2c7a50a860f1290dce3b03113e967d2838ca43333fc2d88dc4a41b483467e50b7a16e1e4a90bd20f1a0d42de2a890b6a42b19f43c7521399de48466c985b11b11483e6f685b11bb548366dc85b11b813db63e68f6ca41718fc3228f22a41337246ba83491b4d481e1d684ed0a61481615c920382a60452900c20f042101be0ab806ea1470fb485151ff89ee37c28fec05f0076025a85dc37d1b023e4c85d51fb923621a41a7493b89c615fc44a4939927224ec01251f983d247de18082f70e4a0b1a8fac37b228d3d4e7a985231dfd38c636a8e30a3e71de43e1914d0a4639928f8c7630585472e2a384c90b69447e2bf911e8bb3174c0ec81db0bb21b8414e51438b0a450a89cc0b522713d2e0a68f4a9e131f5c78449038e76240a8cec3352395083e0ec820e9c9715dc7254e5f85b6397a085c4e9021510e61d48438a32f16348cb507582aa4672191c0af0645078e29c9074839f073c0f151e982aa47a23cbc5410f2d46562a49194a2a307248a84faf8a863eba7b4c77f1ed147be15d8f20a3db0abc1a9825b050145fe35d917f0f5d47ae3e9839ca3d307147a246cd8eca1d8c79186cd0f893a462758e908917128c1ee847c816f15cc05b848aa38b471418048fd91fa157475851e7833e1dfc2ca8572a3cb067c0dd51e39b8a0e146dc51e186ee07ea8efcdbd059e37aa8eec36f073522b639d88aca18f0cdc1cd449f893e431a8e7c5410b163c5265bc3ab0bb617242a285051e2a04ec3a94c2f996233241658cb6983b15c43d148d3983a473c4698d25045630ba8edc6490e2947663bf8572828b131c1d583af0289475e2bc849d0862449c55051d587560ebc2ca869b08e5374624d8dd0a3a70ebc1d68f26a3a31a743cf51cf983a30e469682191aad47362bb882515413e767508e431f39472e0f48258a39307a417c51c784c609f417583588f2f162c282434d84c607d413d434b869a15741a5478f8f1e15443cb51c585ee1c943a843d9808e18041ec51c38d9e1b2c2f051c1918e2a828dfc0710201233e0e888cea37b018c0494945808a25128ddc5fd237301140fe51b78cbe097a409c813108946d635a8716a36717f4125803f03f946a612291a88ffb1ff441b518f84ce0994107918f042146c63128210a35f107c04b420f8ba2083c01251ad8c3e08428d5c06300be0a7a3f6c5ef0fd946a630f91a780c608428d2c65b04c1468e32b8684a33300f404b51938dda0ab274cce9921092d1e29d8b46a31f00642f0518180a63e2a89bc0a504c144c632f8260a1cb1bb43068636a10b015c7c54fcf80ae08227c5c61304113e2634985e09eff015c3078208957312ac2608ab8954314d48724a9f95462a8424e8a9e9edf22f44204f598062077a74ece9d04c13a062a485b69cbf0b5c6a54e49805637fa6d9c5f11aee36c673686849aef00c46ff4d51882639e22dec5bd0b7e1a12666c0a104c1217e192885e991b0f74251847e990f1c941614ad58076321a4a8c4190bf601041eb410f8a76128c2d140b3821e02cc01247578a764602356c53b0b511a8e2be8ee50b491a3e02085fb08320f52191c273008a034a170c2e106460c944e342e193b20cac54941fb8f9e1de43e286d31f161d8c3e782e10f3e1a3c0fd85c90ef21e8c2c987570b2a163c1ce831f066e2542170c7cf05c2164c8d182e10b2a1a3c0fd85c90bae3dbc3568f8b0aca163c1d580230d461d943b187cf0ef21f146a886df1c6a0b1c60f913692a324cc4c3897d132e250c56a899285c31a3c0fd8f8b0756175c29187cf191a25441704c8d991a1f3c19b839c991b33343bc87cf0d1e07ec7c583ab0022008c00c86a30eca1d8c29585230f8a35dc16386d9191a0b847b7879b1aa2024c21484e10dbe2dbc6d94c8d8d1e07ec7c587790bae1f3c7b48c8c9aef1a3c0fd83af1f16149c3bc8d73833e15ca666c6a7199934c647c88ca999b1a3c4ac81fa8db307247ac468f92aa076c0eb800f003a466413e41fb9f161d943b187cf0ef21f141cf839d1b62053c72486d91aee1b4c36f868f0b1e30a40fd8c1f09ae2dbc6ec4c1f8a56148c60f4c298c0218143cf41fb8f9e0e741cf868f0b1e1de43e286df0da61b646bb8f8b0ec61d946d8814f1c9214ac29181fb183f137421141fb8f9e0e741cf868f0b1e1de436c8d771f161f146d8814f199a07ec60f834102fe30745498a1f156e2b048c98abc983f1f3c3bc86d90f8a1b4c1ce8f8b1b62053c3b287630e961e7c3488d72983b307c11682210472307260fcc1f0466)) (q (ReplayFast.packedGroup 6 0x4d7e4898f1315414b761f192dc92b705540e28379037a15c47de8b1d19de0aa4549895b12ba037c0e28155037a15c489e80b3214e3ef4291854b01161f2414b86dd1cb902ce0c7818b00be00f405952a983ae4aa40ff535d807e4d6e2fe81fea29705540e2914aa437151409c921aa6b31c941604f858b0a030c7c2910ca4a30bd492853578bd2233c1dc888510794d560bf8092a6a712ac9954bdd86fe067c3c28bdca6a302dc870534f8a2a146c202427180fe12cc62240b5816a09c21adc19f0f0a0d6c78f4fef8e9a3fba9a6c1cb04a919be3378270a69736ac6a582cb1b7d2dd62558b74a66f22847709336a597162475b890b1dae4b2c77853499046242476b8fd92597045c965516f8a8a16448b78f1ca68f1f540d7534585e248d269dc22d1aed34a66948d3b04423482659ccb305aa34f29a1c62907e14d063bc858f0f9a1e8299fc3831c1d4cf63af831c9023470c38a412b902204aa99dc579096e169a99cc59b0af242ca843d087067d4cde24184810a32411a994c7d326514cd60aa81c703814cce1fe83b8a6630da47c38edca65f0aac7d590fca1df43bc17d532d914a1444241532b8af6169a8bad175067d428e04490a29ea71f347a94fbd86ee3ef288fc537223d463e0ec918ea14312b48504fa3829a3e8a448c49b11212dd626084bd16e94ca61bb8fbd0da63c043c187190d2e3dea840d0810f8d4c9e21e8672a64b15ec9159298a64715ec97b53218e762ce298fc32107154a9695288d08d5b12f4356531d87d6108a98dc55711613c5e7708f16a6331dac98bc3211da54c5646285a6955701f45555313875e0eac2394c958ed61e4a62ecc5d01e63252988c69f1df513be27884ef05854ab6956873ea2ff1ec428c917ea61f15ec2bb8bb6a61701ec985530d898239127dec7d31f7942d685a8920a6170cac0b4530984c6404245cc7310e6e22e2302c60508d5393e19c8e4ea60f190c31e85e0a1e313b487853058d3e11c2877d0ef05ed4c0e26085a8a37f02ec8df5259a4b223125a2c4ab16894c06239846f0876137a759c57b1d654bfe34d84d108d54bf621d8492a5f71a9c3d252f98ee215ec94c92f79c821e4a444c81511114bd627884ef058d01be105806ea5e70a945474e4f8122393a978c07103194bbe3248422a1eb10ec87a43cb87961412976c0df23d53d1e25e807d1e8d4bae44288dea5d301fc20252e786fa45327a7c5e11ca63d3a5c5c4ab17153c9e21d84c71e4d07e621d81f8a0ef18f4213410f894641dc08752af86724aba14fc2030d6a0a7a972c61d0c9941160d190450049294635d8a50a5c71de43e58ede89fb048427e490181760692010c00f004204fa366c7790f96240436652e1901e232296fcf1b0a16150c73c46cd8d9a1f0a96ec3e520194b6e76a92d9a59e0e2a96bc5f103c14b5625d85a8a5a722fc420501b8a0a406c78d509387ba1ab446288a121254b4685f887c91e32274478520582624812027c54b0272013a967c8771d6e3f22698cd310df94b363a68e9e9edb3d542918f6ca5971cbc74f52c983e609ea963c21f23014b1619f8cfca5870e1467752c183ba076c1ac52bf8e9a3c627cdc74d1f3516de2c985b69f731f2c3bc8fb8a57b0f7424d8400a5770a8495cc06704214ade30085ff1e294ad60218140a2d307a48b44f919f221e4a959c72f0a1143fe87f910c915b16044564fd3871a3f4c0d552b183d2098c128870d04f948160d09204a55f022c09b8186a55b170447f4e2f8ac238ba955c2af069d4aa62e48024a54f1d3c1e4850aa54b3dd41c652a385560e32950c58d09a616d21e3d15d0199013e1e38e3b22ba461c02750b78caa1b4426685610ac6123c29587c0a15719f42c480c3097206ac414882d1136245485b5067893642aa228c43120ce11427d2c7711f4a1e4294fc4c50b694a762a485b4a30b00848c25077a0ee232294dc43d04de19ca94cc57b0b494a5e0e786c1252b22fc41c4485890a14c2753c5051d4e3c6a735c5851cd54a4e7c881aa99ef1b5438a4ce399ee306c1158ce2a1230f6c848529184c609fa947c58701860aac0d58fd307214a3629790baa517030c8349144a513098c8b5528588624a125efc33924992f76338857297ab2f7c5ee80f117a949f6139923887a318041e84e5b8e961d142f045b38a8e13242d943d59cf249f41ea46718f0a396c1af84438ce2110a943c4a11c7d4a16250847ea1d71f441be90ea9d3f150474f528383d20d0a940c1f504f93a5e1d68e96a4ff1f5c457527d8c0209f293dc54122ba153a88cc879071d300e40580fe97ff1f4478046558fa21b4426691190caa16ca5facbff180616c45fa52798fa23dda93bc6490e2d22b609188aca4eb17dc325493b886224ea7ffc1e9226911d641e8475056d1a263bc87cb0d123ffa939c74b0e8a3bd2938c7491e3544463bc87cb115d216e888885aa4df10c445088730a2e3b1a936c5cb0bba1d4a935c0452469430e2e190c2a4d334e46ce82d1198d43068608ef0a4cf17242ed8752a4cb18a410845cd8b861732931c5d10bb61d9c90352618b921744325525f8c3a192a92ec5cb0ba607640eb864b04a1270e03f89c2a4b7053c1d152599dc21ec284dc04d2135495e40788b4a4ab30a41e8525385de494602481fea49f107c329435583a607541aa524d83d20c0269acd3505f1) (ReplayFast.packedGroup 6 0x4f2619493c8a16f1f4485b4eed829a0ac4776506d8cea41b2a25d43b26755126190932e9c87030c99d8e430349511e09d8508a2ff3b8445086bb095a45faa22cadf14663bf40688ae10186319289dd13b2285510e1558f65071a0c7c1b192e4a8833e1c3d7543f86ce0e32825c32f20953d2629f8f48a68738ac56f48ed91da4d0aa1ec3291fa950ee72191448e4b107c27042ed8e4a0bb2a1cc07d1879386e7c08e1a995f0c946575061807a4182a1bca27076628a2736ce6d039d50d61949433829a50c643f8f071f594cce3b182c08d9300b499946738d9219caa17c14d22330ca46aed1191d2d354e6ae822d1aa550b61118c2aa857457c57054299d6e4512a13c3b31121412e091904aa84b14f4985c14d261541e61bc8fbd1e0615c483c54238a8a05548a5921b24c6429a1c9c39303f536861b28da0a8433cbc3978fd49d93164c3bc8ec8a83f3cdc786541d829e0e4c0d7441188c21042a0dc5730ef239520afc5fb20fd00a60af802901053dbe0c292649ccf183c31b8f6f1ccd506645d86c29d2b00dc74a488780c205d40494681910e1a02865c88d0ffe020a6fdc60f1bf5010602090caa82f02ec1425415871621e4a09cf351e19486690c8dcea82321e44498f35269e3a5aa07d0a71ca150369578024a1ef0cbc87b540b8a8e132487d90b8a8131ad43d851898bea0eec6cbcd97039d123603c848c9203045c480404d809a4622457c7d9115d501e0e681552081501603e84a701f5120e1ee84a7090543868708aa0a08f411c2455403824213ea92cd25919d93b46768879289fb160c27e5401823e0cbca0081a5104e3adc79a887702c203e41c8540181ee03d4840c3911f860582437c86f21014ffe3a1877f1c020d729fec0bd0fd6220c1de53fb807602549fcc01301994fde08b81a4a7eb160c09081a6a7e71f6c2dc53f1894e40ca9f7c58701864a1a9f6c19922894fae2c98572a7d3208c75b8ee1118e4f9e3d685130b494f9633a8c94a7c705541bd90409a2b0fcc1d984b318ce0f4c68a53e186ea4b929efc08b03194f7601f8186a33f467c2d352f1872203fc18f92f09e0b035c0748f0503853f860aa81c71fc14f6e27b8790a7b319d413e51199e6a44629cbc4611c154b960aa9396a4a317f497246078c0e4942999c5e926654f5e0cf878506fe0d7a9bfc6130cbe4dfa46ac83b1cee399c2df88d49bf708247b786349bf3315c6fd83fd1bf14f562fb86a8a7a716441df846aa7a30e0407287c90ada15c424b852d03854f3e19c8e4d812239329e6c27b15b54f2e12c825703de082c82253c99dca33b29e3c53d19da232479a8f4aa78b137478c84de815b02b40664e9d8cb635dc0508e9ca7872c04990d321167d4f060ee81db06c10ffe22786e507fd466603191988f1f1ba43c74e759cea03129dfcb6b16b61cec5834e1397862c7439d8bb2845f08bc7098dd90dca376a117cddd1bca1bc46f4419d833a06ea111c22f0446348a7b1cf63198d0b566df82d5198d414e82982cf05b234ca829cd3905a636727b1cf631b7d1a5634a90529d7b160c75e53bd848646b26bbc5f11aed3fa60e48fe8a3cb05540e391e4a77719f45754f5f8a7a3d7a9dcc36f0f354a7e2c6929ea76f0e6467753b5896a169a889c7dd0b753b0e7619142873f0dd41cf4e418fba444a27fce4109fd4ece08f9100a3f71ddc1b582b123f63faa9d8c77103214e8e0cf93a2a75f4b441c650bf8a2642fa9d6c8c51dc23b729d5c72f1d7d4ea67ec8117055e1cbc17e53a7838e05543e88fe19fc23a029d2c76b1e1140b681685e0a7470dec71a53a181ca4e7e26292fca72f071c2a4939726694e76197811f27371d7c96dc36925b54e663bb8f08a72f02cc0de53778af614f49689376a1831dc486050e1a66e231278bcf1721393c261948ed28f4743843e4460589a61a6c3eb858f0f461e7c784856d0c094e5629e8f4a8d2f1a5c2f0410f8a760f74087454f8b1638ec2a75393818e03240125391893a13fc99c88c4a58707340de524199fe4b0c67e4e89855a213c311908495573a2446a49eda482142c78d84690a8641fa16dcca91a160b6c67e49c3938601ec55549c3938627b21ebc5fb07ad44de32d913699d711241fd83b8869333fc1a48ceaa71f1a7c237538d86de229a9c5c2dd11813dae73681e69d3310647b541e59d3207925a4cb49094e2d4a9c4cce119de08546734d4ba71232d46a582d51a654e269c48cc305a6335a9c4c2dd05a236aa9c3c0130016024a6a0c6e92345222601b88888dcf1b9c8d14ccf9a8200d401c8cce9a8332d401b8d40a70b1c8439482fea70706142108098825b041c09653818836194a420c84110924dfe104800504c14df67058ad508494dee2b881c2a6f30e0436f80e522c14dde1948f5a9e1b0ca47864f6b8bf6194274bc53f1ed5021e2a58e97004a021c212514186ea45029bac1cb1d01412e825911e88a3161c74f91cf022e0ec422881a4911304b444483bca6e708641158d58a6e3353466c82d11b593c4662683fd1bad0fae1f5842885db0bb47004113857e3c440898188a6df1aec99b536da3c22a2a9b5c06d0422187c21453698e7624129b3ceb7118e169a893c585224d4d962e68e8f0851449e218849d0cfa449c2d35363a676467e8cf80fca0bb3ae474f41ad86fe067c82e8e2d0a5e06b29b0ce431dad)))) (q (q (q (ReplayFast.packedGroup 6 0x30c2748bcd18d626743bb87cd13490e9603b897f12e607844c3853910fe250a0f0c3ab03c2264c3cb91cf022e1cbc1d2899d1286139e2c48ed709af20b448a8ef0874b2f24a048cb31f9a26944cb82ab0eee0d9c35d944083c3150c0f0894303320e944ce8cb70ee225f4a2e849d0a1a3e121d2c3ab128615f42eb85db0ba217242c98fe50a0a3c5470a81170e5e3c2c413885911cd078649985430756004401181e1022e0e942c9846d8f7a3c521d2c53d133a15ec94c9007128507862a183ab0a0a14244a185750b261cbc676922b133901de4bf83ab00ee139c0f083a50b26265c4c98979095214ec26b893325aa231c75b89430afa3e74785846d12b9135e29d83ab0a8a250c282857d022e401c96a446d822e40721d2c07709ce07844bf83ab075e264c4cb8979130e12a42bb8aa1118e3adc4a18199035602ec1d283ff12fa137c23643ff89522a844648893118e225c2bb853b07ba10c41d983ff21250e964bc897f0756165426b8dd112f90786273807724c225fc1d287e90d62265c4c9892512f24c3c4ce898709521d5c3b88659118e257475b890b1de21e4c39b87310cee256435e86310c5a1bcc4a585c103d220bc0f08d2e8d7b0eac6fb84f71dae250a358c99712fe0eac1d7899312f2267425487570ee215ec463890b22861e4c4be86750b22137c23544e780ee25cc4bf84e7132e1ac435e4bc9875600440118bc88d7b0eac0088023128624cc35e8329029a50c44c38bc98f2e473c3dec74d027d1af64a18933133a0ca40a68f5b286221dc96589868d6332cca048943133a261c0cc858306ca138c274897d0b1a15240e38155240e3a043de8cfe89d31dc42cd84312275139e4b989a50eee518c784893281b30554931407792fe01dc4bc89430332166c008801f0032128c06680d912fa10c42c38ff9018645144ce88230ee22f3443981c7012a24cc03e8bc8891b0ecc9f740d989461ac4008801f019a06641ee859b07560e9400c892512fa2694218849b0b0e030c8a2877710462f34450887324de071c23f84e709d22f4c5e786bf0d7a025449980d90bde12345e446b18946066433a86b1093225f421889a78b0e4a2a358c4a30bae17244d3816b0d61269e25181990d3a269c008801f019a25f42c384310b36129c8a280c310462f4443944a3875600441d7801f185d01de4bc897f132614ec03b923f118e3adc9f6894280ef25f44bf8993094614ec371859b074a250c0cc857d0b52231c75b890b1e1606ac01780bb23aa02f4492899d12b21dc43c887930d3e17b49898591130e138c27b811b112a043c21a8077215e1a1265bc591196d41a633a9068a8cf024c212546589a21a7c9e9546382aa152493152ef81764432659c7cd1fb530be2c684d308d630bc2364cb187560eb42a384d525dd30be34f80ca85a730bc65882cf05a632caa30c8c5247d4d2e25590b4a0a7414c9a550b5a16a3faaa2fc37520e92f362cd84450862161c8a280c3019a208c5e68872934f1ddc3b889a6a8270d9ca09545d893a4ce4462932a9e0f45147838e96a8b719d412d827ca8271ddc35d87ae90ff21fc0909413104d3de63c982b50142196c2f687418e823de447f54598efe43c2456c5391159511e0908f0ca843151428250f1833e43c2a04c58b196d34f62a29446985f32c461782cd05a234f29aec24b26b930762b28c1ca6bf45145ca46c7835603ec0c9906a8d8b1b142df86c6a687164c78a468d8d321a3296dc8bf10914af6146839ca447091c9a250a18cb63332832c46101993fb67f68e088cb315ec9af90e287bf10c4439882322890d5625f891b1216160448f88f9114a247444988690eee167429b84e303324ec47ec8355112a450c3c983510e3e1cdc1d4865901520984422884711ae10e41ef86bf0c5a42847a84fdf8e42488c3a84f8d87ba0ecc21892bd1fbe11fa47dc1990a7e0ecc061812111f53db619b813b1f193d4e43393b09e573adc8864e65a532144c8124ca7864a047c6534e1f9842087c6914d5d89521aec870486586d61d7c4328fea87d32be40b5ca3307d205ac1da83e902d62b6c70f8f291ab9387e1bf8f6c9abb511457d8d5d06d21f5c1bd8d1282d70fa470f831f1cca2b6c0b5832128b22b4c4ac89550a9205540c7818b255e02140988025214e0672732d44522a21f6c8ca81af15b22bec4e78aed1fd60534090891d1e6a3d2270fc3e91c3e45443ed9195035e2b6457d89cf15da3fac0a690649c3f0fa456d8ad91eb621d47708feb1ea62bea1f4c1c9038e2b6ca2c83e91c3e2b640cc8f5b10ee21e475b8f35228a273c570814d1d2e4d0a70fc3e903922b6c0e39459139e387ca108aec9c3f1dfc2c784eb0a8239947b48e1f15a6515c57d811f25b5387e0cf90f106fe36043e293c10cd63dea1f4c1c915b6071c3eb87cd0b622beca2b945906d22bd46ae82ab1e562b7c1c78ae510ea21ec1f48ee11016502470f4d5da8b2273c57a8afb029a0aac1b48d5ca8b30ca44e754578ebe2bea7c3cf871fd540661b4931e9c3f406424a8e1f15c13f0e7e18e969e570aac1b4917f1e5551560a78a8ea103047c8404fe781ca3f9a70fc0d71c3d514e3eb8f4ca06312cc1d990311889412e03e904a9b07085c6c152ad89fa500c2f992aca8a31ddca20544f8ade11aaa26c25b06a521964328eeca51b0dfc0cf928d2585) (ReplayFast.packedGroup 6 0x1b7c0aa838101ca4f440e189798a56408a4bac7790f961f124aec5351d61069e2c180c1024a069a4a5c79705e6473a49bc31f1d69239e0e287bc85eb3c5417a8504915f499c09f850a90ff229c94482ed0a092156090902a8eaf164ca2c44ed875e13b42c791d88d630ca45738f0c8cb34cdc98a45d78a76419c45094608ba3234440680fa8aeb501c8fa44a3895615ec9d685a6891b1d7c35d904683c3048466e40d98c623d4203bc329201d007e29e941e803325fc008801f01b212344a1865912e6128c4cb82ab003201dc4be80cd0186318a03bc07712ce0364246865912e624cc2c683af09da479c878899d0f0a4e944d240198cb225cc4bf807712ce036424684a3132e0aac25683ab00220ebc2eb84ed0ba200642ba91e70b1a43c43c281e1134a1b843f08979012a498435d8df88aeb036432c897312fe01dc4b3848d0946265c15584ad128600442eb801f0b9225f406680c318e616ac2d89459133a1aa464244a39266250c008801f0032128c2ba897d019a25e404a80c3094201f45fa465981b224cc2468011003e072432c84a30fba15d44be80cd0d6119662469151134a01dc4b381c9076a26743af8f45028e0dc44bf85d70ba2265c37086bb20b224744ac886123ba098c917831f219a0d62274c19f1fd1123606c8933132625fc25584e9133a15ec80488c91e6a01dc4b38e451296250c9ca895d091a02ec3ab448d81b2123406b807712ce25fc8fa81cd1266264c25584e9133a15ec80488c91e6a250c9ca895d1c8a252c463889706f6067c00885d7003e174432c897d0eae032c88b8e3722d21e1434f86e08eaf4c244ac46598022007c222843108aa033433a900b12b113a603b8967033e123406b897f06f6070c29291f5132612ac06c893300220ebc2768023003e479c2368943039a25f406689870282030c090885518c21f6426e448d81b224cc4c9897f095601dc4b383af09da13a4246899d23ce51644a1897d0b263a840618987118e048469b448d9266264c25586590af6402446288d1101a12344d2908d132e250c3ab894b00f603ec05d80c312fa4c444ac47579266264c255857b06f6196480488c51dc212344d28edd12e6250c4d28993095624cc2bd9009118a232479a88a10a7a166c0a6875f272a257406f839b036a498c3ab854312f20f74646855511611d5e3c580110bb6008c2e4875102820c040f48958891b3c7c297878506f6067c24692c28cb31ad414889431d42231499b93d7134913a603b896701b213a48fa81cd06e238dc4ac44e980ee259c4c9894301b224cc4bf84ab1d4223447ba88c509d225cc0e68329228e0d8c1c544e980ee259c4bf86b5033e4cdc4d28785091b445c4ac40d980ee259c06c8fcb1325036603b896701b226944ac878521e20dfc94440d992fe12ac03b896723d225cc0aa83af09da1ea493183690a66152c2a285a902ce25e44c388c7133a225c8f38943091a25f203bc97f00ee0364274899723c2269432c89930952250c2be90b48cb325fc274899700ee03648f089a50d76175c2e886e1232a1b640e4854724c225e41d580110032345c68e83fd012a3062274c07701b213a41ba90750aca15c4457895889d324cc4bf807701b2250c8f089a50fb2217c4ae839f0392264c2be84ab1c8a252c1ba879a81b301dc4bf894301b2265c32c89930fba1d5c499887f1eee128c4bc84e912fa23ec4c3487f92661f744a183ab0022008c2c5858d130e05044be812119b60ecc0e4911312f11d5e03b87dd26ea15242b287568cb326742c481990ee20eac47389330956196465b897d0b4e231446393390a1a21fa32cc99d11ce24cc25589870cb2257419b899d0ee216244c38aa1118e242c3c986751d6e2314433865912ba25d44ac48e78332239c6768987118e3adc49c44e9933a13a44c981c9035d13a62c483ab075e14f425590091f0a2564463897d0d3e3adc2c892ef08e503664ce89430b1206644bf80d9126e502465b899312fa450c27489130a1a3c4c071493781b2250c4ce897f1266239c49b899291cf06643b883ab0a7a33b4463887f12fa16444734937875624da06cc94300ee25fc0088023130e2f244c980d91266050409086e300ee25fc2eb85d119b21f544d286e10d76335206cc97f133a250c0cc8589130e138c274897d00ee2f244c9858d0a924dd43ea80d8979326740cc8589130e1dc429a84a91d62168c4ae88c5118e219c75b890b12721e4c49989590cea0cdc4bac1990ee2176c76b910d022e02ec8f690ee927315f47d348e799da239c46349378f2e473c492c1170e5e139a473c58907560ebc75b890b035641b43c9487f92163adc2be81990ee244349c88793089a2f8a236c59307560044011846d0a091ef63e990788eaf036435ec37920e91ac60088019012a0eac011801f035e0504358893712720ecc03e8c128d631ac476589748d6304840618c5e8c5b1f747404575875600441d680190a8e32c426a9466874b0d947e941e1899e362203bc07712e625fc0f08987074a264c2bb89430aea265c25485a711a23dd42e0c365254515d60cc81e1130e0eac25591cd0176030c4be895909a24e3a1d2c97f12e601dc0f08987074a24cc27189430b0617042ba89968b83250c0cc8011003e3f34251899d12fa1dc40e38bcc8aeb071c4a181990022007c77e897d019a)) (q (ReplayFast.packedGroup 6 0x291c3fe857b0f021de42b1814d1c0e1cbc0a6853d0af6059453185431d4e045c42d8e169c0f14f42b1816514c6150c78c8ea714d2045c7034d9f8ae2158c0de913d0a4a012a3fec15d0f021de43c28755058245d451d8cc50ffa0c946cf4dc7a56e2ca438a44398ef22a242b884390d7a371a7e3c7d526e92ca62fd85f91e2910e67e3843901aa408c3bc878516521e0416083252039408e7e391510ef210e49e38bbe9f8f1de45054dc781aa1de45b54d5f801a025a5f0c57d11b1211e29e83290d730d9435144398ef22c7a06ac77901aa2c7c6af85711f8e1ee480181c70ef20e0c5f087e883ab07540cc857b0b323adc434890b112a45141a887910f260ea432e80a904c21c7c2f68845108e212446b84390fee1ae43424be1a04615c43d18fc70f721edc06a87690f522f846af85711f8e1ee480181c701aa2c6a5f0c3651b9628ec5f0857b0b3206645889353095623144688dc510ce21cc7ba871306a202a41c68fb71b8d408e06a878516010c0e181932e9f8f1e1406a83811b9e0d945804ef986ca373a6afc78501aa0e0c19f8e0f16020d948154bab8bca195c8418634966f071c5d640d581aa408c3bc8b3709e61cec77c4b3781aa0e0c59b8bab267e2cde59b80d520461de43c287810ed2158c6af832120553be63aa8dcd0f7237c26ceced708f711ec9d84d5f863e05e41c5816f10ea21dc59c8a7910ce3adc4858199069e16247e38fd897570cfc8154b3781aa357c67f4a4194ee2eac59b93b313f927763aa8d911b121cec2568b9a9207150475342d5838e286a0b7c5451d4d03561b187850f020b046d080d4821b231c9a940d592060b5481f83210f0a1e041608779070615a42b18ea701aa3c541d5816f230a0cfc02589dd20a6043430486291e4505be2b18f1507560c841b1816f13ba0764972416f8ae205e40b781bc81ab158c3bc878105aa40fc75389030f0a0b042b880d521861d4c90f85f906c6290463bc155038e06f2520c4f306420e0c19f89dd1b6e34e45208015001a0844109908907e634a2520c13f001200f412c821092070b5481f878106c61de41c185710ac6240c0e18e2102aa3a9c19f811718ed240e190903f05aa240c3c2878105820d8c3bc83830ae2158c0da8a4104062774753817925852906190903f05aa240c0da83630ef20e0c3c085710ac629043da9207036a3a9c9618179026604e46ad81d9214d29060da877907061e042b885631d4e3be4961490386c615c40de8155120527766ce83111ab5240e1c192c485ab0c843c2878105820d8c3bc83830ae2240c0de815502860cfc3aa82d51b39240e81187850ed227745208903167529063c28b3893bb0c843c28383038e050c8338a4113ba047c19f8cc6a0cf050c81187790f0a1cec88e89ad024e1d5466b503f86421e143c082c106c60e0c2b88525207e06f483383111b3a060c8ba50678a4a15c41b181bd03861e141c19023207e148c3b490670b5e41b45218903148141b629988fd1671419e3e39047852e35b281fc52506c615142a092c28a0f16243b485631d6e242c0d485070f21407619f901ca05736d43dc8dc0865b0cb41528d7ca04f07b413d827d0d4a0332811c38120453bb67a585131dd9408e3c28781058236843c28779167d31de1908c99198e04fc021803d18ee039c61e4d5f8f72343269fc86710e9310e6af8d87042a088410f8d3f1b8e310c01f8f84a03b0ac46ce500986f642a23f9c77706ce0e2c76a90bf10f9036e0a190c8813f027c40280c501b6046c3f94f6b8be23dac34248c18be236c44604fef851209427bfc2211efd3fa64278e8591c218d22f3c60d0bce08dc7424fb78cbe44c4376860d109222fc3604fa7846e464a7cec03f048e4d527c8d2eb0c6d3e16124935a9eef17ac10d860f0c6d214e27b88531a2e12bc53a4f73888a243a7b1c7091959355e1fe8d569eaf16f431a4f478c26421496986c29d9739e43038f1496e312f42608b709d634cec25b90e889f314dc27c4e5f822e447a16ccf631cbe32d416c8cd68ffb2a2439d8a78810700ac0ef87fd01053a5608881409bf30fe45f14df7a64616a26e8c19f21a9366e0bb93f9207d360e3c292e686b70dfc1ad4cdb99b64ca26abc02d26ad354e25b8f849a6f14fc7a34be380722f8a42ac53510a919ce3c186729a5b15e487c406f810a01ba694c0392311349629c94028a9f15042a74ceb8bde33aa690c7d91fdd31862fa8c608d5709d435543b583920ed268fc395283913f629c84fc9a3b09349c14d178be63a524a2c03f2445110e13c8944817302e42214cdba3a600620a2c14500310f162c983c48ce315843384007874e001a66ac59525fd32de2c090e2996314ec96a4c858b1e49fa631c58b24f5318601c83bc98bf1eac7b98482985f09440bf8252983312dc9b149118b0e24442ad85591f224512488c58701861154945889b0aba24443c94c138186161475b890b228a06942ae811720b92fd601d90bc97c717d481381ce97a717c46ff43cb8b220f2a36dc6db1b3508965f18bd31a5208741128d2c97c72f8c6a982290462355a5f1cd211a3e08dc6924bd3842a086c6c14bd18be23922340c5ef0d020ef25e7c54b011a0622238c47109be0f0c2394bcd8b8e3eda5e4cf570a5e3c7a573c7cb21ad25fe36f93d08f470e0436f80e510de4f443da87a292fb) (ReplayFast.packedGroup 6 0x7fa79cc2c9066e037c04c4ef78efe4112768c6a70b2a4c023f8c5ed0fe13b0e7618fea9a7f0d947748d3f263d205e34287f7102d3b0625c867d037d391e0908e471f593ab67e487929ccb0cec75681868edf1dbc85287929cc33c648af872f022e27ea574c36915d1385607f838d01ae0d8c72845d18ba22a826e8c78506c1227e061882b113e413c8a24d9f871a21d443e8ee11e26399263ec57d18cf401c7084c1586ca2cf25d5c32708712ace293935087c7164c938426f86724f7a065c57d23d22b6c3c58c1518ce4cbc1bd852f2082037406b8763033e1e8c3d48aed15ca2bd42559353118a231c46888a11d6e3dd41c892f3054a2acc3db93d705863804137800d1cc645bc065864515c2030c8a2928511c631f40df83e317552ace1bd852f2082038406e819f0f4600643c293c10f522aca633d1e915b60dec297904101c203740cf87a300321e149e087a906420c9c5768ad3151e2ace7cf8ab2982b47a456d85351c2223f44688f7518ce0c9c5698c15151d319e8f48adb07222b4c9798c15a40a05541bd904101ca00640cf8c15026e25548544c159f962acc3b58edb12423c4c7088af095672bec0aa837b2082067c3c293c101ca00640aa8339240a429c04581ef031a093c57d8523052e3c7a520cf9f22bd27ee2c4902093bb473c7308e9e8ffb14fc4498f3520e210023dbc37f1ba10bae17592348ea71b948d146ab8bde00cc1dc46098dca410a26bccf3182a03cc63344718d5e0e646124439938e0ca455343ab8912136a1a4c5eb046637fa169c58f239508be2c88ff284230fec5f142018032453c37041f78afa4d9c0d241bf8ab615747688454837b2b546264115833242aa06ac74f1e35008601085710f4501362998ea7004744a429a85391409008600c84d701aa10e43b487fd2046162433a8793122620ac78987790f0245e416980230042078c1bb83ab1dee06643c187850ac60b0408a81bd1b3e0e6482986030d5601342f0829d041a491a0dec143218a44a4477929913f504563c2878105821de48bc80230042078c1bb8ef70ac61d643e386030c02148c6a58f150285035626b857103c60064011802106ee3bdc3fe8439204603543c087790f0a158c16081150eb21f1c291852f037a06fc75387b704a906fe0cc85890ac6045c0a181a9105a2454778872f1e2a182479c41158ae2078c00c802106ee3bdc2b18115037a44f40df8525214e07dc1cd9175230e457414241f78ae2078c1bb8115037e1ed43c287810582408c89c8348822b1e143c082c109ae078c169802300420ddc1d58ef70ffa10e4811819901aa1e0c3bc856d0ac60e6408a81f70e5e3f64489882b11de273a0fbd053040209549e28f1508d6150c5b78db91bbe0b3c6d14115858200642b68563022a14940ad81b505420a8c132831703ee487c0f588db04e6012402691ad08e6431426e822f148107de829828522ba1d5208ac2c10ae21da40e181f7022a07b4829827d0bf23fba08ac019033216242f08753041a414c14e81eb04b642a470a811483ef0b0400c856d0ac607dc3a9906720a607fc0228049009a11c486284dd148219f44ee82a9156507de2b881c301c206642c487690b86084414e825b03ee385608b81a91046219c158835283ef045485481f705c249a23dbc7850f020b040f1837700421d6401187790ae2158c75381150eaa42a40fb8d4a89af078c26b87b70522408c1bb87810f0a0b0481e44d78ae2078c1bb8e21038614943c087b71dee078c3fe8439204606642c487790ac63854753804b022e1cbc26b4e1586ee40aa169d15103c5008e77b89d908721ff481181e31dee008c81482d28eb31e043c18ef522b50b4e4ec915122022c6a011c1e30046454458d40239dee27642b187791dee008c01083ab03c61ff421c902320da1da42c48ced118e242c3c9867503323adc0d580bb1dae045c76085250a7a13fc3c087850ae20b0408a859f06ee15c42b685630f4642a42388b0a80431e043c185cb0ba6385477b87fd0872408c01093b3125d008677b802105a61e043bc85631206263a169c1d70b9607743c087790eb245d4169506d87562c72833d1df1b4d417e0cc858925263f62555c60f155540fe04c89c318990d261a48cf8a07b373c8d08dac8757078c1bc87d31dee0eac815d175073922be0ec81db05390eae0f187d31e06148c2b887a300323bdc3bc902a8047008c00883ab115d40ae2b1918520554076004905e9def40740f144ff896a13fc8a14ec18a0e3b024f3c127023e279a223c00b2079078e3fe84392046035477b81e30f721e043bc857118ee06642c487690ac640fc0b78545022e141c0d488c7104620b448a87931fb21cbc5b1859925324cac286853b10e62d2c2238f19169d078e3fe843920460354836906720da3bdc3fe84392046066406a87d113d22d9c4778827105a22ac48a81e31fb2450c5ad872f169e3c645a5853f1f4541b606a8b06a0cf2d8c9d989e8a07f4efc5838b5b120a14d45b14ef78f0a1e0406a8ef72045135e26b81a89def0b0477b8b06a0571f4c3c1856306ee1b4c6e3915aa04703543c28b270f0a2c043fe90230f0a454459d50238f0a40749e389e2a03b15c435e485ba5ee168a3fec57110b61af44dd87fd10b645445404e078fa6452242dc0d514b1048e0918a528ffb28ec19284390f0a))) (q (q (ReplayFast.packedGroup 6 0x2bae0358a78902f12ac2d3468184ce4c9a0c4d13d214e0702035c81700d606243408b5b06ca2ed42be897d15d62ecc85f85a6976b0d942be8f611ba22ed27b0c3651e4f1ddc73242fd83d20ce417e4c578afa43f240bc06b171a1a0462b86e302ba06642be8f2706ca14545db87711fce2e6c017d353118a231c4338eb712163c2c0d587931fb200bc2f688169e4f06245ad481786a20d3c32d8817025939960cc857d1db642d49f4892303563dd48614c57a5c615f47f38bb926962e6a0c4c68100d6315c4738155038a0de40e080d71d5e44f48f08bb70afa261c4c28bb30982169c46388d11d6e203476b81171cca2af415480ff00e201fc0c4854b16f13ad60108fbc98af01ac62b8bb919f315f44908bb298af01ac3408155038a2ee4501ca030eee15f41b59159176e2c549f481671dae0cdc2998eb494071f648ac8f6116290bf68f682fc8d0327fc340806b108e2d6a340c06b0d0227fc67688c7118a219c50191e10afa315c880814f176e2bb462ac90b1d6e1dc462a4c57995e2c52501d13b1405315676b879119f2314e0cc8b1996320d4a501c9fd140615f4490cfeb12423c4c87e468180d62e34371914f0da61f4c7de83770f8e158c2b687810a561d94793801913fe33b44638eb7115e336c3ac868b09a2381c2fd920b0bfa11cc4e18099184e02ec62b8c5318aa443432b80390d011afe35f86570fe1453e03589ff22773fc45dc5139a5560bea894c7770ee22eea877c39919fd2c6612d90ee93ab275458c8caf140527567f8915913a901ae0358a789e5312ac3af836922fe21ac35d88c5123e4cb49814dd185564a9487e406b80d62ce25ccc6bf0fe12b3e0aa8eaf281901ae5c6806b2252167c5678f2906f6501c0728b9915d92e7606590ba973300641bd8155033e481413192c116be42a20f7c1ef17392c3e77d8ada959f44e42be859f033e0554794837b280e035c0728b5b15d6169c4688f75101a2b3c9d18263161e42ec6e885230ec6380497882ab17652b3e2be8ace95d713042558b98959f2baca248acea273167c5c6913b240a3ca41bd940715da1a5e072801906f644e496090a68d171a2c34b513b971a2d6c86a859f0eaa067c794837b280e03740728019161e42ec305901981962be2305c7630f0a4f0436986dd04c61a7c9178dd125364ae48f885e1001a07b4322860b04fe419438b4b0f8afa2c3c25585a720322ee289cc69f173f03249134b9d8116093a587cb0f173e4c645ce501991a23dd44628ee11dba406458b5129a3d201aa88ec6b5245d43be75b890b03561e4c05d9236a19b18ac8ce4bfb89a249da5afc0c925912d7631591b50f5501ae5c690d7219a27fc0358b390a7a167c5ae8a7b14a64a644628ee11dba4a3453e4b5d8b3e2d748778b5f06522fec946857d265e2ed25fdc19f06f64b0c2978bfb0fc607346864b5f8b3e4a345af50ef99da23147708edd16b52d762cf8b5d0c5e4a345dd406b80d62ce2577c26320820a8414d815b236101ae0358a78892f125c4c5c52d208101ae4ff819f06e201ac880898b0f0a445c877498b93164474577406b99da2314770875f220201ac9dc87a90b3e1f7a88ec3712582067c9c6826303d20ae413d80c9018e0c5c804406b86e24b045db89870ed61eac35a806b15d9440667688c91e6a43e6a128abca1df053c1c18255073543a623082849df7098c9eb47fda76e364a035c371033e4e3434f8efb22d248bc15c80c9018e480403590088ee70da4194853d0ff918be194862e88eb1dcc10f8475230118be1b4853d071618bc78450e399da232479a93951629435e59c90d5a7462bb2866c59f004627fc53c8ced11923cd47a58b14a19306b49eb50c58e5e19d4849d1ed05f51ff61c4838f0c5f1544968414b9e6e509208ecf6510f6202c43c8f35055601f48498e9702c204043fe862f0292052c08e93fc9c371b54a054ab3833e0dfc6c08ab31c59145619083650d463d6c28a85131c3621d2861c0f7071942fe15592a4a15f1dc469f50a586f633fa1c4cedb06520e2249bc38b126e3b5a848d285212238fa849c07d28220e42846c58f27e53b2e17a8ecaa1130a1413d92b7248941ee1ba839a85eb39e417a476791da18a43b34555a0f615543fd4ecba30e3b2c91a92dea107172c93689dc9d1715240e381550311365e6cb8c609ae7076c0ee8e8a89df0b0c15f84ef0e5635ca83ccc8f05ba32224f3c04526b5048e4f38123135d1efe1bd86d522c11c863df87210ecd41c611f906d8c3e4ae2833cc010539123e1d683af091e0062827c7d906ea0e7227cc57f09f1410e0ed8c0098eb300438a4c6f8e32186438e47a18b261dec3a187a098031b5400c91c29277166c49d4bf797ee088410f8c0097ef2fdc11c8c6e98db2fe4636822718e940de27593ea885b429c2164fef83ae452c07280191fde429a258c4b10766114a815c83b230140a60728018a04712ac58850218b26142a803c61d0ca13fce06f82589e7f03e40768c5c9d47170c81b4a3789ee28da326c5fd0c991b7636e87651e3d39c603d89b099f3045c91946078036370a0ffc60703fe3cfc7518e7083ff07fc303ccfd19f20b2c16782cd1a1633843038ca89fdf01249ee454d86b215341af4e7199fa338416b8ca885d7165497d42db898212dc55a41ff83fe0b6c738800d05d507fe024924b0b8e) (ReplayFast.packedGroup 6 0x47bc0a688a9076219d40cf87a300321b741bf8785278216345008473093216c421e8bc9228e178435a80d7069a12045724d83865250cc59f4ae78f0a2b9a35ccef51b061ae418f83810706073492046b989e6008ca1986b9140922a62c18fad1152349277ac3831ddb067c1bf92c30a5e0d6c3d74ec382422762756ce21058538b628a89d89c3b0e0467c913d003210b26c1c9e300ee2cea67cc38112fe039429781c097b32f6478f481387021f1e3e388130f9133d61bf8e2c99cb0e041514caf870231ae3e387c50a5e4dea634c38105412ed62c18bb498bf36045ecc37f0a5e41025ddc37f033e0d825dac1a51ff604844f1422799ca33d41138c0e97631164232857287e300540a983f0975f1b4400c4b978dbe006477a4b7983d2280a58bc90b0e812c4e1c0818895d715940dd4abd824e44b2559c2ab0d61280e1b287409403048429c85831e1a27fc40d86750c7611bc1d88d2493ff048429c85831e1a206c75b890b1d5901de0a6807693930ca4a0a4741a7624ea476b43b589a64c12071c113076a038c3a089ff0fa20ca40a690eb167206647f18f030ac6148c93c8f4d16f23c1c5c6498581763ffa3a0cbb90e8243544c24989865e42024c2c9ff01c64e945db4983888a2b523a0c9ff01c64e6459c462f8e2e16c438a43b581c60ed44ff8bad0c5e2ee21dac1131ff2020494689ff01c62eb44238b3882272ecc1da89830a92167c0408b5b166e3f2c59c819902262ee43bb8367055651041c686bb10ee2e6c75b929f0e81044e0408b5b076a260c7e58b390b3e2cdc2a48987130a0e044be8f5525ca31dc99a8b9b176e0aac18f856501ae12b408a83910b6a2e3443d84cf1016044c5bc80ff00fe2af24c1c08116b60ed45d68aeb0afa12d42d388c51dc226245dc90b51dba260a4c4c57d096a169c4638eb712fa2e6c06191271ff6260e5768bb727462ce24c0c37d0f9a38b49398f2e8227071c2a48c770aca16d424c933501ae21dc43d8eb7101603fc0388e8b212a045c19c8ed70226368458b43a583320e92409c7790fd11ebe1bf8574825b4694409812c876b2ecc1da89fe8e8345145c643b58e82038c1da90d7130e261419483651eb61ebc43a887917723e0479a87790f9a0e04776914d13022c52350c19f0efe0dec9e0858f28b21f345598d830d421e723d7c3670eee0e2c43a8ee128261ebc5cd86b501ca4e7c33d8b8c93031d2c9a0474193fe038c1da8bad108e435a33dc199251d023e04780891ded0ed60718bb7176627fc19482b516724e945dc8efb15d90ad62c481990ee20d947ad8d3f10ea21dc4338eb712164ec41a8910d1fb21e4c15a865b014219ec3a0418f83d22f62071cb5b010329e407191e90101055e0ab818e81032ce407183b50102239e3ec81c51a1902064c080e3076a239c0e2815501022e34061933b1406231c7958bba930302045c680e30b0e0ed40cc88e7225207148a580e528be035c2b2862d175e2ec45cb859d06d610c484e891b123e2254452851725092096411910c876b2ecc59c80e301022e341da8825232a33e44c0898322b22c4c0e28fc6904b47848ca80c30332161c5d8882518ad0ed60408b8d139202045c680e3076a15243d4815524c63b0c4c49159162e0cdc9f043b5971a33e41da49c9939206645d6943b18ad0ed67618bae81c729e407181c9076a280407187dd22a529ee00493f8876b020450080e303920ed453d81c906e238742968525227a13a41da819f2282445c13191dd0ac60d642a6814f0b6a0b8c26d827b04fa4e5c56a936494f72e342e280d107d24eec6344a019402038c3ed858f0392443c0408b8d018631ac9fd8c1b24b6270a500ca0101c6072488987dd176928060718bb713922ce40408b8d1d862eca4e4d1511771038e53c8a0101c629ec9d189c89833030c60c4a7b975a038c500837101024e8c53d8b8c94fb3cd49854a0193fe28048718bac940327fc0408bad01c62e3467688c91e6a0dc49608a0114f64e3415d898721f2053c9dc9169256208343464a7b870609546969455073528060cf8ced1402232479a87df277243e2500c785222e2bb24eac67d09722442071cb39175a317c0718a79140247844ea4a01940232bc58b40e381022e345d68c5f01c629ec53e933a81c7038c0408b8d175a317c86190cd0fb24cec4ff88c91e6a0dd43cd90f8a19b28047f88bbaa187317c86149fd8d32381a071cbad18be008c0408b8d13fa29ec53b80e314fb231477091e11fd629f24fecbad18be008c0408b8d219a27f450080e3118a3b848f09154a19b2eb462f913b218747845db4c5f98be29e237fd0cd0dfd317e59c8bad01022e340118d528103020486183b5218644040408e411dfa16341b98bb717662ee45bc876b1e8a13a429280d70ebe16d42628c5f1735453e2b6856f222d155629f83dd0d761d7c2aa40819672430c04091011c822eca880c1c921853fbe1ba933498bf1aec62f4fc7866e0554a2f83750312066c09b8fef23ed020604090c30b1a15248ca81cb1f8e16d48948efd098a2ee45bc8b9b0ebe1aec62f80d72295020604091512185434e3ea9224a18711145758bac81032ee42228aeb175a072477e90c3063e053c4ff8b79157a05347f5853f0102434a861c44515d62eb40e4907aa17f096c91b503f8cea402a5dad25b207d216e2bd877110b5)) (q (ReplayFast.packedGroup 6 0x63c58081c71eb90c260c7830900a90f961ee849b1142405a02ac4f5024e063c0aa83e50b06174429a8e1111ea390c46288c711a21cbc39e88a11d6e18ec7ba880d1d7a3c2c0d284fb0326156c0ca80bb07623c143058b2f12c22b647dc86a71da22cf423783f305561304261800701fe2ccc02a847e8c170554782837f1ff225f471a8af505562b944a984c101fe323423f8055000d174627a812707ca160c7fc8bbd0556144459d8f0b1d6e21dc1e6838c8a234e8c57844f58106160c1f284ed96363fe458e8ad327462c0423dc3651ba10f961f2808300421b4c1c087c90ec611ec27682c11b422cec55e8b3e89db11ec093808300420f9436983810f92063c279875509ea2af47218b9309da2be227ac18f27c6035c041847b024e00841f286d307021f244be84f30eaa2efc5d0873b11fa27ec28888a3250a2e3c2768af088f7020c01083e50da60e043e4818f12fa13cc3aa858309c62c6c58f8b111c222314463886715a611ec58584ed16020d943b88c5303aa372a276c97d00320e049f1819f01ba182a23dce11118e242c44b8583040e390c9f7855d27b50f961c187e9010613cc3aa838107ca373c6f8836527850f961c187e9010600841c087c30ec61f140c7815509e61d542c19041033e0a5c14883611c020f940938cbf19be0aac70943e596362c7499782ab1ba20c1c6ac43df8fa23d321adc59b07bd0d3675b8869162d0c760e3897d1fc20e0400c87d1266a44f44ca80e1063a2b3c0f1431d838e15241c08c770aca16d424c933501ae25f400c8e1d25ca04dc18f8e8b072201c4601887a86171a947c44309838e2332041c083031e4e9c041818f038e3f2c1c08cff182a0aac67742b3a57648ba103c4b701864732065cae7175e25d2041c2071df6160c0c780cb056614d42d288d11eea23144be8e0d09c60c749d7839106ca0b240ae8b3306160c2419388b115320f741f281e9165634ac048808318690c76065818f0702160c15985350b4a231c75b82071192224c46288a110ce25f40aa82ab054a0c740cc8ffb1e1602f407980f701d2045c1a681e31ff22b221a6c7a90672393c1a68fbf09be478a1a6cba516fe0d948198f51090615647db8350863b3bec27a8b3c840f160c06582b30702081c18e8af91f7e374457a4207831e032c159897d00320e040aa8785240a067c82093c12152035c09b835b0a46079c97985230a6a160c2d288d1101a3dd40c78391063e0634038808d01fe3ac45ba820715c10ace5df83811f7e2ef41558af127460f346c340cb870211ec6c3847b0196063c1c082b30da60d342c183cd0a6a16944688f7507220d9419384f488f7032c0c7897d07020acc369834d115e00642c184e3054a1a2c23d85350b4a3b9c27a88c5118e0c7c3b888671d6e242c9d88ffb1e161d0415781d501d2045c0f99013214e328a23dc3810da622bc4be801902aa2b0459d833903d217440f4833907021b4c457897d0032055429187630eca079c276868d1c3a082c72881b10512429c13f8131240602ec157847b22191a2e065818f07020acc369834d054a0f341b284f587021b4c457897d003205545998a9909560ce40f484f50ba31f242b485712416400c61782590302024447644f583d20ce41c086d3115e25f400c81550a461d8c3b281e70d1a13b41058e5101ae429c144813104fe063405d80710ba113b64578251053a191475543cd86ca2cea1a6c58309c62b6457883650ee214d42d28dcb118a231c0ea8f5285670e040c7897d01961e2c1c187e90566364a18ec36515b10ace0f1818f0f160e0c3f482b3054a38342c184e303d20aac5de8b3d182a2e8c29a85a51aa606643b88d4f095623146fb8873239a10d46d942b3a5e60ce4137cdcf070a3702065c18f0f160e0c85d8efb0195081e24c87630a56148c00c86d30dba1e14345929b1ef60f3482a818d084a0c7c1c8887d1e2638445d084a716f5032e0658af083cf04dc13741e385560a94563418f831e078c4ec812707060cfc99f84f302861ae410381e71415081e279878b0e7638c20f1c6b903c613cc0c7814307060cfc99f81210fa2332a0f3c7cd1995078e0c784f302864cfc1c1833f02421ae40f3853903c605347ea8f0d28621cbc40d8f351d6e21e41038bb51b06030c56c858f0f9a1e743538b2e840f1a847b28bc283cf048429c84f30f161d546648ab31c25063e1a6818f0d7242dc4fc859b0fa2160c27190eb07022ffc7f189e30a461da40cc8f4d07be27d20c7c34d09da278c504892f12661ae41c0818f14161de43e687c524e64d020c7c2ab0ee20d940cc892d12620b241c1858309c60e941c68fa5139e030405e887510ee21e439887371f02219c75b890b27620d4478587930566196c8d284f5108a20cc46b87ef03ce1d840a8820707ce0c74407818f175513b61a684ec930302ec98444ed9df6273a240c0d70d6a2f621a6c6b9069a12043e8838117fe3f8c29185631e9a49e40908539029a0ca4786943110362cbc595863b223d120635c90eb069b0d34090853913922acc60a434d8d720d341bf8785033e4f042768980869b048429c8481069a4322240cab317850d3635c81210a7205341948f0d13fe22a440d8f351d6e21e40d28391089a0d341558b90869b27fc09085391e1a206c75b81a5065202ec2c181a90ab620644508fd50e5e) (q (ReplayFast.packedGroup 6 0x3b6c92c831902d2046423a42cfa5b23b541c5851d0a263f1215bd0970b4d0ad625a85a7118e3adc44b890b242a1cbc33e87931cd63f241d88d8484ff457c4928f1883df07640ed829a803f007c67641e386ca27220a4c00706520ad203bc3b1059d015629b849b1f19001e0a4807704fe078c2c780070a92071c7fe85b509f601540a480770b062c0458e819906ce0aaca288fd30d76030c084cb11098a2c2a003c055029201dc279814303de042415b89e312c2001ca008b3d1f9a1f5c5958cdd2096134c597410980aa052408489d883c709fc02a814903c61ac458f82b7167d1ac603b854900aa13cc3aa814902aa071c68593c306ce1dd20f1c27f00aa13cc3aa8149028607bc66b93c3056e078c58f427f8d6201540a4827f09f62c7a13fc0771f96078e02a81490706383c79940558e7a1cfc0a4836900aa01dc13f854902aa498c0e381e30e3e163c2da8499242601da38fcf87167d078e13f8077038e05542a481490b060aac3d68ffd167a26540f18feb0672079c48d818b212a3adc38f47ad829201dc59f8bc303323fac950891b28522e4a39fc73d02920da402a807704fe15240aa9263038e160c7998edd063e246c39f818b212a3adc4b181370e3d1cf603b8fcb04fd0ed62c683b484ff1cf43c5827f0592052403b838306d204244f181990eee3fac1f48ed312362eac75b8869176a0d4405d825b20211cf613f82c90292160c3af836902121cf481289e31e66246c18f89fe8e7b0424505427f84fe1ac63c580770ab34e8c1f4427f859205242c183830212282c7998edd1756246c4e7916912164f920f7c1271d8506ae92a882082134e94084414980aa26844d280770b0606ac09381490a92071c0f78b411e163adc4168877122a510c65b827e83df015403b8149038e15240d581270b060a9c8f2836301ae4c7c43a887711423adc0f7427f978e3ff45e241498356049c1648055133e01dc2798a0d028614e447e8bc72802001c5e287d71f9a33745c084d320962e52003c32f0a72049c2c182ab1eca4204483887700fa01cc0a48eb70c76069427e8d250e7a001a0d5c07700aa160c27984e303562d040cc827f141a15240e38559178a4a847fe8b95178e45140618771104613d45d384cd1a2a40045c0455980ee015413f8a0d038e15240aa81ab1682066459089a1134a160ca21887710f23adc4498f0b228a045c5ca8e8b0316163494f8efd00e20ce42da8ba717022b2c24c853701b113d62cd90b2859f10bc235427f80aa06aca1a8b40835701540d58b2083df06a40d2855b01862e5494f8efd174e4fc45c041ab80aa01dc7e58a0d0a72048402a84f50d62206c1528eb715962bec4c081a480ef09fc27d81ef04fe38444628ee100ee06ac7f58b0083df07bc13f42b78eee0d9c09385831e16208c43381911d6e21dc77087ad0716144c167890484ff01dc0d580550b062f0459088ed168106ae0d5827f00ee0adc9d184fb15a50ade29a807706d213ec0b38b1e84ff06ac0f7c07709f62c6a0d5c055178201dc5908abd15ce2f1a0c7c2b705f101de0f7818f00ee38444638eb7118a3b8429a858306d2059c7f58edb275e2cfc2ae82ab054a06ac59e8a99130a2b620f7c18f00ee38444638eb7118a3b8445085350b060da40b38edb275e3b9c2ac87691f920c7c193811704fe48140aa819f06f61a849f193c10032035c8538a0327460d7c979828903dd280e5648ba51c9e32345bf427f87060734852418f80ee0da43af8583031e2cec0cc87771fd63b5448d892315e20c7c1938eb710d2242c7ba8ac11ff60d441c681e90176096c1558a0304fe2ef434e8bbe831f063c5bcc511177d2c5e1bd8dce831f01dc1b4818f140a48144c985831dba246c4858af111524f8a084d43502112b3e1468dc880ef01545678bc100ee2d040cc8207172a2c5c34d836500aa160c7088ee7118e0c9c57d8eb7159607a4a0b8ffa962f015403b8b4106ca2f045e38e111dce2314463831f064e2bec4338eb712162de4565407780ee0154573d3a315f501de02a8077141a48145e089a50b062f1c70888c712164f8c4548afa80ef015403b8bc0959f01541c18bc50fce2ace1558d92875f30041d791070031280648d8edc93ff3adc49bcfeb1d8a246c397886911691c7e0aa8117026205dc38f4483894e0f748198483250a10d45cc48a986f61a949608769214e1e4c3f7c67511fd182e1938fa88be712cc03f919a87cf1dac30541098b3a14e4271943d029a13d4194875f06d222a440c881b1e6a22c41d385f31f023b8431d933d2306042418c41518fde235c0a883e7101d23fe13181f304f923b60938c66916b06643bb8367116a3c2a466d2b50086006c06641098c2e042245ac117227121ee3b48f4090430ecc6eb47b3854a3e1a3bacedd0e7f246c4918eb71eea24da38fc1a9214e064c0dd465d9c5e16ca15bcd7f05ed042638f85390b3a160c27192ad0e7e1dd447f87b31042197415b810911691f0e06380c90f3b0c5c8544741855650fa35cc3691ba11a960cf837b1c651a8607293e28d170d9c6e8460b864e3b4a2e8c1d903ae093a27dc127098513d629c944689870c849cd43099dc23adc7e48eda831f048429c89c88107067c1bd92c280ab063c02a8cb30612130c0418055031e13cc3aa81c70702342c67f83652641130e02a80830612) (ReplayFast.packedGroup 6 0x3c4c48d93e688f715f44f183670eee4fa425a81170fe60c7c00380e308f6164c3a68f1b0a6616944628867116911ee2be89e306ce1ddc9f487f3063e24dc505447583aa007c5068933125e001c071838301060dec292815b02b20da423a847b1c1e0cfc6da447b8b26156a23ac01f141a0da41c187e3039a344a0eac01f03aa11ec00f89de83ab075423a800701c61d5c3bf819f0b260e0c041837b0a4a051c0ad8159278243dc345855b8e9a3bdc09e8f1a88eb001c0718593003e0ad45e0939d16361d34713869d15e1075600f81d508ea11ee4238b41273a272223ac347003e075415a83830106051c29690f70ab61a2c1d7847b08ea2f1a1d7c5c90bb60eba23dc01f03aa0e0c041814721ee05641bd847b0ae91a2e1a3801f08ea2c8223dc34719da231c485857d115211ea2adc475134111ee23a8afa83ab2f049d28bbe821b0ca4505401f821a007c23d838303aa3bb44f141d599da0ca47d5401f803e043615a847b06ca1b4c1c183811ff21ae43b8855b0d164ec412d8c69039a03946888bd7279227e40ea810c8d734f24505468b83321dc41a8855b8ee215f400380e310da219c789882b121233b42d285a71ff63b5c77887930a66112c08b872f1e3a27d200fc01f08f60e0c776855a803f0e141b18383039a11ec2be800701c60ad43698eed19f222bc4f18b331c3a33b4152814d003e12ac09e88c5118e2a6469b8e051142225c595807101da03cc2a1915f0c924244597455ba792278a288c7cb1d9111ee50282b507063fe45df928d16760f34181c7710332162419480070716262c43a887710ce3adc485834f06a23fec7bc8ef0856b0c0c15a8bc5177a0e0c3f3868b000e044c1b4847b1e4e2cf223dc997132a2ef49f186a106f61c7c28842b586061a2c15a847b0ab615f43ba8b0112422c82261c4c316821eb459044c3898612d4580455b8d160c0c15a847b000e044c2a2815524c64f8c06b857d0a8a1ae42ad447b97822c6c1b4875f22b24c7c59d88750d423b844358ba0856b1a2c181800702263f944ff857d056a11ec5a08b3f06d21dac78b42b58d16001c0898545060605547f2813b13fe498c0cf837b240a15f435c89a1178e42a415a83cb172927fe5e08bbf05564cc24ebc38123e5260659d8b1b215e2efa1e7c773171d0c0e1e7868b06062cf45de800702260e0c60a8515163a3f9409d87e9177a0e044be8511a2c62e8c2558df289db096c1a54303879e001c089868b06063f942c9838112fa14442be84ed0eeb15f4a244511800e044c345854516762c6c5d087ad095a045c8b18f1b26b236ba181c3cf0d160e0c3f4877502ba0e042888dcf22e215f41818dac8eeb1a2c003811302760f3c1c187e902ba25f48b187750a211d663ac914c8a23001c59d812d177d0f3e3458981132e14442be837f02aa410406b8785033e4f041e7800702260e0c350871f17462bd49d187e9217633d43b186b522de0adc5c8498186fe1e140cf93c10d16055482080070226151427586a10dba006438f89810b260f8c2b98f1b0ce21d0c82449818d16001c08986a106fe1e140cf93c102aa410400c871f22c614441c187e90eeb13041558d988a232ef434582ab000e044c1c18bbd13260dfc3c2819f2782055482086a10e3e2e848b184ad1b3214443f443cf8d160e0c00381131fca1fa400381131b0233d462f876306fe1e140cf93c102aa481435080e1172e0064a07874f079e34f2345c775130227fc3458a0113ad1a2e2be8a0d14121a2c4f14a0185921dd44c089ff108e27224ffca0513bf2cec9cc8bc093030e0c3ba81cd068e020c1bd9147028e035c072898113fe43dc4ef49ff941a282479489f893bf277c23a8bc493bf33b44688f7506523d924c0c98114091dd61c18eed0eea275c1c18eed0eea281459d898b16351dd61c18eed13be15f43ba8a0908f6278a3bac38313be3bb43ba884716791dd64ef8383000e044c77681cd19f2211c3ba916309820aac67949df8706001c0898eed039a33e41c0898f177a2e8470e84ad027a458c1e68d0e93af007c71689e2803f211c00f811f160127264f184751681262e08f87ac930b0efc2374981800e044c1c187e717824e949ce8bbf1ed22c6a4afc77d1909249e155942e924b472417581dd0ef9241ea25806a8567098c159449b893640ca15ac57d0569241609c83ca87130da41c448ed8e5e1142471d2cb14011246262843b06f603944c5849090430da44108f2706d215f4581832109864c7c39f811710fa2cc48af8f1311b22cb2410c3690ed620840b393191dd6399457f853b0e5e3c6457e430986d20c241c64821a6761c8c72188c70762045c48593ab0a111eb61b28d3f259e4c7a3c8d33b1c86512c39188c7022e15741d8890b25661e42391c0c30e464cea3bac117027a007c4938e1c8ee71cbc78e412d86ca1dc40cc858905560e9469f838d017a030443a887710ce3adc48593b106a23b5c09687928e7f3b9499d473d9ca640b238fc1330272429a358c57d0b4e231446388a10a0e11fa15bc49d056e238a2adc155033e0aac87e84c1265e23441908f75101a257c978813302724022283c4eb0ab610bc28385728a27030c76090aa89f7277c8ac89d6896b0d9c2be877727d23c2a184c875061221da23acced11923cd44628ee11f0214f43af8369065205343b9801f267a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec43b881b0c16058456580711fed0cbe506837b170201f42538c451c76025402f806120810cb650493a517890476222801f000e0e0c37182ab0fc24cc46128e2b133e268c506849917020ca408e41ed86f6067c2c5878521e24f040f642e980fa129c08042b58d3e098c45391c704fa0ba474f41ed86f63f2c0cf858b0a8213ac3c281ed0ae606fc21f8317215204d415a42cf978a2cf48ac8b1c83c728245e29399167902e600f8a0d1702262c29f8b210172078a160c36506d22d0215ac2b9202507b68bd878506fa0d720eacb290c9506fe09e83ca831b007c50489e305560d9ca2886b50d764e844fc416f803e1504a29832f023e0b3c0c6836705563d944c4887700fa3adc5958e2b099e05ba017c01f0a82514c5e28a0d005e2c820c6cbc506ce2cf20b7d15f12021e620b3c0c30b0e144c59e8ba320be1284476413981ca1b54266916081ab030c25c85871eca21dc43e8eb7113e41cc0d240b9822e4b32027c5891d6e242c9fb905c805f0cbc08f8f6510ee21e475b8f35034a058405d807d170238ac2678798803f001c00f804f005e2eb459d80b91fca2c6c06a9159178103560178007175a02e44c9898f0a220ad205cc04f005e2cec00f8bbf01722f041b3813915e20a9456080d5067207a41a69156817300bc02783cd01aa02e45df85891676066400f8007175a15144c9898f02aa0e0409c8af1054a2b04727833903ce220404281e916f6503c7288071069a404c06b8809055e45941e790c0827302e40178bbf0b12013c59d8199003e001c5d685451fa63e9406183ce81ab013c01789808173013c0178b3b177e1dc40038bad003e04ec58d8589022e3c2c4118867009e00bc59d83cd1dd100be0278007005e2ce40cc8906805f15f4027801f056a00bc05c8fe516020c8406a8ff916820da439f931f165e21f48af8f1311b22caa06ac04f003e02e47f282b5022e3fe426140b9809e00bc00f81550a8a2cfc06a8b4106d20f9c4108167153204ec72780b881ab013c0178b3f12ce258c00f81550a8a15f415a80d512fa1b4c1c08b3309564d4c46388d11d6e242c7ba880d15b2182c54c81391102393c0f38071010a2cac363940f1c2a0f7406180e903362cbc2c886b082730e0459f896712c6055458080210f921d8c0b7916f058215945979013215245140f5855d1d72352a06ac04f005e259c4b1801f02aa0ad409c813b02662c0401086d307022c4c38f87c9281e05e4295806f065a2a62017c01f005e164c2a282b501aa14141d88ff906ca3c9c0c640d5805e0ad47fc80d4805f06fc0178f61178d00be15a857d037e0664a25847503aa07b4164802e88eb40047f38b73172a0ade25e90b483db013c0df801f0a8a14544108b2083ab06fc027801f022e04ec26141bf837e0e0415a86d3003e25f40cc85450afa013ca2581d5059200bc1b28ba5172612ac2c8915f0b4e14145bf88c7076214ec0878eb7275e03cc7fd402f8332512c00f85450afa057415a86e3000e1dc40f68b8906ca00ba0f6cf1d22be1cbc77889131e2623649a98b7683ab00843e4876322de0b046d08b0a837f007c4be857d022e04ec7858eb7118e169c0df84ab0ee234fc58841bf8a2a2c7a0c6c1992896007c0aa85450afa0ad45ca915f170214ec351831f031a01c47f3810f174d035600f857d056a045c09c8f0b096a390c75b89a1134a2e54463808711b22e02043c69b09a2021c9e940b98a762caa027c1bf0afa03541b487a9003e02e42a2815524c6067c027837b27c61a840ea877f27464f0438f8ad3263e21f478985a50a7611d20eac57d06d2075498f931910fa2e94789881683ab2c7c2518b10837f03540278b1b06423ccc5bc40d581aa2b9c0df4087887e457c1df84d10266021a0dfcbc707061f8c5e0857d134226940cf801f0172151415a93e30d421c7c06b8ba726a612ac46288c711a222847ba860b159607545ca80c328960adc06581bf0d6a2e0433a91da83ab16448af8507191a2e0206ac1d5033e1e141bf93c107061ebc05c804f003e0ad4369897d1ff21b7485d80dd00321d8c38f816f22de158406a901883ab0dfc15a80b9033e1e149e089930d9a013c1c187af003e1b4c36e90bb01ba1c7c3b1816f22de158457880d584c60acc3468bbb0ce60b0c7bd800d03da033494840cb8862126a05cc007009e2c545d6806b064202e45dc83690e7d02e61c18007175a01ac0278b150f5e035c1bf8785033e0c84222801f056a1b4c4be8ff921762e6c5db85970a4e1d749a98573118a02e47c088a1053a2eec9428203055e146c18d404f803e032c3d480d50a8a055490282b506f64f8c93181d52582013a0eac7a9003e15140aa92631fca07549988af883ab055497981e712aa429a06ac0d50afa007c003806b2676231c4858aed130e481486a93e311522eda06ac0cb0f52007c15a8007175a264c4c78af106f6013a065c1d5003e001c1c180d501962ee47f287e3162d032e77d80ca88eb2b7c99d942a81970dfc06540d583aa007c15a800706c611d45dc89a513422bec027c13b0a8a13ac0cf8155240a229c13186a120124a2415d804f01aa1d9c83344759df60d8c065c2b5033e1e149e080cb003e0e0c5ce8af883ab2f0477d8af08323183445b401f803e07545028a0d0afa11d44f187f306ce1ddc25a847b13b20b340c8886d10d2) (ReplayFast.packedGroup 6 0x5342a0858b000e2b6c371810d16d625b44b88b5508ea3d245a584d528ca2d3c1e380c318f111d62c4881910363b8448589fb18261eac3c987330d7d035606a860b09f611d48f4867a83130dd40c4434b86962bca23ac0d50c16001c56d8007160a2d949d1847489f7035430589cb274613ea305c78b07d2182c8ca878b07d2001c9d186708c17157430541a183423a6a305d3a30c1515763ed81ed8392343206ac00701aa2b6c0f68af3139647a41a5cad7033215720f6c0d5139e001c56d8fcb03d9035606a834b0cf72f0458d9159167511d68ac8b228697035423a834a8c6b080c88e4475a3d228121a5c00716c5035631a867b01aa07b634d854902aa517c7f783750aca15ac0cd80e501c20d2c15f85d908ea07b419d875524ca1a2c5808a9306d6310a345d15926421a2a34dc54902aa517c7f783750aca15ac0cd80e501c20d2c15f85d908ea07b419d80810eaa4994590868b0e762f1a345cdcd1b560c446b5468186ea4504072917c8cf718d400386718c9619565839159164d192e0038b6c8c6b3f2c131862d229e0dbc8b5835903923eec277462d800e27a227dc4fb140d182e00389db13a645644f54609a6ba313206dc0db010117465b3867d169d17260ac819b2585165e0f482528b0713dc089455d95a247ec56b455b8e5e0baa2acc19f2011145645382bb04c6419c34c88fe8a0f159490d44c38d02396a25ac0530947184c10492d30d81126e5fa80ab0c82093a23dc3b120410f4e6fa83d3190511d699a902925c910460e38549082111b6346869908a3083483344118b1a4a843f0850287cf2bac28143cfa146503a135c26b06bd0f36830854e879715042c5915d019a111c63143af8076366a1d6c04720c90e9630986c2831b15bc0c643918c421c821c6c0e50f7d0df62f2875286c30e0c5d5434d875a0eba1a5c1cb0c590d260158348865f1134355432d8b06349218ec02d19d50c262f58d3a8607020452942c18a8a241215ac0470821096e2e893ca83db0714a1141e38e9a4ffa0ddd2c1208906362b3867082df183430441498b161504142827d027302bc1e3412da636206208ec62920cd04361bd8138805f484490b801f8de6379a003c007003e00bc08980e30a9204345db811d1ff904360178007003e04345c680e3022604b459c8199228a208c7708edd274e2ee2096c02f000e007c7e580e2823b00bc003801f01c6167c59b410d81c61524089859f166e4a8206ac9e313b202e68ac8a0c815b1d8c779404f87021d62017c10d009e007c2a080b901aa3f9401782cf038e3ff2017c10d01720b0401782ab071a21d443b8ee11d6e02b40cc8feb26bd02b6086804f01aa3f94017801f0b16150459780ad1601035605c804f0f16007c1c180d50fae04743a691d107d10476707833f1b810356017810d009e007c16081e3055603543a692cd239e045c1d8830902390356017810d003e162c2a083831c1e03545ca8b2f13ea217c58540b9805e0434027801f0f9a3f8400f85410f9a1de42368fe313ae258c497897b132a0ca433d402f803e013c2a09453021a04b40178fe5059e0434027812d003e0b04155838d10ea3b8405c875f22fe3fac3d88b330d6a4e8205cc10d009e04b400f802f1fca0b041c6887510ce1e2c5a08b2103323ba4158855106963f4c1f4825b01761a9c140402f809e0434096801f0a82514c01782ab03c500be086804f025a0b0400f838d10ea3b84017874d259a3c6408b830901722d02017c04f021a04b400f854128a600bc0c68feb02de2c02096c01f0f9a3f842a087cd232e0064715945313ae258c497899512ee0d94493411d972a2f1450680c309720ca48288877071d0436027878b0ab2007a056c32101a9013e00f811d009e02b45c98b3f0b0e030c1b283a51ff60aac4118eb71dc221dc7f58f5b263e2f1c086831d163d02b608e801f0b1615041c1812d02920554a0481c70a06486c35787e109321354389870b0e221b8c80d813b0266420c68492172426341432b82a50c1a179431a88df113a429c34281bb018602b46324149825a013c1a6412d809e047400f812d2812162c28187d1038e055490d897d1626059c4bd412d803e0474027858b070204b432a87d10da600647f18c6b00420374070814912c624bc1b2830282933e7c8b3412d8b1204b4289832e825b27d45c88149165d013e08e801f1f9604b415a801f023a04b47e581ed13ea2834061876b1dba013c48d41ed803e0dec08e812d1f9607b419681390b12067c9d28b95174e030c250891108a219d43978afb04c6471c8bd8b2106c2047c3b48ecd034907b62c482ab0a264cc45ca412d833e162c27587a317b9047608e801f0b161504003838303da05740aa9409038e140c48292a10fc22c4c4b1899b025a26520f6c11d03da0d340868b3f1e622f1a1a6c01f069a283447189e2869b0b049d28303168107b608e801f0a820f7c1c081ed1416043459f8bc3029a0d944c582ab22322c7c5bf83bf129636d20f6c1ed065f282459e8c15060507b600382ab03da04b44f141ed803e0ca40a6839110ee21e49658f351d2e3984595411d803e3f2c0f6811d056b2f1c5058f090ed21a941f4411d8706007c0f6837b1f960474196832f1e664e9470782b5139d0cbe7f3801f09a63f2c2c58541141a2e9c194832f22be0efc78c81170e5e)) (q (ReplayFast.packedGroup 6 0x3b46f08d0d194216ac0558e0b019a375c1318043008a33646a6827d033e4e8c11586650d5234a42ff91fe88db364c236865581da3282236c6551b26157c2668019016202ac066800f008a353413186a506f63f2c115827d0f0e11b430b46559b26157c058834701da32840558e0b075603346eb8def008a353411581cf105e39dc13191b71af1192e626862181e6364a27dc0bb1bda0a1422684fa8897112c2268de10667104c6eb416b82d60cca30bc9a900fa2852305cdef0b7f0a44650451b907639dc88d825d04be328400285bf0cbe08248238dee89f739e46eb44b99bde35b432b8f4680b7185c02d8208876f469c62642a581e203b46f08c4d01221382058c0b1054a34340e481c71b26182c25c81b91b9e175468681c9038e364c30584b901ca00640dc8dcf01ba0edc3698fe3004213ec32281f10c5e1a64068866f19024f341b28a2489f713ec28d89ae897312e4650461187021b4c635460b9b26182626a855f837a378225cc0ed01d2157a23ac4f713850a9652180b11b2606f46f082a51a1a06e46e780e101ca136423a836514a911d66c981c5073a26dc23a8a1b0f36037c4328a8300423f8a23ac07b189a107c7ce8474854b364c5178ca101da03a46868c4d190200ec0668013003602bc2068a55039a0a940bf81771436370419091f9147110360e2837501260e74120829a836f00ec92140b1872e364c68681c7039218442ea8dcf036606dc0dc860b055632845f78a4f147e297425c80ed01d23fac6f08c4d1902246c2d685ab27f600ec485865d081a03348a186090a6202c452d8def0c42506a308cd0d03920e046e78611148a0d9452b46119b260aac68681c914b1182e5228a5713720d946e7838127322a1a304ca5114b917562ea836506d2292a2eaca3f06d629722afcc4d27f632021f3c15507cd15764328a38872f29fc1cb855d156629522aec37501ca32846c9839d01da03a41548c4d1902286c01d8241019a02bc14d439789ba378425c83968aaf279403f89c08aab05341948fc30715146e04c81a5189913ee1b083431b8106f607b80f101f206f223acde7045a3532223c221042a087c6f386091a99100e0e78d4c878b2a1435d8a70876f1d640ee81db207a24d21cbc4dd170a12b46f043338b8a0ccc6f6435596de136c6f0434b949e296c52b8303149a19f41d98ded07a2375a0decca1037a3202199ca31219e0fa2198c28d1b9d0bb64009130859f17946fd426b800e161c2c48b5080ef138c19680770abd078e7f5836b06a9065e2a481550665065610f8d268313001c5ad40b3816607020b0d21b031104fe09f90d9032904fe67e8dc1072e36d2084c2a90be5035608481970aba2c6c06a8109032e15740b0811f02ba0d2c192877f06e2067c1ae813f03c6036c66c87a11c01078e1b8877f033e0d741cc91750b2609aa09fc15d198e37040a18e0105da04443ec85d5027e0f1401e943915b9058608f815d064a05840a19175198d058633d8593023e05743bf8371033e0d740b0826b073233640f18f2c84d73d147dd8525200a012a0cbc197045f001c583419782120354003819715b5069603e807b1539065e32593a310ca04b60038b26821303542238109025a2c6a0cad0ef1b9d0646729826a82cf02ec85f4161823e0dc4192819f247a331a096c0d5088e042409687df177e047c2c48bc1131a26445de876b0a2622b45c7808102ce0fcc13f8f19077e2cec39783711d7e27ec6eb8913103620ac47781a5032a065c06083b711061fac0398161063e0e720b3c11f02ba2dec03e8474825b2efc08f858915e22f043b588ad010204b40b38b8f0186069441689151d7e1cbc04085432002047c5c780c3034a20a444d80811742128471f83b11e2a158c2b291170cf5059e13f9465229e2cea096c76b13222634371811f16f601f40968b8f018612cc0d289111046209c41686790cfe3b844498f35122a3d240b08ebf0a3a4d3c198873303221eaa096cb7b0ed622b40408af1023e1a7c096859100fa14fc263822f1c4a02ec1d881a51046209c77088931e6a3d2428d851d16ba100a096cb7b0a7e04b45d0410982ce2c7c0b3810903923bf48898589163a144c585410982ce2c840e4815d021202040a1873482131dac2c481c9035e1abc3ee849916122c742aa85130211059e0b38af903922f1c167815d028645d465342cf82ba182c8ac8b3e82cf072416783f3288a072477e91130aae1dac45680810b16472c27d915902ce2cba2abc589178a144c5ca44fb83920dc48bb42cf8392155c3b588ad010206bc3ee82cf288a254c4ab84fb15e90b3e0e4876b115a02040d787dd02ba182c8ac82cf165625944b084fa8c1745ec9c64557823e07240ae8b810a7e23f404086af093201f4305451f894a1552096c3dd0b3a05343af812c89f71d7c0a6859d023e14fc7a48fa31032206c3d38557032a065c7708eb713f6147c82c84fb0349182e30584750b6230448308ca8825b3d2c0968fa28c1733448308c4489f718441f087330e72030435b444781aa001c2238b6288eb33648308c4c888f0574003833f088e038c0a193bf0eaa04847078cc8888f001c3258655000e2c1c2c5815d22f6067c1bd835d0f0e240c2b687690c960cfc0ae8447022e001c19284750fc22dac5b385890a262d3c7158b4b20c2310223ac3250ebe) (ReplayFast.packedGroup 6 0x9c04e8c811b26167c0208dd701620d2c41886e30e1e1c144268de71bde03a41168ca10c0235e4686828d055a0e0c137825d82fe0732097cc4d1b261824097802702bf09e4068412f989a364c3048d93189a009c009812f07e6157c6a68d930b3e0eac6f383af069104be6c980270026157c626859f075610cc6f340b78e12057a013cd930abe02dc6268d93004e32046f680130b3e04bc1428d511bae0cbc12e84e0825f02dc6268027190237b46c980130b3e28a4074844d089632846eb84e109b21a3c8c540b7825e009e05b803b1b2637b4009859f01a20334057827d004e0b6c2af40b79b26313405b8045063b03340558654816f31346f68d931a9a08ac5e88839117a20dc44580130b3e034413e80af019a011c6eb831d1bc202dc6f786331bce1bcc7888f7701da0d52325c297194118ce7b18654816f31341158bd1105e20ec05b46218bd6183c7bb88dd11be20ec4188209000237fa2e2d131000637fa067d125105e20ec73b937f1d4a35b4650824523f902766a68d93007619d405d859f093217d46f3822d0c6648e40678d79013a18046f78705211613842e28c2907e61882319c59f0bea379c11684990cea02ec13b8d790c0237bc3828cad09c232841f98413014a18866eb91251a522f8c4178577154239dc4638261112e198422a46018bea379c2f5822d0c020fcc20990e51bae237c41891248c0317d46f386ed045a136402084771bae388c94a91248beb1c3c39245ab8e0a422a1d7c5eb045620e445e80ed075d10ce6a685eb189a364c11584e10e0a37bc0178dd71e224394206c8df1062073a1d5cd4d1b260ad46eb85f50b3e1c3c27083f3093208ac33a80bb1c9234a45f1882f0aee2a8441d8e77118e03b444b8ca108aa0eac2198def22624b1c2068d788a9f3e746864037877200dc66c42db842600ec5f7927d1af20b6c6f38221046e35b46e080630973221c04b841d24c90b6e32d841f0b7e138426c91fd00c61b8c3848477194235b46f7913725b60e92013cded1b26167c0b58de10dea00ec93e8d790cb6009c1f984b91bce1c742f284fb05b608f46b644b99bc237b4347824b1bae0b6c224871909561b5455840278b3e05ac6f085ab0e3a009c12584bd155105ae6c9803b1bda35446eb85ef24fa35e40b583f3083e153c6f38ca10de644dc73388451cee35b4470884b00c6343487282ad1f3a37bc14a826e82d737b427084d908ee05ac6508cf70dc6092c2df870900c612e22dfc03b235d16b62248be28b5712dc5b8454f9bda379c2f28d930de6011405580cf04e635e432d84fb1ada0a5c6f7871521ca183426e88dd08ee506227dc60f0c6e22f442044c9a31a1382236c0f91bc110361448d6c816f4b1c6b680ed016d0fd66bc80a101d232841d58def0dda1834898884511c218ca1cbcd93190203dc6f0432f87e6112c2f7832f111603dc1d380e911d637840508ca1072e35e21eacdef0b7e35e2184c309045a20e445e80e9075f43946508def07571c1465643a7806639d41dc4397883e0a446f3837d1bdd0d568238ca083a303cc626412b852237ba082c1d1074e14ec1fa83b311620164082812a816335340e7830901610d2e6408d930026167c07b84e11bc109766c980130b3e13640b581cb81d232820b5c03f00be462c125809682bf1864125864e825f188464040b785123282058c2151bce46a46b640279bc237b438e8449004d00be300907e804f057c6eb4013816200bc517816b1902009c56a803b019a004c1348d0d06f610342ba402782d6320405b8d93005e28bc49e8a65127e02c462680ed194202ac70580cd1bae00340138043008a33646a6822b039e286c41a8815025e297c324826304a609f435281bd841a1a64729412f80fa0ecc4db8a75025e151428482c9190e4dc20b5c0b70dc6364c01781bd1bc228bc53280b1017603cc05f80e9189a3434650805f02d60fcc2258413083e37b41318dd71bce1c146bc827b0bd237bc8988f9d0c1a21146e088e1046e18da0b5cd93005e299405f80b70dc606f46f08a2f016213ec26c870f0e0a11dc6f38def04c635e489892db1c4502de1cb802f805e0344640846d00e2364c0de80e91bc2343465085ad0b56017c0b584d5099a02dc0bb854f145628a45138055145902de04a906f1c76375ca1b8a2c805f11b46c980b1037a378401784d5016e320456a91e527f502de6c981bd1bc200bc26a846d016202ec0748d0d194216ac131827b007e140c831402f9b2606f46f0846d01620d1c0e58413083e375c6f380b719022b5401d8ca1019a004c04e82691a1a35e412e88451066188c7bf8d6d005e09e46a6822d039d00be6f38d9304fa00bc7ce823d1b8208dc50e40b788da364c0de8de10396104c6eb841f1bce17a4264801907e602c41a38bef017603a422b8d0d194216ac02f82631af20a0413d80a104ba180c01f8f9d108a068c6e088e10cce08dc872877f016e37ba0e5cd93037a378423680b117de0d54640803b27f603341348d0d07aa16ac1d781cb1bae380c631877f06960aac5338a61076629da1aac35508ee364c0de8de108da02c405d80e91942017c1d58def04c635e413d80a1226200fc4248097117e092c6f386ed1c4511b66c98c4d08da0344304c0f3190111b66268d930c9632042368609189a192c640846d07e6364c0588bef037a))) (q (q (ReplayFast.packedGroup 6 0x33a050c277151e0a341268104813b0c1c6e7403380060274013803f0026119c640845f1bae00cc2318d93088a02c46f78705016e379c2f481cb1af2028406283a710060fcc31183331ada3dfc650848920c6140c26f41cb816237bc001801308ce32041988d928163000c04e8603004e00fc00984671902117c6eb80331b2611140588d7904ea07f41238105051a072a058c0a105da031204ec0030026119c640845f1bae009c6c9809d016237bc001801308ce320422f8dd70066364c22280e9018a3284050837c8163000c00984671a9a320422f8dd70066009c6c98445016220bc41b883b100a03a40628ca1000a02846bc82891ada08547c540039b260c546f0800304df03dc6404003862a37846f682d51bce17946c986f300261114001826f1ada088430780f106190df61488d7884df09bc6f6405b97ea3282001cded1bde195c18a848f05aa1c746f08d931bce1bcc0138003007e075c009844500b60df4055805f11ca009445d83971ada08841d284a702dd0e5e02f803f17de08f404b924306ab152c197c15324c90c566f682d51bce17946c986f30006009c0098445006e32041978def062a35b4110860f006235e4198c29103950cbe6f68013004e000c16a803719020cbc6c98de70de6111432b860d06fa23943fb883b1cee22ec42883331ada08847bf937f0d820ab46508d7906d20cc2199c03f00c608f404b432f804e364c1978332806f37b46f3844508c200dc2f28d930de6111418a8d6d0442183c0188d7904e60d2c1238a8e869709cc1478104862b018c11e91b0806f375c6f68de71b2637bc01b8d6d044218342f286f306fa3a144744037807e37b46c98063047a025c04983f30bca05bc1be823711d23704739817b006d0b5600180270026092c16a83150c3202dc74c846e862b0b5400180270496004c18a871908de106432943159b260b5464080270006092c01f841f03960c3e02f809685ab009c00191b3049617f46f68d93002611141398d790cb646a46b6830f016e378437a82d5043a37044a292531a3a37c478e8cd91c5217b44a886851bae23a4739885285ab37b46c9802700060c3c05b8de10dea00fc1258a1d01e21b546508d0d1432490c25582d4816f107c05b430f9b26000c01391b304e6092c8d48d6d1bda37bc374830f0e32287402d821d00be153c6e0430f804e46ac2df430d99420a440afcd790063196c80a8840800737b46c980311bc21bd40098d4d0be211140af8d6d042a0c246f780f119420a446bc865b0d0a23944748e77106646940018bd2861308542f886e711ca23a441d88331f1600045e9415f9bda364c0188de10dea35342f88013088a057c137c297051632846bc865b1cd244da0afcded1b2600c46f086f50e32016c144827d1461016e6f78de10026328497e847914dd00c66f68d931a9a004c222805b190200c46b682011bce1bcc1168db30cae196c6f7828b1af100c60188d930be2004c222821517a620bc41c8e770fee42840af4201a352009a0afc0e91a820f5202dcded1b2635342f88027002611142308dd7007201646f386f3045a2f4c41c87f7117a3d5a02ccd4d007237b46c985f117da2fc431580bf1ada08545e98be31b2e20bc41c853710761fdc6a08def02be35e413e8a8f00b6093402c8dc082bf12640388bed17e20a446508fcf00b61854202888f11620c541478dce817f018c12285be804f009c6268d93017e11b2097ce39052a080205fc013014f119c3044027989a364c3048d93189a11b46f68027189a029c6c98045017d04166c9826f073a2b6a05fc0ed217a3282053c01308c2375c2f78027189a364c22282731af2196c0538de70de63a0c36440a7804e004c6c98c4d008237bc23286190e12009c2fe8c4d03ae364c5f780ed1a1a328424481b9036219ac10040598cb617bc4178837107239dc44587f7234a230c1de8687061e0c3405380a90b021dc492b404188c2375c2f784451a822394474883b1cee39cc96386c91ada379c11f91bb04e635e489b90711941009e6268d930026009c3048d931a9a08ac222846708d237841088dd6804f31346c986091b2631342368013088a364c6f68d4d0be23134015822b17a620e43fb8d411bde20dc44584611bae318427980270caa35346c98c4d04562a3c0158bd3105e39dc14882971af2093c32d814f04be2b6c14c8ef8804f004c2228d931bda35342f8802b04562f4c41c87f71a8237bc13e82910ca9004e6c9855f0612379c0978041007e009c3018d9300262fb45f884991aa2375c2f4815f190200cc05f83f3020a16ac0fe8def042608f412386ed0c1a18dc6b68dc111ba237c41d88851f16016c1dd8059061e14d49708aa0820b02fc1f9812f008235446eb802702be32041848de70bd2364c009859f04ea0fd205fc0130b3e13640978041007e009c301834b03fa08f46b6815f190235446eb83091bce364c5f78bed17e203a46868ca1090e418c0ae818102ee05c466c85310eba00cc5138a290d5a02fc08288c48697004c2cf84e1004e01040af8c8104ea35e405083091bce004c2cf86e30e0a37bc8988849117e388c23b84d8861301040978027236609e41cb8027025e004c2cf85f4813b200c41980b08083364c2af8d4d1b2604bc01380130b3e0274640804107e6107c6f385eb061101066a68013025e) (ReplayFast.packedGroup 6 0x1bcc15282cd00b63132002cd791b2600046b68ded0162001437186e90dea37bc6f082b51bae027465080ab0912413424d9163029d02766bc821300522354626882f0496100a002c65b0006001c10982ad0842213c425884d194220cc3118e77113a2fd40558261189a00145e882091a9a16f4022844501a5000600180071ada37b405882130002379c6c986f302d632040748adb19420a14140812b048e370468681b9013904ae0748ca10006001c62682d5025505ae0008de71bda364c3798d6d0162084c177821902d61c746f0822304e637b46c986f30bca183c6bc865b006212bc27d421985de0004058821904a10bbe0008de71bda364c37985e51ada02c41098c4d00a637ea152cded1b261bcc0018007091d00a60768d928003000c00380b11b2600046408adb050a092c0e840019b26000c6b68ded0162084c00086e30dd21bd46f78de10c320ad46eb85ef054a092c1248c4d1cba3704029802d07e603b46508291195a35e4222865b0772220c445888d1cee23ac3ff825f0d0e00a41838304854b0ad46eb8d930006001c0588adb04fa0a446508d0d01da073462683970549000600180071ada00045b3824b189a084c6c98003000e37b422382ee800337b46b68d930842328400180070426353456d827d0892313456a8445052237bc0008309056a3782224c003000e111c0954421842610846a6824b01da3132210c003000e17c4156884f109a20cc311889d1c92073c7e78c4d1bae16f4222868e87ab091c95e43a38cae128a182c3051b3909ce05782730c810cc63e093271ef50b3e1f38d8882df1de47d0410798d62da2058cded1ada364c0838de704420b3c198803f151e02c4640828101d23284148830f1bde0fcc225816e8163364c6f38221151e37b437982cf066217940b582731bc235e4058865b07e613ea198cd93044237b43798003000e353454782850c420ab41f9884f23fa188c7bf8ca0859f364c626822100a637b437982ce820f35b40838330872f111402c40b1a3fa02c2198cded1b26000c1988bef000e194c1f983a3189a493c20c84211bc2375c37a84490b5a2a9455a8d4d20aa0e5c92843a39bda364c0018331151e001c1d183d51bde111e37482d48747364c6f68d4d04fa2f44417883b258e03b43054331842a087c10e8d4d189a37042fe894524a633646f88653083210846eb85090b05057e0308e18820f1b8c6c981071bce1c7438a822102be0e8c0b58c81151e0cc4140416b806e05aa1d1cd930442000c0038a8f04fa0a4465082cd9cfa3dfa0afc6e3020e379c38e860f1b2608841d18c4d0c12364c6f382211bda1794307871d0dc6057c1f984d10c6e0c8c45e82cd1af1057e0228d931bce08846f685e50c1e03b465090bd099209cc222815e874731346f685e51b2635341a48a8f10720a1407688bd194218dc9cb8f10820f364c0018007020e111c62685030e1237840788ca10e12378430c8e991bae153c9ae803f0006490c23b8337074606e41ce454f951e37b46a682850b5a0fcc8fe45039b262a3c3718003000e1c646f7841f1d12328418791fd007e0a12223c6e305aa0bbe6f7870908d9041e6c98ded0006085410f821d088e35346268dc105920bbc171803f0bfa251466c8dad1be2041c2f6850318de378474c86511bae108422484f70a1222240ae80e28a072fbc20f865109733474443861c891f39f446744878aca513a1fac20107ea34aa23bc007154d048e09189d288c71594856444d82aa070a219caa5000e2872111cb61000e29fa10cc25d1a19085e10b942d1ab5085e10b8219044634e210bcc21042e30f2166c65b10810b2e1658d33059a32d2165c2cb05ae330a1fcc5411d950fd610c8c3487cf03bc64943ab8bae29c218ac3ab06290f562fe883e877b0c5c0e143bb9ce6345a1d7c65b0bca13ea1d5c0f901e631ea1d3cc8f192e0b4464440a1814231140788c0686af0d5c39582c6874b00fc8de439780c2221c049817107450df60e383e6866735ac6b084f719710c565fe80f718890c3607c8d0285db39dc9bf42d59cfa4b1a13ac063007612e2137c26f184208e46a2426f845a08ac62342019c3e08ac10a8c2a8003031447288e9107620cc0e78bd31ac200047c541fd9cda03120e5c60d0c263592097c17f1a0d04162f88db117a103162f88d40814303e40768c9a8067106423740278c1a3134222846708d237846eb8f110dd617a47c886c8802746a462640039b2600cc6f080c51bce02840018027002609bc6c986f7088a11a42218dd7042608f42f483f91ada033e307863711ba237c41d8885041200041dc40c5819e02866a68d930142379c11680331bc2000c0098445018902866a68d930026009c00180a1006637841378d93020a35b410a87010c3211142348dd717c60fcc93a41058e0218642fb866303b209147468297025d02860198de11b2637bc3778003004e004c05080cf1bce04146bc865f04de11a42218dd7042608f41fc85e909f635b2082c0331bde0284067871b000637846c986ef04ea28c2067c0331bc2000c0138d93236609e413740a1806637840018d93002611146a680a11bce08b4062c0f7190211a46fc8dd6814335340198de11b260284058c0f1194102860198de11b2637bc0018027002611141008d6d042a03dc64084690142375c6bc8be307e6)) (q (ReplayFast.packedGroup 6 0x185a091c4f3000e0484091434b89ea22649f7431d8242036a18ac00714d10c160038a6285df038c53c42db9512001c5b5420189c6080216ac51f16a90b3e8379038854b001c53c4279969e2d2c27c8b5a80cb019420a40618a8238ec04a806100ca395a13bc5390242058a137c291228d092689e842c848f04848b98fac848b001c5444243895a4dba03bc827105a22ac48a891900ed031e21f80c7076908ce2bf942684474c6451d42018b3a1d7c82d8edc82d703c407b8bf281eb03d462c40db81c60c0a069c4b314d103462538a708027004c24a4029969612cc5a740279696129c5aa4013892614842b085b4800701ec03f89f0800331340008d93004e00a4001822b047235346f384430e1e0102001c029004e1b8c6c98233189a000c00380010026328414b8def01e603e46408de108ce110c068870f1a9a09dc6f385eb01a635e2014c0270dc6364c6268003000e00041098201044637bc07980f919023784233939701a21c3c6eb827704f2379c2f48d7901a63532013cd93046631340148de70472009c10082971bde1bb456340279b26313423680010466080414b8def1b2631340148de70472000c0798c810156009c9cb816b019a03448478045233a152c2a180db1fe500a61198c4d0c3e00a465092b904860a4c1ce4233814e1b8c6b68c4d0006001c6c9821f04460b546f74223989a029c6c980010e0a11b2053cc4d1b2611b410080a7189908661b1813e814f364c00080a701ca1372100c013194107de07284d883a7148c6e3416b88ce1382095c06324c9041e5b380bf800e2a12058cb63000e2a0204ec0b1013a02fa058c0b118b502fe64980eb1b1102c663880f118f5027607b80e91935010618a8c3518e203d46c4403787ea08046aa401380523132000c001002600dc6c98289194203a41398c80806f004c000828b008200dc6a68ded1b26004c0008def0dd2084c6c98003000e0a1c156839d109e09044198bd11899010600980010516000c0038ded1b262b6c00980011bde1ba40208003000e0a2414382631b9e2c941b58106808337b46c98def0dd200dc1098d4d0006001c0008715048a31344218bd0806f35346f68d93002600041458def0dd200dc54782850176010455f80030afa364c54785f1051637bc32b86e9000e2fb45f882ad0d06098c427884d152e20cc44e81990ee2443482f938b1a82208c91d81f68083364c1458040806f00dc6a6405b883e0262020c7150e320a2405f8040806f02c46c940139bda000401b80131b261bd437986e91bc2379c6f780b7052e010632a8c4c802700dc00180071bda00046a68d9304fa1bcc3748adb1bce37bc02d8a8f0456004a01bc001013a00dc020823d04760862020c037042602746f68d790006001c0008d4d0be2364c06980411bdd016e121805a81a70ab4427884b106639dc2e240418082090402dc2950739010662680290c9500de6bc8003000e37b400080d31b2601041408037052e328489b812b1cee379c42582ad046e08e46e08c4d00b6343201bcded1af2034c6c980370cb6074c001800717da37bc0958de70bca18340b58abf12921a0c156884f1096213447088d71176146c44e86370eda388c0cc8d410a764e420b5cd9317de000411b82391b8231340b5817580c605d47b7416b874a0002095c00101a600dc30f864c808339bc5478dd7025646ec8dc8de70b8608e41db40379b26034c04e8d790006001c6f6800102d60a040208297194244dc73b884b055a03c40768de1189a1c2401b404185021c5438c8041017e08661ce8c4d052600a4650416b9bda196c7378dd70bde05ac14b8ca1226e1fb44248c810fee1a1422280d082d739bc6eb8ded0e2a46ec095c7ed1901034e0008d4d1b2609f454780b1845608b4069409d800202c404e823f047a31340148ca1052e37b46f385e51b26084c00180071bde18347f482ac816335e400180071bda000404e8d9315b60a040588297194244dc73b884b055a03b40788c4d1bc202dc01bc03705b502c600180070002027456d8281016237046c98bef1a1a073412e81730306313431480ed25723282020cdef0502364c6f68bef0e2a1c6413a8c4d235a010453d40b18006001c6c9800101622a9411b823501a7004c6f340b19bde01146c98ded00021c5438c80bf189a010418e409d8006001c13e8ada80b705fc879405984de34ac61a82331b1500c605082cf1869001611f841f007e4882000c0b10426000c6f68d6d000e00046c980050062320402d8de70de60b34650805907aa04aa02dcd931902084c0748ca100b2092495e40599bda364c6408003000e35346bb8291106237bc42686e9055900c66c98d6d1bda084c0188de70de6016465082731bce35b41098d4d04a6094401d833b0c420fcc83140598006001c1664031815e364c6f680310dd21bd46f78de10522328402c8249069501666c982b51bae03b46268f7300b100c66c98213084232842248c4d049a4af2002cd930006001c6f680b1042635e432d80051902333474e8e771a9a03cc4258c4d055a092c00f40059af2364c00180071ada37b40588213000a379c30785e50de60a941668031189a260c6504005800a09f46b68d930002000c0038ded0162084c1258249189a0e74014844719420a646f740059b26000c0038d6d1bda02c410980051bce) (q (ReplayFast.packedGroup 6 0x266c5d2814d0232402c80886690512093c128807127aa058c080831c82332cfc0cc853d017623dc9fa9405022e044c5bf91f722be370a07fc37903f6282a07ec1e906f2096435a80fd1c4231a415191f704ca082c7cf92b5004a402c01e86750dfd03f60f480d701fa03fc05d807120220a2412740c198ae232479a8a0b014f5094564402b811e007c77d801f011e0304053802b06f20cd42be84c12656231c75b890b03e207a429e88c91e6a167c4b1814d0232058c08b8121060247dc089872f0e9e1d1c7108b9701ca458c3c78ddc823315f404784c12656231c75b890b014e07c44b38963003e03041bc833503d214f446588f90c7607ec2cf807100fa467412790db165618ac30f86471e460464089818f0d6a077e14593d90df1063e2a181e90f9214ac7bd8267202209f415080ab0d2603947cf916326f90466279818f238a3a5472c88b309fa1ca4881402b86f215f4260932b118e3adc48581f103d2084c468880d0f52001c01540a78182130499588c71d6e023c00f80a7063e3bec0d687fd0afa2a64886814d01e63812053c0c109824cac4648f35011e007c0538efb0a390306260932b118e242c75b808f003e15f408c81f10181040607082891f3e290412791f7001a418a015c2c91b0e34ac1b688711066077c7ac802b020107c688687710f2602ec81f4167833244343b8879302ce0d4a08cc119138e06b615487fc8233023c00f80a701833bec4f140a789824cac463890b1d6e2314433808f0afa06648868ed71fb21dc43c980bb022e4312047c01f014e273c62b88c91e6a0de40038ad912aa25640cf87b727ae023c15c82bb035a0954a128399151e1b7427c826d0bc207c43a78301027a1e72053cc571192224c463890b1d6e231400f84c106f207ec2be8af9022a1dc48868ed70f2602ec06080bd0cea19dc4e78313023214f42cc857d04c2167c4a98ae104fe164456f930100fa0ec408784010a2e0f843fa83b6811f2f2413793d6803f167c257801f07b233b44628ee1011e4e8c59e8feb1789023e2cf83d919da232479a88c51dc212bc053801f0a7a0dd42cc9425158e0cd42788b3d033e023c3af8bc4811f1dfc1ae82bb057213e40a688c91e6a231c31d88c5132e023c5be83f71e922ecc08b90371f36408422d85b689e33fac57b44af803e167c1ec87df06ea1e6c246cced11923cd4a128ac6803f167c00f83d919da029c4638eb7091a4e8c28c84c10a7a15f45a084f1095e0cd49268111239114662cf848d003e4e8c1ec8ced118a3b84053854f066a07a49268d35022e171c2e785db124a3fac7218b2e891b123457d44f1a61a2b2a246c59f07b233b44648f35118a3b84450801f06ea001c2788335073614640cf82550b2613ac3bf835d05760ae427c8959029a023c56f8f49091a045c5728f950b6d146667688c51dc23fac56c44f18b3e0f64234cced11923cd428d401f8b3e007a1dbc589076d05d619d8174859b08841664275848209d20a2c21b0c41021e0a2808687f3162c1fc43a5847a0e92017c469005d0d362ef834c8947128484840878582021a1f8c4f107e10c9e5fb8c6c83ff0b240ff425b800e0c9a053c72f0e9a128a047d2c10efe4374047825a803f0f6400f80a706ea1462053c37507b233b44648f350fbe1e6c28d401f89820f641ba855f0fbe1e6c5a08bc70a7a216c0538de11b26493c00f455f87b20dd43ef879b0a9f33b44648f351fe21476a128a988a375094547451984c6229c94487df073a144e18f82e705ca0b8c0a6900f04f609f44f680808a07039400c90a689fb07cc180804304f513e63c490d087b30f6450444c993e612f425589ef1db227da1ecc3d9139e28349d184c10afa1322272c0d701ca090c4fc43d986ea1f7c3cd84e5139e098c4539289073a0b9c17282e304f609f44f6808107b21b6c15489c689cb15f42608a0d099342d44f144af83d20cd41a3819923ee045c47b8f4301762e54353900a84b31bf437d862b0cea09648df82848947215404043cf82aa393c0988137214e0f3a037c1550a4614ac0f390a700de503a24dc53508950fde2718121065a22c41fb8162891f14f42254477a0022ea2236cff1167d119e6968e45166212ac7f38b3488973b8c7f544498daa1a02059c1550166400a223c007148d028e0e280a282a314d42bd85a31192231427187710b324c9442d87370e621fc43b08150888712bc574443fa8962d3a21ace790a1110b65198ff1139d100e29a812105fb4d8494c420593d21a845aa40a382aa3db204fc11702763b5c5ad8eb7238101d629a8b4680bb1dc40cc857b15b616644b9897112de25b41c083d50eb22d542e185c70bc6144c62b8b4f118a231c46488cb08060c2c4338eb712162d6c8868ed7034e1e4c77884e30a6a10b405d80a3022e046c33b872f0e620bf40a88aa70a3a14643b088b9201a027c102807500b90ea62bd8eba86a3207c985431380d6066449c4261875213941db415190ce21cc21a8151108a09841a9835106264b74407442d89c6160444a44038276100a0e9c6d306ee22bc3e986d31f7a0ddc78087590ac6074a210c37719b61b4c45744038b224a9a1fac4fd01010f960038b4e87ab0e0436f80e510dd0c9e1938a1e87730f9444c43b78ee206644394397872e185c03f89b0846714dc11943b58eee4c5a1cbc15d00f6) (ReplayFast.packedGroup 6 0x2b4a09ac04d0a7a33b44648f351e9604d400f8b1e826b013467688c91e6a14f47a581350232007c590834d033e0dd40268ced118a3b847c0801f0ed605343af87ab0d6a22bc56986a504c648bc1ac854d04060abc00d800d06360b8410690271ca504d60268ced11923cd429e8f4b0b3e1f7c1ba801f210e0e7208cc04d19da232479a853d1e96007c590804d003e15f429e844b160102e6134854c8107100c580404d803e013401080b9033e3c92026c0b906e201340cf8856809b28340418a0b01720dc40cf801f0afa167c3b5895d010224b44988119139e1a9413185630f0e153483e804d1d4e388494c83a90a86035c07288c5118e1ccc4f889f91142242c2418c94823302e41b8819f003e273c62b8263118a15342728e208173278c00f80b900423ef405c91e114160664041857d0ee228241588c57139e23144638867163102e64f180b90105043e0938c7c81832c0427f8b0a8107007c4ec405b803e08ba015d3a315b5007e02d80c12746016c0608efb005633b44648f350a7a030402d801f0b3e001c0e6810f06f6020c1a685c90d4a098c8fa92c10a4a051c0ad82490d2e1e1c07281f30a2a23fc346827b041a187c0db8e0b26d6069426c8c45182e05a46078237153d043e2cf801f039a1f9468640c1803e001c0608b2681ff0bfc94182fa8183016c00f8199018200ac07f877919da231c44b853d000e25bc4b9810f01c61d347cd851105d619d45b38b4f09824264061811708f6114a087cced118e3adc42a81210e5e3d0c17583e481ff007c015805b05b633b4463890b118a219c29e81990afa1dc487f82fd1fb202ec3c981170e5e19d480583432125030600f802b000e3fc45b6405b800e007c56d402b8c5a007e00f802b00b60cd405383751f2e0304505810101fe2f1a080c375016b1e6c1a683351ae602d207fc33506ea3e5c23640fd9c4247da060c05b003e00ac19a83751f2e2be202dc01f0b3e016c1ba834d01821f6482786950d3a474460e874505e60bc417391352266404c0ed82670f8630044088e5b0e32187c98381f70545030600f805b069a0dd4015857d0202030407f839d063e05340b280fd159a2534557804f0c8627f207ece451a5a126425580fd07aa10845c540fd88ee2e0a060c57d01fa15f406041018056282a07fc7d319da052c566405b8056007c003837500b62be454787d91f7e0e7c4e882551a5a3484571405b803e00ac0038af90fb20e7c12a8f6900b503f65648e45093212ac1c68ba481833fc42338a9a814f0de48f5405b885a2b62015c01f00560dc4960834d014e0cd49dc805b016b1a948b481bd2561016e00f802b21da2bec01580a7003e0dc40cf83350736273c67688d1101a232479a88c71216225c4628ee109f20d34960857d0ed605343af87ab0d6a016c05a8ae1096e030c06087470e9e1784106863f20ae095a060cae101860d3406090010c92150c5728e3f0762142478a83ed026a04f42b181ba81832b8456f807d22ca3d2406b811720820c042928434816b13ac1a692c1033e3f9c2c88ae5016a1cbc3a7878d0cea1d1c39e8bfb041a18fc9168256816b164478c8adf00fa3d2408781172439029e060802b014e4e341b8928904c6007c8768ced11923cd428980b5284a2b2a05ac0c119da232479a88c5114214f401580a7271a0ae4352878704c6007c1b892c10f16439c1cd80b501ba0acc91782a10c4e01b406b869701ca06d49858e9115762adc0658aac81bb1c0c9408c00816b1d7c05a40c18056029c3528787271a0dc49448263003e4b0406082e705ca0b8c13e827b0cea1a7c34c80bb13da27d4600808123ae0a8407289f8818300ac00f837121da28343af878b014e4e3415c914f0afa0e6c05a80c1267623644fa946513e103063af89c70d4a1da413188c511a23b8440687ab0d6a0acc91782a10c4e01b406b8697036a3a444fa89f10006459205ad38d05721a943b4826306e24b040408e11118a3b843d586b505660a8475184fd0a05029e23489ce80b7001c12a402b803e0b242cf8375069a00ac3e98fbd25da1b4c78186110f021e0c457876525720a7405a868d1c0e1c6402d80008057007c37180c1005614f45a0929911923cd428e83352532231c4858eb7014e2b62015c53d19da232479a90ff00560c7c3fe80f3029a05a2060c9e301820c7c79e813e8183007c0cc857d289627d44e78fe713f212ac99588c5118e219c62a40a783d215f47598c950e5e19d418089012015023e25b919a805714f42be81990ee2354c9928ced05fa43fc39788c5118e045c05e82fb10ce242c15787930d660d4a00fc08f003e0de40fd802b1785023e015801f011e3bec57a408f811e00ac2be8ced014e231c75b890b167a07c457a40a7811e00ac246408f8056007c2be89e1125613243b8932b118a231c4e688671d6e242c76b910d03e23f643c98167022e02ec3978675055e0a141408f21202607cc0fa918f0a062e5c672402b803e0de40fd808f0056029c77d80c0814f130416480df14163a844648f35014d0306015808f003e0de40fd80c103d2037471081ef23ee045c07f853d18ae232c47c88d1101a232479a84c106f207ec4ce8b3f029a03f40cc816301e623da06ec0e50032037406b801f011e00ac1bc81fb018203fc29e81e918ae234440688c91e6a231c75b84c1000e))))) (q (q (q (ReplayFast.packedGroup 6 0x12403a808f05b6007c9f186a100321c7c06b8545009205742be8007040a12ac32c86bb011a2c1c041808722be2d3a046c57d003e05740248007040a12ac2d388c7112e1a8400c8155240a15641608b4f018610c456d87ef08a901d62cf80490fc6023c16d801f00ea152c350801927c6038406b837b009205540ae857d000e2d6c10285351c2244142558d5d21c223144638b0716ce1ad44508897240a0f3c2ac808d017a2d3c06184a315b646b491740bd89a2378203ac04905b615f4024800700ea169446288a1003e4f8c06b815d16b62d2c10291050196090c5838b4f16ce481434b8ada811f0174024812c810f15f43c840838afa001c04f85a7118a231c450890b192a3acc39787330a123c741d88723169a25a44b5848316850176024800712de023c00f808300ba06640248007017a021c21f40bd811e020c0cc8049000e512c16d827f169d023e02e80490afa001c0478b5b0a6a112c7fc8b6c811f020c02e86e3033201242be8599000e023c4b6897116b60b6c2718e112896046446288c7169e046c0928eb7121607e4886876f16aa02f42558150811f01242be800716b6126c5b640838092001c4b7812700ba0664024801f0afa001c047854512e62d2c583808317c20ac401088c5118e512c56d88671d6e2d3c785869f022e043c78e83e30f961b347d9836309da0cc2093c08f0092007c2a28fe50276043e0038b4b05b614ec3b88d5307521dcc5a7408f811e0124003819916b6081c5a7408f8092001c03a844500d6023c02e92e3088a3f9c0cc857d0b4a231c75b8007009201740d3890b118a138c3718599013e25b44b882db16aa0bf41db876f023610dc0a8405b80b6061a04fc4bd1689023e02480838afa001c5a582b716d901760cc83470092007c0aa857d0b3e001c4b7897316ce315c2608adb118e3adc485812700ba2c1c0878f0b28962d6c08b8b4f09d6151478e859122be1cbc2828fd907920b6c92f86a70e864d641588da71b4a368c37284df0dae36a202ec1270092001c5b38c57118e3adc56d84c10332007c02e81170276027c7a1813480bb007c041854b024e01240038b6718ae234440688c7112e2b6c4b9896f02aa15f42cf8e4f154e0aa402e813d0a5625f45aa814b169e137406192871e1e023a0a5c7650ec61a443bc8fa105d61eec261413d8b3e007c024800712de25cc093808302aa393c02e877916ce2a9c1548c57119623e456d84c107021f1c35a92730df60bac33a8b4f1fea41ac60c405d800e01245b3801f024e167c3f4805d05b5020e093800700922d9c56d84c10332007c5a5853b0106045c09d809f213204d65ad82db169e392c3bc855a810701240038b4b024e2d9c62b88c70c7623144508adb068e007c2cf81351fca1de4041833903d22f7c17b91f70e5e1d2c97a819b04f216547ca857316aa10bc21e848b1cc61ad440940838092001c5a58b6701062a9a09ac1270092001c5b384c1003e167c3f48de112fa137a093c049000e2d9c260857d216a2db2041c2a918ae234440688c911261304024857d000e14ec318807f010617cc7a884050d6a2d3c5aa83db2211026e9038503281e070c2b5809a823315f40d48ecf120d020e2d084bb0c6234c2024c083003e07140aa804906f21af42b291e123d22cfc4b1896702322c0455e8161010104660e290c68107007c0e2815500920de40e08083066e256c35e856f033615942778eee8093012400f88e7003e47a40938119038a055459f89631602259c55e80810182141ca2f4127803e046402481c502aa15f41a6844928be1594093810f0102486c06091591341049e59090232169046600f81c5066e41ea060c375049101261ba801f038a012419d839a80930dd400f8083066e01240e2913d02aa070483a856b02ea47a415f859f018203942ec8ab90a06023426f8cfb19d20c4468740c1803e020c19b8049038a44f40aa8eaf0382017c06090750ad605d49c4404986ea007c8f48083066e071489e82bf20ea15c42b7856b0aca055475781c101ca038400c85d9004a486c04080491572046455c80190b3e049c26f84dd0a962f3c1e1842907d6045c021852b11ea11cc3978a8f0e5a0c2a093ccf3061a311208cc653179a186c8958bcf0086135a024c01f038a055483a81c101ca176400c913d1d5e03840128083023215ac2cf8135024e01140248227064e2f3c07980f709be311209ac5710ad6159467188d30fbe194c5e6861b080e152c895861d122e3a3c3d241278ca6152c9284119803e41d42b58565038a05540e0913d066e167c0ec829700ce140c07293bd24ca486c2a5817d01022dd426f8cab1a32346c6798c45024e1bb411c8a90818300fc9544083803e071483d405b8316152c04b800d007e47da026c1dd0b96075c2ee875105f1007e00f804d1c1e016c65e8007009a27a202dc05b009b01349e3801f02320084041819f222e2b4a041c04d278e007c08c80211f7a013400f811923c22b4c58e808319da231c75b80c116064fb458640c18a7a0302041cced0afa020c08b813c810747841bc80830102164467688c712162c0458f8fd90e5e142c1e490ff0176008409a87c91d6e2314433857d02ce0abc7908457172d04f64638eb70352066458041358a461d8c753408381062c7a08cc04d0a7a33b44648f351e96046409a93a3003e) (ReplayFast.packedGroup 6 0x291c4dd915100f1000e001800b000200bc025807b010e02340a783350b26444406a408d805e00040058003009601ec04387d90d3a1e7c397814d02ba0c7c1a08fd70e9a0202043c087066a037c59d885f1d6a2f02043c14d063e2b0c54a8247010204fc4a3836b03a62b1203dc01f009501e64328a8a8097004406f83350006002c0178a4710ca3ad454540118002287a001c00b0002000c00f8011029e0cd419d892903a60352008c003003e27140e283370f7a0352005c07901be0cd4025800b063e01ec65e801080f7012c03c800b01be00bc523886526d901e6000802f00f2023c56040798096002c000802f1422286c50e8e09118a3b848f08feb1445012e000804b066a0cdc4e3404b805e00040058003011e004606a87cf07263432005c001005e004400f800b066a2b02005c01f00160c7c02580df00e7047c0a6898d13222cec5df8cc1033216243b88ed71f460e1c41188270a1e143403c807310ce042c42c83b706a6385c16f80a90e723dc2025c01f158100460008011066a287a008c31f005e00040058011148e01740a7814d15122a04542857b02ca4c9427f8a630e5e007678c8a68802305745078a111442286c50e87710a7a382499284ff115a23243978a1701023cd478c86172069002e001800b003e2812005c01f06762b02001c9bb0676287a000c2130002002c00e87db00220004005801d000601ec3ed858f0095000e3ed858f066e084c50482a903921b64846910f27023ce44f88003010d012e0e4910f1e72306a008c69d190a3f34007808d0c0a1a548e8877b1e72012c178801112be204430f806c810f18c461c401d803a002c19b8001005e0c7c08d813d01b2008e03d80871fd614cc011891d0b261d3479a881d1e3504f619b808f1409046e0178001003a47840478bc0803b002c19b8001005e00743ec869d0d2a4744178874d0e8a44cc040802320861c6424c89bb26163cd44648aa11501007619b91e1003a2a2c4dd808700bb14f4540401d948629144d6853d284a3cdc981400b8002084c00591950681002e00e800b0236017406a411b805e03660478b3a811b3f3434e854128a60fe40a4403d803e035200ec21306820714000800b073e46543ec839502aa44f483a914b0aca035c07080e500321764a07921b01020364540400ba3c20006005808d000200bc18f803d066e2cfc0cc801d1416053408d8bc3039206bc72080811c8e2e4a08dc337141601ec0a681990552072419b8a0b063e06bc60780811e72391c77e8b92803b00bc000801d00162cfc3ee839507322f1c08d8bc2810f05447f5403d8002023400e8134801700040f6808d00160664000801d026a0cdc2c487dd072a00f479e8a090552361a01ec39900021f7419b808d04260c7c03d83871822048479c93870102151c77e858b08e2252c6a88086801700040f6802f0002023400e81350fba0e541cc813d00f6259c4b18b3d04920aa40058c0f010200f40908ca4827b00bc046801d000204d419b89e2801707cc00585410b1606fc04341358b3e035200ed1510001003e00e800f03ae076c22b80cd0d3e09f2046c001026a000404681ec82370dac1548cf0811b00bc523811b00021f541ca8d8706d62a2a000c001011a04f20a8ca7d123904f6017831f167604b45e0408d82a20cdc000813d0119054600080211f7a0232000c02f003e000419b812502a2056c54689bd1fd640eca12415b805e007c0008151066e04942bd812706d61d7c7af89ba82a300bc0008337003e046409ec37704261f4c7de86d31e0215c43c088af0a5e1d940e1834d009e038495c868d03ea01b47e88284827726ac2478a3c825b0dac09f4127937e14f48919424824b26b4524853d284a3cdc94c40018002084c18f8341003e049410c8a3b151647ec0c99074824b007c523400184260d04092839902fe0002092c01f00423ef4677811b85522a1208cca890af604644dd40d994e22a146ae8a8a80db049408d9373032900be9d1802e80974d148c8402f805e04d4131836f06b20364171827b009600bc6b98127057609f403680ab057204b4331850301ca2d7c2e686e0826b1f740f6412d84c60acc91785cd16be083a06cd1e901b101b6150806d0d323002036c2a105361894331806d23621b8420a8a7a824f454401741258236309c10a8c30823730ec9b98d2e8173117c874401b803602e2017c12502360dc413183590d4a1e1c924819f258247a40258341005e0b8c15c808104f6264c5608a050f86048403d8a7b1fa230241cc8c0c824b046c540410f829a1d7c087411b803e47a4025831f068200bc04089bb0ff2287a08cd30d1509043e18d86350f5503660258340817b2b0400f8a1e811b06b45de404b829e0cd419d808d0a82162c68f80bd0efe012a05ec08d1a3e053c19d8335017902369d18371033e023419d8335029e0c7c4dd8a81029a098c352916b20fa1e1c7538d370a86298a046c01f066a3bec06a404b811a012a05ed17b114d0236131911703420d62025d16d1d0e012a043c3c72111020e1619052805f0dbc131938d25120b9c17282e31e36142c13e827b0a8600ba03fc77f222d005600a8d5e80eb18c47c7401f800e012400f8b0f011d007e0248007003e2db2015c07f01b1007e047801f0092001c015401f811e1ea400f837b2581007e024800716da)) (q (ReplayFast.packedGroup 6 0x3d2035c06b16ad07e61158be2823b065408e815683ef0c545a741f5898212b45a940e79e7e31740738c7282b706e40ad41f382761c5202dc91d10c2016a00ec001020d004600e801083e3229c008400f801e00420f7cb9f002107b68c88010817302e4008414b8296004207fc0ff0021037606e8010818f031c008416f82de00420f5c597002105960b280108293052400841e991fe00420b1c1630021078e352801083bf2d7c00841dd90fe00420abc15700210766a32801083a74a2400841c5a2d200420dfcc85002106f671a8010837738dc00841ad83d600420d4c1f3002103260648010834f099c00841a383d200420d0c69f002106761428010832b1a64008419383ea00420c8c27b0021063e175801083171a9c00840c198521d248e740bf94ee001c5ac40b3a7460042051c85d00b70da488a404d950a013400f8bbc809b2a1405f804d0faa2d9a026c59f01aa01345b381c70fb6016c4cc80c0809b071c2a4878b0fc20cdc051804d06ea02ca00dc1550672079c0c5801b0262140c0ce802482fb04c4012408790760bb200ec0870039030604380c08297021c0a54175810e0f3a037c08700dd02ce04380b282cf021c1de404f810e013a0b2c08712bd058e043830a82c3021c854415b810e48a20abc0870d1905460438e5a829f021c18b4147810e4c1a09fc0871e9d04f604386888277021c9054137810e1df2096c0871ef5049e0438f22824b021c729411f810e1c9a08dc0871ca1046604385e0804b021c012410b918a0406770808881f7098c00840d98592035205ac69d002102a6011800112dd029e13e8010811f158c890408d960e022e0038a3a80b700240aa91e9066e4abc09b805a8113291c7f58a8a810f021c0008972810f001c4a140018002004203fc53b15d101ee140801080f30a0c008404986ca0ac41c5887510fa219c789807b0b4900465198011003e2bc2008ca33000e0044024807900fe2b641f49445000e2b6c68687d50fba2bec0f18af4810314dc0a6812100fa39fa03fc00700f20124a22800715b647a48a88f45139e515c292814702423d24a22853709c6206440d8f7d0c762b9488f929f15c100461f48a33000e2b6c2c5808115b2021c4e7807f06e6511400884e915f62bd43b5851f01ca2b92043c00723d22b6a040c00715b60fa49a48ee11fd601fc9a38afa80ff072456d407b8aa615441a74079a69a2b6a039d37919f216c41ea405d994206e46e7404981022b6c0038a2c805f102420b85308047001c4a04019888e2c9a001c6050a82514a000c02f0392021c02e801900060004039904f00922cec5408bc11fd6035448d8eb70c76008c1958ac100f21cbc3a683f480f307a459d81991326493469a81170b8e173c7a18925171d008e7f5891d10c23cd43af836b15020534000831900463eb41578ac101021d348e440498092291c5458fed150901ce502804913750176001819f00fd00668f08003811e00640018a888033023c00c404b811210aa00ece53034600941ae82bd0321006e04281568033006402580010036007400f81e90b122cec0cc877100ba045c2738ed70e5e208c41682f910ce2454157835328b61e4a02ec771033207a417b8301055e1cbc7ec905f121202ec433944d2021007600c804b01b23bec08087de8033006400d80d5003e006a00cc0211f7a006c00f804b0426007400c8b1b140a0c94039401980420064025401d80421a9200dca81010e006c03d857b1516291c4dd805d0895006e00d801d06de02d4025401b950201ec00e804b0002006c03c81c502aa2a2c2bd8e4d148e0adc5314079948e01e44dd401b833e0dc4007801b04c60d3435284f90a9a1e1c006902708a2178203dc08d003b01ec1ba804b003a1f7c3cd401d80f60dd408580010fbe0e8405481c5003a2a0c2ae8a4280f72a04000804b02160dd4045807b038a029c523877111a220344648f35118e242c2bd81e9137601740a6894112862a1426081190e5e1e3433a867d04fa402c53480bb01f647dc9c98117203e436a07dce2101ae0a2486f80fa8233232c47c88c91e6a07a41ba800106020be469a81170f021ca40b187c900e21ad48ce824f0c56077a087c30102220be2045c04b0216008400c8a81003b029c46388c912163cd452389bb00ba28ec2bd8f83206a3bc4040807d150a1cbc5319143003900661ba8001038a452c0aa897d227a0384726801924ba503c059808b03d6148c817824e8217036413193d70fbd012e01781c90096042c0248ac08217012c50f40df89a2261206cc00121cd01e60ae857b00f204ea054c1c51375012e047804b005e00040e28049140a0dd41ce80a916760cac6be813f05520dac5de87d3178102a64c786a504c6229c2b487850f0e0abc5e080d50fbe037457782b3245e0534195875f036a18a4101831b0a660d4443140a7a6564a64260853d1371012e025808f839200ba025ca81010e012c54483751376023c3b5857b0a7a0cac2259299024a23141318f811dc20d64157810e811f2a342bd81268097000486980870096023600080a6810f0714017407b80020ddc1cd404b82322a02017c00120f500463ee81ae80172e5c3e44003803e2efa000c00300020cd40059151026900060008011005e0c7c0968aca805f45440014011805e000454c400b8006004419d80df005e) (ReplayFast.packedGroup 6 0xda46f0805d01e24cc204cc02f09aa3f34003800314d6026453984a11bc102660178e1a80ab01f429f814d065205a440c887b037d012e02a80e9046500f683b84270c8604fa017c03d005e012c02081c70d5d012e0038a79007a026401780270f52001c1c1809b0112028448d863b009502860038a1f0112248c7ba8fb481373f2c01e404b82aa071c19c93cf032e397c0b5402f809600ba04cc38306ce3f2c00c404b800e088a01ec007007a26ea020c5410b16000c38884d505ea052201ed3a5005d00ce3c380dc805f1f5c1224027800e000c53440118daa08ba001c003026a0694208802713d2009c0088efd09a6000c09a81a5082205ac77e807d1a063044253806516a9009e0088efd09a606940038d031fce03440b54011806600bc0088003026a069420884d3013a09cc01880270592418401e804101e234ac65d82dd05ae0b446c88d7d170e35ea020cd4319a20b7416b82d11bbe36e45c38da2807b323c1d3907919120b5c64f8b871931009e0018135034a1044017802709a60044018809500a2018c01e82130066027413981a1088a1b8c02580991922323c0208c9c813303c46ed8d431ac64b5c417883910761fdc2de8fce8097014403181a1088a1b8c6958d8d1aaa010696b882f107220ec3fb85bd041100ce0d0802f0022000c09a81a50822134c0538033034600f604c81e7014230d2019c1a10022000c09a81a50822134c0918033007a02841f38c34807b134c00881a1000604d40d28411024600cc10980a7005e1b8c032823d0496038401e80d08067084c0538d891936376c6b880a10cb608f41258d6315563762013c003026a069420881a103de009c091402f8a8e000c09a81a50822134c0d0804b0246003c01781d91e32037c21e8747028d00be0018135034a10440258123034207bc063800f029e38ac2a3801109a600bc31e86430e0e00cc04d834301ea010420780ee8083104471580eb0686151c2c680410a6211747548fdf084a0bec4a78fd08137410471082a3013605047498fdf01fd01060d980eb023d00ce01980e6805f000c09a81a50822012c09181a103de031c007814f0022134c317802f08c601ec14781c2805f068431786cf000604d40d284110096048c0f780c7001e053c2a380110b1a134c0f5834301d6057c1e08c01008200bc07740418a563f7c394804105f6066c95a41eb800604d40d2841101e9037e27580df077e057a075c34301ea2f52025c0c7034200442a383f3000604d40d2841109a61b8c324804b001e009c5fd80251c42084c14a828f01d500460018135034a104437181a103f2084c00883f30c922fec14b829101d7029c0d180e1867e383c6de8d6f1b760ebc6ad40418846117408f4011800604d40d28411034207e401390630372134c00885af0e321c7414880a703463e147078c3d1afa03e46dc4011800604d40d284110342009c8318f4d00220a5c383825703d60cfa008c003026a069420881a1004e418c0084027819203aa008c0e11fce068426987170c8a18fc00780c7026a069422280110082029c1448249188a093c2ea8007004d093e6278c3718a230b41848c228493000c09a81a5082209240038a6300fa26ea124c003026a0694208824382d6086603e89e8808308fc14e8273008107e60d084d3000604d40d2841103f20d0c07a8c3d1afa03e490641f9a0aa490a0f3c17d000e0e5a0e4c5cf0b8611420d2c1c91c8105ae1828b4a80cb10ec2c68064828729c4003800116a904d61ef85230fa23c0a091c16b03420674001816b00020d140f38135077e050c3aa82d914761d540a1800701c64efc091413583f205ac00184d3000206943e8813483f30e5c04c8001068a383c61e41a5868a309471581a483cf00041a2816b09a6000c0f381f9184a06960a18755034a0b6404541f983ce026400083451c1e134c2cf87d101aa36e46db8c3d0c2e0fec73841e78b1a00041a28e0f02d6000c22283f324f2079c3cb901d1fa234e46be8db703f230f20f3c001068a383c0a1875505b200f46df8db7146e331a0b5c58d09a6236c0d0846f08d6279c9358567239e05ac2a3815e82d7050c00083451c1e05aa0d2ce0f0eaa02649df8c3f02fb06942ab416b813236dc61e8dbf08ea331a0afc42708463f44295815e81eb10e41b080f482470d147078cc905b2048c51a40eb835a067206dc07d2061034e36a84cd01ca43d4249844101a6243c04e40d3899a1b54072822f0fba004c87a84cb01a603ac121816b000e036a0b5c1c701eb0cac4f440eb81a6133436a80e5045e1f7400981c7068603ba06dca6304e229a2069c4cd0daa039411787dd092611042b7849507de14b487a84cb03b603ac08681a301ea070c14381eb0e1a052406d80071376298c03e80d31889036e06d8a59169600645a788fb13d103d629685210672079c0be909e81d7133436a80e50026071c07a40e781ce3114075816b180903d626686d501ca08bc3ee84930ade125429690f503860a1c19f8e0f049e0c8c10c8c3301cf039c07a40ef987a48340778c98848f055c08c86450e2d090e12d8aa6845f1254249852121f5089e00f8a12843305ac79f8c44841f296400f8b6282d73cfc0b54207800e287a102c83317a5019603282cf0129019602f806483f705dc0e640eb81e203ac5fc40e781de039a07acc5d01f2))) (q (q (ReplayFast.packedGroup 6 0x21c42088dd117e388c253863880bf0144002824b03e900fe6c681f9000b01446c68005189203cc0768c7f193a00fc02f8d67047608fc1498dbd1bc637241c281a304e63e9c6ba884f1096197c4708e770bce097c6f5834726b2482202fc005189236340768c9d1a0e06e46c680051892080c35a805101e6019c63f403f800a31246c680f318fe014435a803f00be019e139829c80bf00146248d8d01da32740dc8d06807f00fc6838001093201549078140807f00146248d8d01da327468382931b92019c000849917d60e146de9217039a05cc0c19264800b014402a86b5012635d403d80050156025c6b38613007e092c6f181e7075a374c2f480871cf500fe04b8d67000a017c6c680931aea197c03d8051007e1ad418785bf07e6104c6f181e71ba617a404d409780a2075c049807b000a014c02f803f17d608f41d28355244100160498d7500a200fc6c68055193a029414f8d67047a488400283f30826378c6e985e921ca237473b913081273634028827318fe04a46b38093012e017c0a9412980a209cc63f8d8d01d20a2464e409380a209cc63f8d8d0126025e0748c9c81270144049883b109636346de803f00aa1ad402f828d1b920e1415681e7049646ba049cdbd00aa0c1c8428dc9051a327202ac097193a36340e780510252011410986b500aa09cc049405580a204a413982011b7a06141098051025201144438d8d17d635d402a8de3044204ac6b34055840236f40bd8cd3030a084c0288129008a221c9a28deb012e32745f585fd00aa3a9474c9007108a374c1f983ba8403363411b8235043a378c62491a91acd054e7ce8d068253025c64e8d8d01d231fa04bc097189236341098239043e378c8368d66812f084c02881d700be00fc04b812900a636340a98de3083e014410981291b1a075c02981531bc609cc0fa4153842600fc921815300be025c2a58beb044249946b341f580a200fc92181d700a6054c02f80970a961ad45f585fd13ce103c20c861d026214c49be8487011e480c9938729023104a60948ddb025f31fc07b8d8c8253084c028803f00be025c20f8de31b1a01ec11081f480a3351c028812f02520804624805f033a084c5f585bf1bc6086c11882331acd08061158d8c825304bc0288d47014e067468382011ace0a346e48129189200ec9cb8ad51ba611145f183f320c60c1c0bf8dbc825308040948d668403014414480a6825306746c6812f1a8e04a496341458932485a094c129107904be02882231892089c0ce822d040201446ed82231892089c6c6819d0dde08bc6a38de3007604bc83183f3028908be126822d825e06da113c0511b7a029c1448d67060e2b3a111cd8d03f303e46ed4051993a363402881cf81da3122094c8310692073c6f182b51ba501466a38d8d0252018c6b3821500a23e2c41e8831045e067405380af044d04a611782230dc6067401d80a7015e32746c681b31a8e009408181f91bc608b43068241012a0eb40ae8dd3039e20c442682ad000e341c094817719a5090611685eb07e6104c872840d1ba504a601a8beb105e20d441d88151f9e04a46b382d7046709d46de422f9b1a08bc64e42239b1a3274111822f81e2376a111c19d0076029c05781b30446018c01282871c41088e1118213033a32746a38d6700ae3e2c41e88310932073c6e984610826485c2704223833a029c0578d8d193a351c1118d6700ae08547c5883d1062089e0e783ad1ba5088e0ce803b014e02bc0d98beb00c648847e88025083a0cba104c001086508061208d6683f31c4c6f641f58512359a0f7c15f16a9014e01d80ab00a503be6838ce1199e03ba0f5c71309bd079e6c68de30dda37a20f2c6f10dee36320edc53d13750346268854301a20efc31e931c83b304b43e441c9a6661f220c4c18914f103fe07f800703e906fe6088cef01da322a0d9c1d703b6029a0d5c2ff270a0b1a0d2cb55095a041a0cbc75f093d061e0e38549003505f63e69230812746ac04940f5868603d467e40bf866635844448cb8811b02fc17b808c81070cf404141698daa039424a410f868603d46e04083821e020c046415f800612842538b95169e02645b9414f840e2a9a093c1270ce604b43e04141844e2a8a09fc17d1889027e04f8b48823f378c6ab8dd2817f0b2c934405380be0092016cbe517962fa45ed8053005901ae05f82ab00d60c0a088ca8b003e2f02087c11f021e0444829808c826b02341628d4a82470bfc6a5808c823f0c0416c808c805b0ff4364802d219503fe26084ad14d903be2f88ce71a12079464540eb811628d2046c0010119039e01d8043030d038663a863f07f1037e1b4838f10ea21f47708f13225e3b6a050c0a1024903761b2855481b70d9490c40d38bfe013a068c3bf1e3233547d78743087a0462063c579276901862c580608057129401540a18ba6072204dc22109f501e62c3834a80ab093425c404b89420ecc02580f301da0ee471f4027813200bc003800300aa13340698027136a26cc4d883b309660f4c6fa80bb07a201e2013c055099a026401783830006009c17780db02d5004626680e50021015604c8007013601544dd800714c60f7429f820105dd015604c802f000e000c1528055136626c40d589bc80ab02641c182db00aa05aa03cd09b00f1026e0038a708133026401785bb09aa) (ReplayFast.packedGroup 6 0x16540438573085e11f4240847e810f0004294852703861d6c3e34085800229c404181070f0a29a40c683ff206e29e2041d2e312ea29a435a86d1075501be0038a890002019c2cf8ff9020e12ec01183810a76001c1b2804901d6002c27082ab1b290126190804880db4d042c787cd01a605f2035c97f0f461b7c4bc4069818230942a093430f3e117c4ee4067800205aa02fc36906520534051405b9dba0ca40a6805a805f00bc3f04059800e076c4dd832901bd015e35d890d1236247431d8f35029a138c29c832d04ee44fc3fd40558002053a029d10f1d0206bc2dc802709b501461bd80fb0142078a023cc8103a24842021c1e301ca15b424b403986ce1eca01bc00101d60afc6d04035912e12c2016c20d053500960cf837b06bd002e3bc818f0e8a1d2c0a5800a8047008c4b740158f0202b2004c025009a1ea437180050da606cc0ce80a7001200b40218039051a00540db8037008e00d46a48c210cae12d201ac6e3006a2f44028882f2056363a01acc4b1816195c309803500ae1b02028c00117a220bc41d9181119e37bc6e58de5060e03e438983431b71011e01b86e31ada35a46918c2b0cae2f44082882f11761b1436081cb09421c4c6b140398f520a8c3dc8d931a9a35b410a8038802b001402681b3033a029c0048025005a010c3c081a7000201440468357008e085c1128147002901463698005004a010c00087a90dc60cf416480511a1233849c48ce70cae184c360929525ad014600086d3014e0094002804d03660674004802d00860cf414687810ae215a42b181a702fe060c0b9897d00a203240b0901305ce3c6c02c81470c3a0f5c1f8808f0f6a01b40294051814e001402681b3033a0024012802d0ef21e042b1860702720d5c09187510bf20162021c0090042029c1438289000a013401281b3033a002401680fb0002010c1a180fc8087029c14480090ae20a1c226403b8a961362016c571015e010c01682870512059a016c6d30dc6010c2b88001004237f41648445005a07340b6838102620582016cd0919c24e2432b80508013029c000819d015e06cc026800900aa00ec6fe804300be387422286d3039a05dc0bc8fe319ca057410b8713036200b45d8405f833a002405380af007637f426886d3004a013414391990f8a1c4c02cc059017900ee00486d3014e0004012804d00760a1c3e287c90e261d948d38059008f081c0a0403b833a002402a86d3014e03ec00080af004a01343718005008e243c0f6805f007603d202fc6d3039a0e047f1897d0f921c4c26c85231ecd011e064805f070233943e481b10a4e2ec2004c6d3014e03ec0d38001033a06cc012804d0f521b8c0028717001207341c0815d0f921d8c09685e30bf217ec04182c91a6a09740bc81ab0246040c3038e93088a02fc0238d8f1a9237546258ddd042a0842023c6570c261a1447886c08013067405380af0f5200140048dfd088a34246778ce11a060c240628ce711ca0a2445d8c8b08f21b12004c00101ea029c07d819d015e001402f8009235a00ee0ce803b008e029c07390b1067a1f24164828d271203ba02fc001019a11146848ce11952195c46082c9067a07fa012c04d033a0094053828d051206cc3698001034e017c12982510076097470e405f8c8a04ec0ec40258702009202bc20511e500e66f78ca11ada015c1d1402583661b4c01281f30f8900963e986d30546082c7df819d014e02bc0d9804d007207345ec8e21089a00942b28571008e010c3e494210ec601bc3aa81348073067405380af03661b4c371800500be1f2409d80210e2e0b2402a8d0919c234040df86570072243c2228f6a80bf1b4c151820d014e06cc0ce82130f521b8c0028763034e091c6848ce10e26015432b8d051a02183494b40558172011c0f6405383d60ad426c8d931a9a37bc6eb844503f901462f88db125ad01363e8800122923f8c7f081b30276043a022c00301da03a40788c4d1902378426a93fa803b163c0be4005800a37a45f581b31b1a000400e80511bda1c2c0228c9d01da03a46248d0718fe00ec02980b71bc609740e68dbd02e2060411b804d05560504048808509be046c336848480a736340228c9d01d231fc05380af1a8e03b4624890f1b1a011464e80e918fe03b4624803b1a0e00146f4801d00a237b4385800103662fac222846108ca374c12e81cd03f636f40b8818119a65084114804d00d62f8c15584f707e605046f584df010a12141c8811a808b00146f48291003a00146f480511bda1c2c656807b08c2374c14b8d671b1a0a6424484df07e6111400081b3008a378c08f85e9044231240678053055605640cd92c301220502022c01d000a37a40288ded0e1632b422c84650912137c5f586190816106c68381b1036a38f472a403f81560334022803e80a3051400ec051000a37a46c68ddb01ee31fc0788c9d01f23124683829900762b54222801d0552079425f8de3036231dc83181b70832092c6e98be31a8d007656a8003003901460028de91b1a376c0788c9d01f2312468382991b9200046f6825d039a36f41c28051009a1c1c6f18237028202440348169013d014607280fe807f0a440534005800a376c09780051bb6363401f80f1193900fe0288d8d04e635d432f80051bb61bbc02a86b5007e312402f8de30e2e1834104823d1ace)) (q (ReplayFast.packedGroup 6 0x640058073002a00043f1800715160d9416d801d0af6367c85a8d0d01e2017200ac001003e01cc006801906ca0054011806f070205d47d88054803f0004039800d0032001c1b2800b01d60ed45458381004236846e78f9303910056000820f0002002c16d801d001a006400393771375002e00e801f00020054083801d001a00640118a59005200943f3806b070229c42548033018e38442d480170312076c8af800b026600da019c00111a23dd400a8a59020e00342e08018804b00040148015004600940b7806b1dfe013c8858c29183d00960148025002a00340008a5900322a2c1b381071ba20072012c001003a15dc2bc8189002e009478c40298002005400e80850fce2a2c01485770af2062400b818b0f3e00963a68024805300040068019020e019c25d8a590eee01fa00ac001003a003400c80150f96083c0888777005206242bb8535006a005c019844300cd00ce019801c806b000400e8029031215dc00a800d00321f2c088801f1fce4d2c5384029806a00a40334035800200543e5801d0046034400b80338af2007c8008a71093a4c540068100805300543e58028805b035c07280cb14e100a6006801d003e042c3564015800202d4011879f002a1b2c3678151004b0074006801f26b233146d640158002008c00a80b5003a1c6438a84990c56442c00f8111004a019c29d8029002e3b7c263813714e218fc35683dd00aa232444992e88053000400e853b001a00643bb820f0af22ba2012c001041e003400c86490072015200ec0010161005e00081f6802b02d43698f3b027a452400a87650ac2442c08c81a7024d0036000802906f6003400e8017004a041c52c8023033e01ac24880e51c4241045b682a9169e14943af80c300aa03ec0de81e3005a06ec8b5854d05b61f8409286b5038a174482c85b3256e246c033803516b500a60008017041d0036000801d004a041c154805501f60dec00682a1005a067c9eb84f90dc10036006878703c500360008025020e00740f882a900aa005c52c800d000203ec00b8a590046007c9eb8503057200fa006c00101f62d5400681ad0586064405393d70166078c0ef80bb0cea2db43b48b4f04d6065a012c001002e083c000801714b2008c2cf90eb004a00a406c8b0701f600cc0f14025804a00a6000801d002e29640018b4f0b0e43ac1bd82a7002227a40618b5503de00a426a806700fa14fc025889103120ec48e7854103b900a600089e9184a320c5ad88cd03c100960008017000643ac2cf8a5900460364583819f06f60a9c08684f903de03ec0f181d303e20a842b682b90a0606a40f481910e22065456a8e0b007a014409f401d80020074003804d0076000c5a780c3005200940218b5508620dec15389e900b2228402d80d727e211fc03383db0a8e13549be8c7280b70dec0dd40598186201c44c82e91f82466c9f7806701ae01c41d8854709aa14048204043804a0dec021404d80020074003820e8053000400e8007041e000400e8007009a00a45a7404d804a007400380030002041c24c81a5097e10ec85c8066805300042228499004a0074003802909423f745aa40499c5612fc033402580020074003803b004a000c107403f81b22c1a012c00100761b3c07d802306f600940f88787024a055c053807b007e064c756403b810602cc00087e11b2500760008a5900020dec0038941003a2a0405981e301f62a242b487850f0e15ec54587e3009215d4350815501ae29c42558659233e0f1405d807b1b32068401d811c8093001c02c8a80803b3f2c00389bb06f6078c0f88785055e017c545401786f6001c0418a8b002e3f2c4dd80b303e22a24157805a802f0004003808315160da41bd80b30fc6373a007d10d20d20132002c00100122964000801d00122dac00080490332003c00480670b1200140898017010227a200bc00100ce01bc0078005022614dc0249369038e00240838b07002e01d402a40178002008c0c34005800201bc2c5800502aa071c90d80231c390016000800f020e0014037801700ce12fc2c585410702018c2d88c1100c238ec29790630381018e2c58541188a018471d87bb20c602540318ce4808b13140328c44802f00040048242800b000400480670432364c022806f0b1615040078009189a018471d87630eca418c04a81d51942005c0318de702c635b400286f3059901160378c25001e01ac26d400f801201bc02480670fa242dc0428087274e01e42a0858b035e013495b8d93008a003c0ad8ca080f300045aa80010ee2066400180e3169e2fb41d98078810f007400082da810b00040048a5880df0004004820e803b000400e878b00de083a00ed341003a17fc3e680a9009d01ce000820e80930004024406b81ca01aa004c00100de001c0338073150214ec35688d11eea0e04004804981060062004c0010f16001c97c8f5b06ca012433a825b1b9e03ac0d180090fd101ce003808500e629c2042c00100de019c0418019000e1dc4042810705560e041b28d86810b0f7425380030fa201345348675086202144518ec701961ad406b8cae810b161444b890b089e1e541d883b30e5e473c53c40838f0a078a037c001000e01bc0118a8900da2a02037c001000e019c03780191512067c3d180010b3e0dfc04181071962231445084bb033e1e1453883dd010a) (q (ReplayFast.packedGroup 4 0x19c2a384cf1db2050c02b92bf03110076000811702424b340c4401b8002003400c8011002a001c5b68feb123e202c48e88931236002c2cf810701aa1ddc0cc80130b1e008c2a481c7253a3f9400d818900aa007400b893b02860b4c0848066803b3bf42628067028614dc01540159516007400a8054803b000452c800d0072006200ac001001a006454587770022041c52c82ab0016008c1c483b51376061c04540118002002c009858f00061f5c7e6801700ce12cc008801514b22a2c0298fdb004e01a43a683cd0796011a00ac0010016000c00b80131f9a019c3eb800d0032008c0038fdb13d223ec0c480b501821e840a480e102c900463eb801080270004005801d0fc2000c00a801f16aa1b5426680e5200202740188013038e4fea00fc001001600743f08003002e167c006801514b2035416d8589003206643b8815f06b600042718be70082062200ec001003a005c00a82db14b21624006801903321dc40058bed022a041c0088b5509ea030c412401d8002003400c801516da0b6c3b8800b000638ac208810700ce27a4024807d008a0b5200ac00b000e2a2c00a8001005d005600080070016003400c8a8b0112247c4528015020e000c04c801700ce00b406e837d1375005600089231eea001c00680190e822a2a005c001001a) (ReplayFast.packedGroup 3 0x2001c001806b0286166c002800b001e1f440838a5900120b6c2c4800d00321dc40cc89d5002e163477e84cf04fe071c0c489e900ee3e62007c0010006296400482db0b12003400c8199000e002c002806b1c56050c00b84a10862030c4d3800f0ba1000e000800d0032002c00181070022050c25680070702036a004c001000e002c011806c8007000400680190016001c1b290b70286000c00b84a100120e0426a8dc4802301ac003c001001a0064005859f0022041c00a80d5000e2db43bb819900263fac48d891d1d6e3cd400d89e9029a00747a18f49002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32432 : (runProg 6 (evenMask 217) (s32432,get4 s32432 0) p32432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6319 := (m.poolC false [17, 30] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h60 h64 h78 h79 h87 h88 h91 h94 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5045,Z934,Z934⟩,⟨Z1859,Z6726,Z1859,Z1859⟩,(R u113 Z2554 113)⟩,⟨⟨Z161,Z3620,Z161,Z161⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5184 u60 60) u78 78) u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2020,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2020,Z2020⟩,Z2755⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3854,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1359 u94 94),(R (R Z5605 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2201,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2201,Z2201⟩,Z2867⟩,⟨⟨Z609,Z4674,Z609,Z609⟩,⟨(R u87 (R u79 Z1618 79) 87),(R (R Z5815 u60 60) u124 124),(R u87 (R u79 Z1618 79) 87),(R u87 (R u79 Z1618 79) 87)⟩,⟨(R u45 Z2335 45),(R Z7646 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,(R Z5086 u78 78),Z996,Z996⟩,⟨Z1883,(R (R Z6784 u30 30) u94 94),Z1883,Z1883⟩,(R u113 Z2612 113)⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5375,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u8 Z2053 8),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2777⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,⟨(R u27 Z1414 27),(R (R Z5651 u60 60) u124 124),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2228 107),Z7401,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z663 109),(R (R Z4726 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1676 u88 88),(R (R Z5844 u60 60) u124 124),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R Z2456 u64 64),(R (R Z7697 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5142 u78 78),Z1023,Z1023⟩,⟨(R u109 Z1931 109),(R Z6847 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2664⟩,⟨⟨(R u8 Z258 8),Z3741,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1302 u91 91),(R (R Z5409 u60 60) u124 124),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u8 Z2069 8),Z7238,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z5751 u60 60) u124 124),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u107 Z2269 107),(R (R Z7454 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z4942,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨Z1769,(R (R Z5867 u60 60) u124 124),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5161 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1982,Z6911,Z1982,Z1982⟩,(R u49 Z2700 49)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3795,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1330 u30 30),(R (R (R Z5485 u22 22) u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2101 u72 72),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2834⟩,⟨⟨(R Z586 u16 16),(R (R Z4541 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1518,Z5779,Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R (R Z7532 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R Z905 u22 22),Z5008,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1793 43),(R (R Z6569 u30 30) u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R (R Z5051 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1867,(R Z6748 u16 16),Z1867,Z1867⟩,(R u113 Z2558 113)⟩,⟨⟨Z177,Z3637,Z177,Z177⟩,⟨(R u87 Z1186 87),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R (R Z7044 u30 30) u94 94),Z2032,Z2032⟩,Z2762⟩,⟨⟨(R u1 Z423 1),Z3873,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u27 Z1366 27),(R (R Z5622 u60 60) u124 124),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2205,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2205,Z2205⟩,Z2872⟩,⟨⟨Z613,Z4686,Z613,Z613⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5820 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,(R (R Z5094 u22 22) u78 78),Z1000,Z1000⟩,⟨Z1887,(R Z6794 u88 88),Z1887,Z1887⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z213 1),Z3708,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1220 8),Z5382,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2057,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2057,Z2057⟩,Z2781⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,⟨(R u27 Z1419 27),Z5715,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2234 107),(R Z7424 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4905 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5852,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7702 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R Z5146 u78 78),Z1030,Z1030⟩,⟨Z1955,(R (R Z6852 u30 30) u94 94),Z1955,Z1955⟩,Z2673⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨Z1307,(R (R Z5415 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2080,Z7255,Z2080,Z2080⟩,Z2815⟩,⟨⟨(R u43 Z516 43),Z4299,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,Z5756,Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R (R Z7458 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2989⟩,⟨⟨(R u79 Z813 79),(R Z4960 u22 22),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1774,Z5953,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1076,Z1076⟩,⟨Z1988,(R Z6928 u16 16),Z1988,Z1988⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z356 8),Z3813,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1341,(R Z5494 u22 22),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7314 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2844⟩,⟨⟨(R Z590 u16 16),Z4557,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1579 27),Z5785,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2323 109),(R (R Z7536 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨Z920,(R (R Z5018 u60 60) u124 124),Z920,Z920⟩,⟨(R u107 Z1815 107),(R (R Z6582 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R (R Z7791 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u91 91),(R Z5077 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1875,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1875,Z1875⟩,(R u49 Z2587 49)⟩,⟨⟨Z187,Z3653,Z187,Z187⟩,⟨(R u87 Z1190 87),Z5348,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2044 u111 111),(R (R Z7086 u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2769⟩,⟨⟨(R u65 Z440 65),Z3877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1371 27),(R (R Z5635 u60 60) u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2212 43),(R Z7374 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2880⟩,⟨⟨Z617,(R (R Z4699 u60 60) u124 124),Z617,Z617⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5832 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R (R Z5098 u22 22) u78 78),Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R Z6805 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2647⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1255 27),Z5390,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2061,Z7191,Z2061,Z2061⟩,Z2785⟩,⟨⟨Z488,(R (R Z4111 u60 60) u124 124),Z488,Z488⟩,⟨Z1427,Z5730,Z1427,Z1427⟩,⟨(R (R u107 Z2241 107) u111 111),Z7434,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z2952⟩,⟨⟨(R u79 Z752 79),(R Z4912 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1731,Z5856,Z1731,Z1731⟩,⟨Z2481,Z7718,Z2481,Z2481⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3551,Z88,Z88⟩,⟨(R Z1037 u88 88),(R Z5150 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1965,Z6860,Z1965,Z1965⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3764,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1315,(R Z5438 u22 22),Z1315,Z1315⟩,⟨Z2087,(R (R Z7259 u30 30) u94 94),Z2087,Z2087⟩,Z2821⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4326 u22 22),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1490 u30 30),Z5766,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z7492 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4965 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,Z6077,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3298⟩⟩,⟨⟨⟨Z141,Z3609,Z141,Z141⟩,⟨Z1093,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1993,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1993,Z1993⟩,(R u113 Z2726 113)⟩,⟨⟨(R u8 Z363 8),Z3820,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1348,(R (R (R Z5500 u22 22) u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7335 u16 16) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2852⟩,⟨⟨Z596,(R (R Z4579 u60 60) u124 124),Z596,Z596⟩,⟨(R u79 Z1601 79),Z5792,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 Z2327 109),(R (R Z7599 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z924,(R (R Z5026 u60 60) u124 124),Z924,Z924⟩,⟨Z1833,(R (R (R Z6599 u30 30) u64 64) u94 94),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,(R Z5081 u78 78),Z992,Z992⟩,⟨Z1879,(R Z6776 u16 16),Z1879,Z1879⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z192 u72 72),Z3671,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1194 87),(R (R Z5370 u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,(R (R Z7128 u30 30) u94 94),Z2049,Z2049⟩,Z2773⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,⟨(R u27 Z1383 27),Z5642,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2222 43),(R Z7383 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2890 u88 88)⟩,⟨⟨(R u45 Z628 45),Z4714,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1670,Z5839,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7677 u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,(R Z5122 u78 78),Z1008,Z1008⟩,⟨Z1913,(R Z6824 u88 88),Z1913,Z1913⟩,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z239 65),Z3733,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,Z5399,Z1286,Z1286⟩,⟨(R u8 Z2065 8),(R (R Z7206 u30 30) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2793⟩,⟨⟨Z500,(R Z4166 u78 78),Z500,Z500⟩,⟨Z1453,(R (R Z5740 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u43 Z2246 43),(R (R Z7444 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2964⟩,⟨⟨(R u79 Z758 79),(R Z4917 u78 78),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1754,(R (R Z5861 u60 60) u124 124),Z1754,Z1754⟩,⟨(R Z2485 u111 111),(R (R Z7735 u30 30) u94 94),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1973,(R Z6889 u88 88),Z1973,Z1973⟩,(R u49 Z2687 49)⟩,⟨⟨(R u8 Z304 8),Z3773,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1322,(R (R (R Z5461 u22 22) u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2097 u72 72),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R (R Z4360 u22 22) u60 60) u124 124),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z1513 u94 94),Z5775,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7511 u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2997⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4988 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z6319,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3616,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1140,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1140,Z1140⟩,⟨Z2006,Z6995,Z2006,Z2006⟩,Z2742⟩,⟨⟨(R u8 Z372 8),Z3829,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1355 u94 94),(R (R (R Z5506 u22 22) u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2176,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2176,Z2176⟩,(R Z2861 u64 64)⟩,⟨⟨Z603,(R (R Z4612 u60 60) u124 124),Z603,Z603⟩,⟨(R u79 Z1608 79),(R (R Z5804 u60 60) u124 124),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u45 Z2331 45),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z929,(R (R Z5039 u60 60) u124 124),Z929,Z929⟩,⟨Z1849,(R Z6719 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z7831 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,Z5046,Z936,Z936⟩,⟨Z1861,(R Z6730 u64 64),Z1861,Z1861⟩,(R u113 Z2555 113)⟩,⟨⟨Z165,Z3632,Z165,Z165⟩,⟨(R Z1146 u94 94),(R Z5186 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2021,(R Z7026 u64 64),Z2021,Z2021⟩,(R Z2756 u22 22)⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u27 Z1361 27),Z5606,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2202,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2202,Z2202⟩,Z2868⟩,⟨⟨Z610,Z4676,Z610,Z610⟩,⟨Z1625,Z5816,Z1625,Z1625⟩,⟨(R u45 Z2336 45),(R Z7647 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R Z5087 u78 78),Z997,Z997⟩,⟨Z1884,Z6785,Z1884,Z1884⟩,(R u113 Z2613 113)⟩,⟨⟨(R u1 Z201 1),Z3682,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5377,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2054,Z7149,Z2054,Z2054⟩,Z2778⟩,⟨⟨Z475,Z3886,Z475,Z475⟩,⟨(R u27 Z1415 27),Z5712,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2229 107),(R (R Z7402 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z664 109),(R (R Z4727 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z5847 u60 60) u124 124),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R Z2457 u16 16),(R (R Z7699 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1024,(R Z5143 u78 78),Z1024,Z1024⟩,⟨Z1939,(R (R Z6848 u30 30) u94 94),Z1939,Z1939⟩,Z2666⟩,⟨⟨(R u8 Z262 8),Z3756,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1304 u91 91),Z5410,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2076,(R (R Z7239 u30 30) u94 94),Z2076,Z2076⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5753,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2270 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2978⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4946,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1770,(R (R Z5869 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1983,(R (R Z6920 u16 16) u88 88),Z1983,Z1983⟩,(R u113 Z2708 113)⟩,⟨⟨(R u79 Z344 79),Z3800,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1335,(R Z5487 u22 22),Z1335,Z1335⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2840⟩,⟨⟨(R Z587 u16 16),(R (R Z4542 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R (R Z5780 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R (R Z7533 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z906 u22 22),(R (R Z5009 u60 60) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1801 43),(R (R Z6573 u30 30) u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2522,(R (R Z7787 u30 30) u94 94),Z2522,Z2522⟩,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z968 87),(R (R Z5054 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1869,(R (R Z6755 u30 30) u94 94),Z1869,Z1869⟩,Z2574⟩,⟨⟨Z181,Z3639,Z181,Z181⟩,⟨(R u87 Z1187 87),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2038,Z2038⟩,Z2763⟩,⟨⟨Z429,Z3874,Z429,Z429⟩,⟨(R u27 Z1367 27),(R (R Z5629 u60 60) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2206,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2206,Z2206⟩,Z2874⟩,⟨⟨Z614,Z4692,Z614,Z614⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5821,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z5095 u22 22) u78 78),Z1001,Z1001⟩,⟨Z1888,(R (R Z6797 u30 30) u94 94),Z1888,Z1888⟩,Z2628⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1221 8),Z5384,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),(R Z7182 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2782⟩,⟨⟨Z481,Z4106,Z481,Z481⟩,⟨(R u27 Z1421 27),(R (R Z5722 u60 60) u124 124),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2238 107),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4908 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5853,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,(R (R Z7703 u30 30) u94 94),Z2476,Z2476⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R Z5147 u78 78),Z1031,Z1031⟩,⟨Z1959,(R (R Z6853 u30 30) u94 94),Z1959,Z1959⟩,(R Z2675 u124 124)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3761,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1309,(R (R Z5416 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2081,(R Z7256 u64 64),Z2081,Z2081⟩,(R u87 Z2817 87)⟩,⟨⟨(R u43 Z521 43),(R (R Z4304 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1487 u30 30),(R (R Z5758 u60 60) u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2277 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2990⟩,⟨⟨Z822,(R Z4961 u22 22),Z822,Z822⟩,⟨Z1775,(R (R Z5994 u30 30) u94 94),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R (R Z7773 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1077,(R Z5170 u78 78),Z1077,Z1077⟩,⟨Z1990,(R (R Z6931 u16 16) u64 64),Z1990,Z1990⟩,(R u113 Z2718 113)⟩,⟨⟨(R u8 Z357 8),Z3816,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1342,(R Z5495 u22 22),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2846⟩,⟨⟨(R Z591 u16 16),Z4559,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1585 27),(R (R Z5786 u60 60) u124 124),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2324 109),(R (R Z7537 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z921,Z5020,Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R Z6586 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R Z7792 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R Z5078 u78 78),Z989,Z989⟩,⟨Z1876,(R Z6772 u16 16),Z1876,Z1876⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z188 u72 72),Z3654,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1191 87),(R (R Z5349 u60 60) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2046 u111 111),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2770⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1372 27),Z5638,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2213 43),(R (R Z7376 u16 16) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2883⟩,⟨⟨Z618,(R (R Z4700 u60 60) u124 124),Z618,Z618⟩,⟨Z1657,(R (R Z5835 u60 60) u124 124),Z1657,Z1657⟩,⟨(R u109 Z2361 109),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1005,Z1005⟩,⟨(R u45 Z1899 45),(R Z6819 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1266 27),Z5391,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u8 Z2062 8),Z7192,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2786⟩,⟨⟨Z489,(R (R Z4112 u60 60) u124 124),Z489,Z489⟩,⟨Z1430,(R (R Z5735 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2242,(R (R Z7435 u30 30) u94 94),Z2242,Z2242⟩,Z2953⟩,⟨⟨(R u79 Z753 79),(R Z4913 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1742,(R (R Z5857 u60 60) u124 124),Z1742,Z1742⟩,⟨(R Z2482 u111 111),(R Z7722 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R Z5151 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1966,(R Z6868 u64 64),Z1966,Z1966⟩,(R Z2679 u124 124)⟩,⟨⟨(R Z298 u78 78),Z3765,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(R (R (R Z5440 u22 22) u60 60) u124 124),Z1316,Z1316⟩,⟨Z2089,(R (R Z7261 u30 30) u94 94),Z2089,Z2089⟩,(R u87 Z2822 87)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4357 u22 22) u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1491 u30 30),Z5769,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2301 45),(R Z7502 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z6085,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3613,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1127,(R Z5176 u78 78),Z1127,Z1127⟩,⟨Z1994,(R Z6976 u88 88),Z1994,Z1994⟩,Z2731⟩,⟨⟨(R u8 Z365 8),Z3821,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1349,(R Z5502 u22 22),Z1349,Z1349⟩,⟨Z2155,(R (R Z7337 u16 16) u88 88),Z2155,Z2155⟩,Z2853⟩,⟨⟨Z597,(R (R Z4580 u60 60) u124 124),Z597,Z597⟩,⟨Z1602,(R (R Z5793 u60 60) u124 124),Z1602,Z1602⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7600 u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u45 Z3117 45)⟩,⟨⟨Z926,Z5032,Z926,Z926⟩,⟨Z1837,Z6713,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z7807 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,(R Z5083 u78 78),Z993,Z993⟩,⟨Z1880,(R (R Z6778 u16 16) u64 64),Z1880,Z1880⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z193 u72 72),Z3672,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5371,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2050,(R (R Z7139 u30 30) u94 94),Z2050,Z2050⟩,Z2774⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,⟨(R u27 Z1384 27),(R (R Z5644 u60 60) u124 124),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2223 43),(R Z7385 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z4722 u60 60) u124 124),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5840 u60 60) u124 124),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7687 u64 64) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1017,Z1017⟩,⟨(R u109 Z1918 109),(R (R Z6828 u64 64) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2654 u60 60)⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z1287,(R (R Z5400 u60 60) u124 124),Z1287,Z1287⟩,⟨Z2066,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2066,Z2066⟩,Z2795⟩,⟨⟨Z501,(R Z4168 u78 78),Z501,Z501⟩,⟨Z1456,(R (R Z5744 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2247 43),Z7448,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2965⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R (R (R Z4918 u60 60) u78 78) u124 124),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1755,Z5862,Z1755,Z1755⟩,⟨(R Z2486 u111 111),(R (R Z7736 u30 30) u94 94),(R Z2486 u111 111),(R Z2486 u111 111)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3569,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,(R Z5155 u78 78),Z1042,Z1042⟩,⟨Z1975,(R (R Z6892 u30 30) u94 94),Z1975,Z1975⟩,(R u49 Z2688 49)⟩,⟨⟨(R u8 Z307 8),Z3774,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1323,(R (R (R Z5470 u22 22) u60 60) u124 124),Z1323,Z1323⟩,⟨(R Z2098 u72 72),(R Z7277 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2830⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4458 u60 60) u124 124),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1514 u94 94),(R (R Z5776 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z7522 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5002,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R (R Z6366 u30 30) u94 94),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3617,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5181 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2008,(R (R Z7003 u30 30) u94 94),Z2008,Z2008⟩,Z2745⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3830,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1356 u94 94),(R (R (R Z5507 u22 22) u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2177,(R Z7347 u16 16),Z2177,Z2177⟩,(R Z2864 u64 64)⟩,⟨⟨Z605,(R (R Z4638 u60 60) u124 124),Z605,Z605⟩,⟨(R u87 (R u79 Z1612 79) 87),(R (R Z5808 u60 60) u124 124),(R u87 (R u79 Z1612 79) 87),(R u87 (R u79 Z1612 79) 87)⟩,⟨(R u45 Z2332 45),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z930,Z5042,Z930,Z930⟩,⟨Z1850,Z6721,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z7847 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z944 27),(R (R Z5048 u60 60) u124 124),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1862,(R Z6736 u88 88),Z1862,Z1862⟩,(R u113 Z2556 113)⟩,⟨⟨Z175,Z3633,Z175,Z175⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5187 u60 60) u78 78) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2028,(R Z7033 u64 64),Z2028,Z2028⟩,(R Z2757 u22 22)⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1362 27),Z5612,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2203,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2203,Z2203⟩,Z2869⟩,⟨⟨Z611,(R (R Z4682 u60 60) u124 124),Z611,Z611⟩,⟨Z1630,Z5818,Z1630,Z1630⟩,⟨(R u45 Z2337 45),(R (R Z7651 u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R (R Z5091 u22 22) u78 78),Z998,Z998⟩,⟨Z1885,Z6788,Z1885,Z1885⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1218 8),Z5378,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2055,(R (R Z7176 u16 16) u88 88),Z2055,Z2055⟩,Z2779⟩,⟨⟨Z477,(R (R Z3962 u60 60) u124 124),Z477,Z477⟩,⟨(R u27 Z1416 27),Z5713,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2230 107),Z7406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4728 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1678,(R (R Z5850 u60 60) u124 124),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7700 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z5144 u78 78),Z1025,Z1025⟩,⟨Z1943,(R (R Z6850 u30 30) u94 94),Z1943,Z1943⟩,Z2667⟩,⟨⟨(R Z272 u22 22),Z3758,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1305,Z5411,Z1305,Z1305⟩,⟨Z2077,Z7246,Z2077,Z2077⟩,(R Z2811 u23 23)⟩,⟨⟨(R Z511 u78 78),Z4292,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1465 u124 124),Z5754,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2272 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2979⟩,⟨⟨(R u79 Z809 79),Z4947,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1771,(R (R Z5870 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1071 87),(R Z5167 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1984,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1984,Z1984⟩,(R u113 Z2712 113)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3810,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1336,(R (R (R Z5491 u22 22) u60 60) u124 124),Z1336,Z1336⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7308 u16 16) u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2841⟩,⟨⟨(R Z588 u16 16),(R (R Z4543 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1573 27),Z5782,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2317 109),(R (R Z7534 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z907,Z5012,Z907,Z907⟩,⟨(R u43 Z1802 43),(R (R Z6574 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2523 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z969 87),(R (R Z5055 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1870,(R Z6763 u64 64),Z1870,Z1870⟩,(R u49 Z2576 49)⟩,⟨⟨Z182,Z3641,Z182,Z182⟩,⟨(R u87 Z1188 87),(R Z5192 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2041,(R (R Z7067 u16 16) u64 64),Z2041,Z2041⟩,Z2764⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1368 27),Z5630,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u43 Z2210 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2877⟩,⟨⟨Z615,(R (R Z4697 u60 60) u124 124),Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5825 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R (R Z5096 u22 22) u78 78),Z1002,Z1002⟩,⟨Z1889,Z6798,Z1889,Z1889⟩,Z2634⟩,⟨⟨(R u65 Z225 65),Z3713,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5387 u60 60) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u8 Z2059 8),(R Z7186 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2783⟩,⟨⟨Z483,(R (R Z4109 u60 60) u124 124),Z483,Z483⟩,⟨Z1424,Z5723,Z1424,Z1424⟩,⟨(R u107 Z2239 107),(R Z7429 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2942⟩,⟨⟨(R Z696 u30 30),(R Z4910 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5854 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2479,Z2479⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,(R Z5148 u78 78),Z1035,Z1035⟩,⟨Z1962,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1962,Z1962⟩,(R Z2676 u124 124)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3762,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1310,Z5417,Z1310,Z1310⟩,⟨Z2083,(R (R Z7257 u30 30) u94 94),Z2083,Z2083⟩,Z2818⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4306,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1488 u30 30),Z5761,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2297 45),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2991⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4962 u22 22),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1776,(R Z6037 u16 16),Z1776,Z1776⟩,⟨(R u113 Z2511 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),(R Z5173 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1991,(R Z6947 u88 88),Z1991,Z1991⟩,(R u113 Z2719 113)⟩,⟨⟨(R u8 Z359 8),Z3817,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1343,(R (R (R Z5496 u22 22) u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7333 u16 16) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2847⟩,⟨⟨Z592,(R (R Z4577 u60 60) u124 124),Z592,Z592⟩,⟨(R (R Z1596 u15 15) u23 23),(R (R Z5787 u60 60) u124 124),(R (R Z1596 u15 15) u23 23),(R (R Z1596 u15 15) u23 23)⟩,⟨(R u109 Z2325 109),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z922,Z5023,Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R Z5079 u78 78),Z990,Z990⟩,⟨Z1877,(R Z6773 u16 16),Z1877,Z1877⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z189 u72 72),Z3668,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1192 87),Z5368,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2047 u111 111),(R Z7112 u88 88),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2771⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨(R u27 Z1377 27),(R (R Z5640 u60 60) u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u43 Z2214 43),(R Z7377 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u45 Z625 45),(R (R Z4710 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1658,(R (R Z5836 u60 60) u124 124),Z1658,Z1658⟩,⟨(R u109 Z2363 109),(R Z7661 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R Z5117 u78 78),Z1006,Z1006⟩,⟨(R u45 Z1904 45),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2650 u60 60)⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1267 27),Z5393,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2063,(R (R Z7193 u30 30) u94 94),Z2063,Z2063⟩,Z2787⟩,⟨⟨Z495,(R Z4146 u78 78),Z495,Z495⟩,⟨Z1450,Z5736,Z1450,Z1450⟩,⟨(R u43 Z2243 43),Z7438,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2956⟩,⟨⟨(R u79 Z755 79),(R Z4915 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1746,Z5859,Z1746,Z1746⟩,⟨(R Z2483 u111 111),(R (R Z7733 u30 30) u94 94),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1039,(R Z5152 u78 78),Z1039,Z1039⟩,⟨Z1967,(R Z6880 u64 64),Z1967,Z1967⟩,(R Z2680 u124 124)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3767,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1317,(R Z5456 u22 22),Z1317,Z1317⟩,⟨Z2092,(R (R Z7262 u30 30) u94 94),Z2092,Z2092⟩,(R u87 Z2823 87)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R (R Z4358 u22 22) u60 60) u124 124),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1492,(R (R Z5771 u60 60) u124 124),Z1492,Z1492⟩,⟨(R u45 Z2306 45),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4985,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z6130,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R (R Z7779 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3300⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3614,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1128,(R Z5178 u78 78),Z1128,Z1128⟩,⟨Z1995,(R Z6977 u88 88),Z1995,Z1995⟩,Z2734⟩,⟨⟨(R u8 Z366 8),Z3823,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1353,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1353,Z1353⟩,⟨Z2171,(R (R Z7338 u16 16) u88 88),Z2171,Z2171⟩,Z2856⟩,⟨⟨Z599,Z4600,Z599,Z599⟩,⟨(R u87 (R u79 Z1606 79) 87),Z5798,(R u87 (R u79 Z1606 79) 87),(R u87 (R u79 Z1606 79) 87)⟩,⟨Z2329,(R (R Z7601 u30 30) u94 94),Z2329,Z2329⟩,(R u45 Z3119 45)⟩,⟨⟨Z927,(R (R Z5033 u60 60) u124 124),Z927,Z927⟩,⟨Z1840,(R Z6715 u16 16),Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R Z7822 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z994,(R Z5084 u78 78),Z994,Z994⟩,⟨Z1881,Z6779,Z1881,Z1881⟩,(R u113 Z2604 113)⟩,⟨⟨Z194,Z3675,Z194,Z194⟩,⟨(R (R u87 Z1196 87) u88 88),Z5373,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2051,(R (R Z7141 u30 30) u94 94),Z2051,Z2051⟩,Z2775⟩,⟨⟨Z470,Z3883,Z470,Z470⟩,⟨(R u27 Z1385 27),(R (R Z5647 u60 60) u124 124),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2224 43),(R Z7389 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z4724 u60 60) u124 124),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5841,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7688 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,(R Z5126 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1924 109),(R (R Z6839 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2660⟩,⟨⟨(R u8 Z249 8),Z3737,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1299,(R (R Z5405 u60 60) u124 124),Z1299,Z1299⟩,⟨(R u8 Z2067 8),(R Z7236 u88 88),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2801⟩,⟨⟨Z505,(R Z4170 u78 78),Z505,Z505⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5747 u60 60) u124 124),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u43 Z2249 43),Z7451,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2966⟩,⟨⟨(R (R u79 Z773 79) u111 111),(R Z4919 u78 78),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨Z1756,(R (R Z5863 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3244⟩⟩,⟨⟨⟨Z113,Z3572,Z113,Z113⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5156 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1976,Z6895,Z1976,Z1976⟩,(R u49 Z2693 49)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3793,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1327,(R Z5476 u22 22),Z1327,Z1327⟩,⟨(R Z2099 u72 72),(R Z7282 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u87 Z2831 87)⟩,⟨⟨Z565,(R (R Z4460 u60 60) u124 124),Z565,Z565⟩,⟨(R Z1515 u94 94),Z5777,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2311 45),Z7526,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6454 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3618,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5182 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2017,(R (R Z7004 u30 30) u94 94),Z2017,Z2017⟩,Z2748⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3831,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1357,Z5599,Z1357,Z1357⟩,⟨Z2178,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2178,Z2178⟩,(R Z2865 u64 64)⟩,⟨⟨Z607,(R (R Z4640 u60 60) u124 124),Z607,Z607⟩,⟨(R u87 Z1613 87),(R (R Z5811 u60 60) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2333 45),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z932,Z5043,Z932,Z932⟩,⟨Z1853,(R (R Z6722 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2552 113),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z956 27),Z5050,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1866,(R (R Z6739 u30 30) u94 94),Z1866,Z1866⟩,(R u113 Z2557 113)⟩,⟨⟨Z176,Z3635,Z176,Z176⟩,⟨(R u87 Z1185 87),(R Z5189 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2029,(R Z7036 u64 64),Z2029,Z2029⟩,(R Z2759 u22 22)⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1365 27),(R (R Z5614 u60 60) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2204,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2204,Z2204⟩,Z2871⟩,⟨⟨Z612,(R (R Z4684 u60 60) u124 124),Z612,Z612⟩,⟨(R (R Z1646 u16 16) u30 30),Z5819,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2338 45),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨Z999,(R (R Z5093 u22 22) u78 78),Z999,Z999⟩,⟨Z1886,(R Z6792 u64 64),Z1886,Z1886⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z211 1),Z3707,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1219,(R (R Z5379 u60 60) u124 124),Z1219,Z1219⟩,⟨(R u8 Z2056 8),(R Z7178 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2780⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,⟨(R u27 Z1418 27),(R (R Z5714 u60 60) u124 124),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2233 107),(R Z7410 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z693 u16 16),Z4732,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5851 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7701 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1029,Z1029⟩,⟨Z1946,(R (R Z6851 u30 30) u94 94),Z1946,Z1946⟩,Z2670⟩,⟨⟨Z283,Z3759,Z283,Z283⟩,⟨(R Z1306 u91 91),(R (R Z5412 u60 60) u124 124),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2078,(R (R Z7248 u30 30) u94 94),Z2078,Z2078⟩,(R Z2812 u23 23)⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨Z1466,Z5755,Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2982⟩,⟨⟨(R u79 Z810 79),(R (R Z4949 u60 60) u124 124),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1772,(R (R Z5872 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1072 87),(R Z5168 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1985,(R Z6926 u16 16),Z1985,Z1985⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z354 8),Z3811,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1337,(R Z5493 u22 22),Z1337,Z1337⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2843⟩,⟨⟨Z589,(R (R Z4544 u60 60) u124 124),Z589,Z589⟩,⟨Z1576,(R (R Z5783 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R (R Z7535 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R Z908 u22 22),Z5015,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1804 43),(R (R Z6577 u30 30) u94 94),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2524 49),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3401,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z981 87),(R Z5075 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1873,(R (R Z6767 u16 16) u88 88),Z1873,Z1873⟩,(R u49 Z2579 49)⟩,⟨⟨Z183,Z3652,Z183,Z183⟩,⟨(R u87 Z1189 87),(R (R (R Z5324 u22 22) u60 60) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2043 u111 111),(R (R Z7073 u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2768⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1369 27),Z5632,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u43 Z2211 43),(R Z7371 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2878⟩,⟨⟨Z616,(R (R Z4698 u60 60) u124 124),Z616,Z616⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5829 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R Z5097 u22 22) u78 78),Z1003,Z1003⟩,⟨Z1890,Z6801,Z1890,Z1890⟩,Z2640⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5388,Z1254,Z1254⟩,⟨Z2060,(R (R Z7187 u16 16) u64 64),Z2060,Z2060⟩,Z2784⟩,⟨⟨Z485,(R (R Z4110 u60 60) u124 124),Z485,Z485⟩,⟨Z1425,(R (R Z5729 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2240 107),(R (R Z7433 u64 64) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2946⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4911 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5855,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,Z7706,Z2480,Z2480⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z87,Z3547,Z87,Z87⟩,⟨(R Z1036 u88 88),(R Z5149 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1964,Z6859,Z1964,Z1964⟩,Z2677⟩,⟨⟨(R Z296 u72 72),Z3763,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1311,(R Z5437 u22 22),Z1311,Z1311⟩,⟨Z2086,(R (R Z7258 u30 30) u94 94),Z2086,Z2086⟩,(R u87 Z2820 87)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4318 u22 22),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1489 u30 30),(R (R Z5765 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2299 45),(R Z7467 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2992⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4963 u22 22) u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1777,Z6073,Z1777,Z1777⟩,⟨(R u113 Z2512 113),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3294⟩⟩,⟨⟨⟨Z139,Z3596,Z139,Z139⟩,⟨(R u87 Z1083 87),(R Z5174 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1992,Z6954,Z1992,Z1992⟩,(R u113 Z2725 113)⟩,⟨⟨(R u8 Z360 8),Z3818,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1347,(R Z5498 u22 22),Z1347,Z1347⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2850⟩,⟨⟨Z594,(R (R Z4578 u60 60) u124 124),Z594,Z594⟩,⟨(R u87 Z1600 87),Z5789,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),(R (R Z7588 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z923,Z5025,Z923,Z923⟩,⟨(R u107 Z1828 107),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,(R Z5080 u78 78),Z991,Z991⟩,⟨Z1878,(R Z6774 u16 16),Z1878,Z1878⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z190 u72 72),Z3670,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1193 87),Z5369,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2048 u111 111),(R (R Z7119 u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2772⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨(R u27 Z1382 27),Z5641,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2216 43),(R Z7380 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u45 Z627 45),(R (R Z4712 u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1661,Z5838,Z1661,Z1661⟩,⟨(R Z2381 u78 78),(R (R Z7672 u64 64) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1007,(R Z5121 u78 78),Z1007,Z1007⟩,⟨(R u45 Z1905 45),(R Z6821 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2651⟩,⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1279,(R (R Z5394 u60 60) u124 124),Z1279,Z1279⟩,⟨(R u8 Z2064 8),Z7200,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2789⟩,⟨⟨Z499,(R Z4156 u78 78),Z499,Z499⟩,⟨Z1451,Z5739,Z1451,Z1451⟩,⟨(R u43 Z2244 43),Z7442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2963⟩,⟨⟨(R u79 Z756 79),(R Z4916 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1753,(R (R Z5860 u60 60) u124 124),Z1753,Z1753⟩,⟨(R Z2484 u111 111),(R (R Z7734 u30 30) u94 94),(R Z2484 u111 111),(R Z2484 u111 111)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),(R Z5153 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1969,(R Z6882 u64 64),Z1969,Z1969⟩,(R u49 Z2682 49)⟩,⟨⟨Z300,Z3769,Z300,Z300⟩,⟨Z1321,(R Z5459 u22 22),Z1321,Z1321⟩,⟨Z2096,(R (R Z7263 u30 30) u94 94),Z2096,Z2096⟩,Z2827⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4359 u22 22) u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,Z5774,Z1510,Z1510⟩,⟨(R u45 Z2308 45),(R Z7507 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4986,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R Z6261 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3615,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1131,(R Z5179 u78 78),Z1131,Z1131⟩,⟨Z1996,(R (R Z6992 u30 30) u94 94),Z1996,Z1996⟩,Z2736⟩,⟨⟨(R u8 Z369 8),Z3825,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1354 u94 94),(R Z5505 u22 22),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2175,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2175,Z2175⟩,Z2859⟩,⟨⟨Z602,(R (R Z4610 u60 60) u124 124),Z602,Z602⟩,⟨(R u87 Z1607 87),(R (R Z5799 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2330 45),(R (R Z7603 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z928,Z5038,Z928,Z928⟩,⟨Z1841,Z6717,Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R Z7826 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,(R (R (R Z5085 u60 60) u78 78) u124 124),Z995,Z995⟩,⟨Z1882,(R Z6781 u88 88),Z1882,Z1882⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5374,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2052,(R (R Z7143 u30 30) u94 94),Z2052,Z2052⟩,Z2776⟩,⟨⟨Z471,Z3884,Z471,Z471⟩,⟨Z1413,(R (R Z5650 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R Z7399 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R (R Z4725 u60 60) u124 124),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5842,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2435,Z7695,Z2435,Z2435⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,(R Z5138 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1925 109),Z6846,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2661⟩,⟨⟨(R u8 Z251 8),Z3739,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1301 u91 91),Z5408,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u8 Z2068 8),(R (R Z7237 u64 64) u88 88),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2804⟩,⟨⟨(R Z506 u78 78),(R Z4172 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5750 u60 60) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z7453 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R Z4920 u78 78),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1768,(R (R Z5866 u60 60) u124 124),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R (R Z7739 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5160 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1981,(R Z6901 u16 16),Z1981,Z1981⟩,(R u49 Z2694 49)⟩,⟨⟨(R u79 Z341 79),Z3794,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1328 u30 30),(R (R (R Z5478 u22 22) u60 60) u124 124),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2100 u72 72),(R Z7292 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u87 Z2833 87)⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨(R Z1516 u94 94),Z5778,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7531 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z904 u22 22),Z5007,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1792 43),Z6546,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3619,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1144 u88 88),(R Z5183 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2018,(R (R Z7005 u30 30) u94 94),Z2018,Z2018⟩,Z2751⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3842,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1358 u94 94),Z5600,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2198,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2198,Z2198⟩,(R Z2866 u64 64)⟩,⟨⟨Z608,(R (R Z4664 u60 60) u124 124),Z608,Z608⟩,⟨(R u79 Z1614 79),(R (R Z5814 u60 60) u124 124),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u45 Z2334 45),(R Z7644 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z933,(R (R Z5044 u60 60) u124 124),Z933,Z933⟩,⟨Z1858,Z6725,Z1858,Z1858⟩,(R u113 Z2553 113),Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32432 ok32432)
