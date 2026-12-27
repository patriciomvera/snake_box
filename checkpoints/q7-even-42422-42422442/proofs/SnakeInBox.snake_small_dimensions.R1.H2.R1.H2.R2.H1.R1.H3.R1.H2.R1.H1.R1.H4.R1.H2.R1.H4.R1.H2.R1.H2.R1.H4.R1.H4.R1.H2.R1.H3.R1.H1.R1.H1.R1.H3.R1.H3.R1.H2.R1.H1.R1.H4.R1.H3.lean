import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 1062942977796210730) (lf 57349)) (node (lf 26940786647049) (lf 7822176171160722800656) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 6493992582353198022670) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3408225) (lf 107764756545596) (lf 900799099506311300)) (node (lf 130304007577771) (lf 7527046288075924013086) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523156041) (lf 950356289404665892) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 846777894948012088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898505) (lf 1116982327450206224) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 7822320299542938452008) (lf 16308953267) (lf 16308953267)) (node (lf 2023575) (lf 765699906710355976) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 1044931881311469616) (lf 16846315699) (lf 16846315699))) (node (node (lf 156136825651226) (lf 927851487487967304) (lf 156136825651226) (lf 156136825651226)) (node (lf 16980091053) (lf 9371954890327439704108) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 1071944681640542220) (lf 1826975) (lf 1826975)) (node (lf 8523833451) (lf 6936804524210208047140) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 101166881374256) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 954863186225037328) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 8855446078252865290324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 91270203736102) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 3195245) (lf 1071984262045827152) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 1144014371514466334) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 116009885892650) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 12751896638) (lf 7584211023) (lf 7584211023))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957911) (lf 9150539916047970631720) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 6494019600652427411464) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 1044938478381236284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843072142) (lf 954876383787122766) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819341473) (lf 1144026467752984652) (lf 12819341473) (lf 12819341473)) (node (lf 1990885) (lf 8707628891700623392780) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347516) (lf 129753378816036) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 8781713125362212110384) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 9298077826646756917264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 9298276037806919712880) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 828752501322219556) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228210703) (lf 9150539910550412492830) (lf 4228210703) (lf 4228210703)) (node (lf 134704738771093) (lf 1062972119954849848) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788341966) (lf 747687708834709540) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10000416900) (lf 1134999473396146216) (lf 10000416900) (lf 10000416900)) (node (lf 12416639145) (lf 954863188104085548) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 103363220307976) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 6272640672762163413028) (lf 17114800375) (lf 17114800375))) (node (node (lf 3020234789) (lf 1117015863829921888) (lf 3020234789) (lf 3020234789)) (node (lf 1630403) (lf 1117024661198012528) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 97865930522636) (lf 7047258149) (lf 7047258149)) (node (lf 2089087) (lf 8707691956389057855526) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3359055) (lf 8560136028093227171896) (lf 1122313)) (node (lf 59926403964965) (lf 9372026932528314974224) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 14161117196) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 11409719338) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672361) (lf 7822194198753371848744) (lf 62125695672361) (lf 62125695672361)) (node (lf 581655) (lf 6789032397843495747592) (lf 581655) (lf 581655)) (node (lf 13577312605488242360368) (lf 1071947981517602854) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 153935386165256) (lf 116560447045667) (lf 153935386165256) (lf 153935386165256)) (node (lf 12819194011) (lf 8265060173910305767468) (lf 12819194011) (lf 12819194011)) (node (lf 761933) (lf 846758103201841164) (lf 761933) (lf 761933)) (node (lf 13872496542763149099064) (lf 9002776810074652622884) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1035927981128999074) (lf 1144050657881211000) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747289221) (lf 9298113886230101524552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 9003074034455920082956) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 96768432144426) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 129753781469226) (lf 1204357)) (node (lf 57727112224777) (lf 9297915697060171284496) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 9372062994310682837068) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 93468018163726) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294115631236) (lf 3514795) (lf 127555966140476) (lf 900812294115631236)) (node (lf 130304812884139) (lf 8855211861385427648542) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 1004406082002976804) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1062950677062189112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398541) (lf 1134996725959720976) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825623077) (lf 9298059825442386935848) (lf 3825623077) (lf 3825623077)) (node (lf 5973385289) (lf 87970057682952) (lf 5973385289) (lf 5973385289)) (node (lf 8121131123) (lf 11812470832) (lf 8121131123) (lf 8121131123))) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 9372062976718496792620) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348696) (lf 6567779557548658819084) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 101166076067876) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 8781496952580097933360) (lf 4630585349)) (node (lf 97318121808009) (lf 1135007171320184848) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302231115) (lf 9150666041026793046100) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 101165808386104) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167489035) (lf 3375473) (lf 16375513168) (lf 5167489035)) (node (lf 4228259883) (lf 9298059819944828796958) (lf 4228259883) (lf 4228259883)) (node (lf 101553901283135817486237712) (lf 14966669354) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 13154549828) (lf 8523735143) (lf 8523735143))) (node (node (lf 720655664502898824) (lf 1116999920575774750) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 9150593959243499175976) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 765686708812726280) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 12751994942) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15100813471) (lf 1144027568137027662) (lf 15100813471) (lf 15100813471)) (node (lf 12685090993) (lf 1117005969500340302) (lf 12685090993) (lf 12685090993)) (node (lf 1990887) (lf 6936768482219049484300) (lf 1990887) (lf 1990887)) (node (lf 139105067245805) (lf 6936741474914936373286) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 134152230699056) (lf 1006706695)) (node (lf 7181017131) (lf 9150512881256066826256) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114897932) (lf 122605479723016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 11007066148) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 3195259) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600039) (lf 9150593953745941037086) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406084) (lf 122608163618876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 828752502127525924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14228299908) (lf 954857684640038947) (lf 14228299908) (lf 14228299908)) (node (lf 136351858475176) (lf 1135007173199233068) (lf 136351858475176) (lf 136351858475176)) (node (lf 1663131) (lf 9127460872) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 7010510435711887654948) (lf 16577880247) (lf 16577880247))) (node (node (lf 125905692598437) (lf 1135030262339436640) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 1144050657008795768) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544365527102) (lf 104464745218086) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2751602697) (lf 3244369) (lf 103366441533496) (lf 2751602697)) (node (lf 33538393350181) (lf 6346436652957855711262) (lf 33538393350181) (lf 33538393350181)) (node (lf 100948774286038799349235726) (lf 127558315311208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 882802293920530480) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955783) (lf 878294295977984016) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686313) (lf 9297933724652820332584) (lf 11879686313) (lf 11879686313)) (node (lf 1827033) (lf 76974940848136) (lf 1827033) (lf 1827033)) (node (lf 132507192074417) (lf 828755800662409258) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 153937533927432) (lf 131953610063907) (lf 153937533927432) (lf 153937533927432)) (node (lf 1126004373065187498) (lf 9371864818334892130348) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980386013) (lf 1071938084570775564) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 6936768495413189017636) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1384489) (lf 819742003263946768) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 846758103336058894) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 6936804527508742930474) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 9002812845468741419056) (lf 1204359)) (node (lf 57728185999369) (lf 7822194185559232315408) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 8855446074954330406990) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 846754800640425998) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885804043) (lf 3309923) (lf 107764890763326) (lf 2885804043)) (node (lf 130304007577765) (lf 900819991636017182) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412305) (lf 1062972118612672548) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 855787293226025020) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605750792) (lf 878294296917508126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852154917) (lf 8855355982071061905448) (lf 7852154917) (lf 7852154917)) (node (lf 8120967257) (lf 6936714436824497684488) (lf 8120967257) (lf 8120967257)) (node (lf 8389599349) (lf 1098976176351641650) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 1080973873946427464) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764448) (lf 9002749775282748817420) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2089211) (lf 9002857874867945439268) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 882802289357127728) (lf 9463472261)) (node (lf 128104447385737) (lf 8265042144118633463824) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9372062998708729348180) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 127554087452776) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217707533) (lf 3506545) (lf 134156257230956) (lf 42334217707533)) (node (lf 3288653839) (lf 9150503881753393463326) (lf 3288653839) (lf 3288653839)) (node (lf 1745107) (lf 1004406082808283184) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 1071984264596013160) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 792721505079361672) (lf 774711505823563816) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651925142) (lf 9298239969427482083368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 7010555456314998652936) (lf 614427) (lf 614427)) (node (lf 1135041812513980628) (lf 1310800) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 855787295642878112) (lf 1080980471016194132) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1925283) (lf 8707655913298387664908) (lf 1925283) (lf 1925283)) (node (lf 139104664395965) (lf 6936768496512700645414) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 101167015591986) (lf 11208302727)) (node (lf 1053936882281627786) (lf 9298113855443775946768) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 14161084424) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1062940781457539110) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9298239963929923944478) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 15571083368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 1062939682751217700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 188423) (lf 1080971124496269356) (lf 188423) (lf 188423)) (node (lf 12685041835) (lf 7822320301741961707564) (lf 12685041835) (lf 12685041835)) (node (lf 6510321749) (lf 8781289767206029213708) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363702) (lf 6494019616045590200356) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026913085091496068) (lf 1144037463741677664) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 8265060189303468556360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 855760900383555596) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443547838) (lf 129753513033766) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 12348686392) (lf 79791760605864921497911300)) (node (lf 59927477755949) (lf 7822176178857304195102) (lf 59927477755949) (lf 59927477755949)) (node (lf 113813078204559) (lf 122606553661476) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 1071953478270435376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927828394321764490) (lf 918813493921603600) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132503030833297) (lf 927841590071377960) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 765693309640589320) (lf 1728711) (lf 1728711)) (node (lf 132507124990128) (lf 1044928582776586282) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 221195) (lf 136351656992888) (lf 221195) (lf 221195)) (node (lf 1126004372394033306) (lf 8265096202707324796972) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1135030266232471756) (lf 747685508469276684) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1121531563521933496) (lf 8707655926492527198244) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241189) (lf 9150296708473952649232) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912860231) (lf 8265069198701746569292) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 747685508603494414) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 7231970447087142141994) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 7231952435987167510576) (lf 1335435)) (node (lf 128104447402149) (lf 9297933711458680799248) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 9298239990318203011150) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 9530114062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3228009) (lf 13153992772) (lf 13624254603)) (node (lf 130303739076749) (lf 1008906382693105694) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 1004403883113906214) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 1071960075340202044) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316511015053) (lf 107214598815774) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852236837) (lf 8855364989270316662824) (lf 7852236837) (lf 7852236837)) (node (lf 991321) (lf 6494001586253917896712) (lf 991321) (lf 991321)) (node (lf 8389566549) (lf 1062950677867495480) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282383) (lf 1117004870861127756) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 1008918478931624012) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 8560036924712169029644) (lf 876647) (lf 876647)) (node (lf 68727732084797) (lf 1062939679261327396) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 11811815472) (lf 10000375941)) (node (lf 128105521160329) (lf 7600977371862391160848) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 9372026976508780085344) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1310868) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 3375481) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449485327) (lf 9150512888952648220702) (lf 7449485327) (lf 7449485327)) (node (lf 1744981) (lf 1062972119552196658) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 1099008061383540844) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 900812289283219496) (lf 10403094675) (lf 10403094675)) (node (lf 466985) (lf 9372080988917983051816) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 1099008062188847212) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 104465954111648) (lf 1080987068085960800) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 6789203536828359393292) (lf 1876069) (lf 1876069)) (node (lf 1139548161054572732) (lf 8560090982201348735014) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 9003074055346641010738) (lf 13355835527)) (node (lf 26941055131661) (lf 9298167898639304491024) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1004396184787566604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 846770198366617642) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3539325) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 9372080983420424912926) (lf 3288670225) (lf 3288670225)) (node (lf 680007) (lf 720652915320127496) (lf 680007) (lf 680007)) (node (lf 62129454063665) (lf 792724804620124198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282224791) (lf 109964250497096) (lf 12282224791) (lf 12282224791)) (node (lf 16845873323) (lf 9298059827641410191404) (lf 16845873323) (lf 16845873323)) (node (lf 6241820749) (lf 765693309909024780) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164312) (lf 7010528450110397169700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100616656707719) (lf 1135039060579942512) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 8855365006862502707272) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 107761535320076) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 792726998274670634) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110510650499205) (lf 3359067) (lf 129754720993336) (lf 110510650499205)) (node (lf 59926403915789) (lf 9297915704756752678942) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 129757338665068) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 846774596413128754) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 954870333050617872) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 1116992774421282856) (lf 16174686353) (lf 16174686353)) (node (lf 2023647) (lf 1062930885047582728) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 801737501433020464) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 138550679928899) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 9371900847131911159852) (lf 1024061) (lf 1024061)) (node (lf 778271) (lf 855771899526365196) (lf 778271) (lf 778271)) (node (lf 1121530463204868280) (lf 6936777502612443775012) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 31338833174537) (lf 819747500822167568) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 9150539935839179931724) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1062937482520002574) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 8781496949281563050026) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 11409162282) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 8264898028930557345808) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 9298167931624653324364) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642341) (lf 90169483231246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 1062952873400860732) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 7600833264370896437278) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1004399484933111844) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 855785094202769464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398543) (lf 1116971880478695440) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 8265042157312772997160) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002143725928598) (lf 792721504474628104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 1062946279820984368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1279072875734843404) (lf 954873085252239432) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 16980091053) (lf 9150666019036560490540) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 10738565132) (lf 1843297) (lf 1843297)) (node (lf 13946306041455445950570) (lf 8560118002699601379364) (lf 13946306041455445950570) (lf 13946306041455445950570)))) (node (node (node (lf 1089541) (lf 3522847) (lf 846773492338098224) (lf 1089541)) (node (lf 128105521160359) (lf 1008906381753581584) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 9150593983432754987092) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803301) (lf 93469226991658) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3244397) (lf 1071986461069115472) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 7822320294045380313118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 122606955659306) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324303) (lf 107762072289348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 97317584773261) (lf 1008895937332641822) (lf 97317584773261) (lf 97317584773261)) (node (lf 135802102669491) (lf 9298113868637915480104) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 6789167505832317108232) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 1062952876890751036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140077751713934) (lf 1008919579315667022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819308721) (lf 954876382914707534) (lf 12819308721) (lf 12819308721)) (node (lf 1876163) (lf 8781415867995595816972) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 130852890460196) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 9003074054247129382960) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 9371864802941729341456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947140) (lf 9372063014101892137072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 846766899831734308) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600043) (lf 9298113863140357341214) (lf 7449600043) (lf 7449600043)) (node (lf 134705007206597) (lf 14161477688) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696983758) (lf 765702107344224292) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 116558232961156) (lf 100067102187564) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622839) (lf 1008906383632629804) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 104462731952136) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 6778363941) (lf 1117015860944044099) (lf 6778363941) (lf 6778363941)) (node (lf 1663171) (lf 1135039059707527280) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 6936804511016068513804) (lf 7852630117) (lf 7852630117)) (node (lf 69827243729007) (lf 101166210285606) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1140924423) (lf 3457359) (lf 8707709980683172020280) (lf 1140924423)) (node (lf 33538124898317) (lf 9298275985030361579536) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806735) (lf 14966423564) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 801737500627714096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695672337) (lf 8264916056523206393896) (lf 62125695672337) (lf 62125695672337)) (node (lf 974871) (lf 6936606350433440595976) (lf 974871) (lf 974871)) (node (lf 13577312604388730732592) (lf 1098969579281874982) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 153937533648904) (lf 116560447045699) (lf 153937533648904) (lf 153937533648904)) (node (lf 16845889707) (lf 8855355984270085161004) (lf 16845889707) (lf 16845889707)) (node (lf 1024093) (lf 882786900220870668) (lf 1024093) (lf 1024093)) (node (lf 136905775554793) (lf 93469494558756) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035920284480454790) (lf 1144052856904466556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 129751768203276) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 6789203553321033809962) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 134151828045866) (lf 1335429)) (node (lf 31339370061833) (lf 9371702673355143708688) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 9372081008709192351820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 6936768483318561112078) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 3539297) (lf 129754989428796) (lf 1006739467)) (node (lf 130303739125901) (lf 9150359766565317345310) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 116009483239460) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 1071957876316946488) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398537) (lf 1134986279256612880) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852204083) (lf 9371846801737359360040) (lf 7852204083) (lf 7852204083)) (node (lf 8120901717) (lf 10738532360) (lf 8120901717) (lf 8120901717)) (node (lf 8389566579) (lf 828760198708920370) (lf 8389566579) (lf 8389566579))) (node (node (lf 34636696870935) (lf 1144024269602144328) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564831) (lf 9372080991117006307372) (lf 1564831) (lf 1564831)) (node (lf 1585320401457315920) (lf 6789140486433576091660) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072827) (lf 846766895268331556) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 9002857881465015205936) (lf 2483134469)) (node (lf 128104984289445) (lf 1144014370574942224) (lf 128104984289445) (lf 128104984289445)) (node (lf 7181279307) (lf 9298239993616737894484) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 103364831641660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957189) (lf 3408241) (lf 8781713156148537688168) (lf 1140957189)) (node (lf 3288686607) (lf 9371846796239801221150) (lf 3288686607) (lf 3288686607)) (node (lf 101553901350691461164236816) (lf 1004400585250062384) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 129752305074256) (lf 7449927759) (lf 7449927759))) (node (node (lf 792713258540826760) (lf 1134996726899245086) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015642841239) (lf 9298167911833444024360) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 8707628889501600137224) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863588) (lf 1062957274937262148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15100813457) (lf 1008922877850550356) (lf 15100813457) (lf 15100813457)) (node (lf 12685090977) (lf 1135020368009855054) (lf 12685090977) (lf 12685090977)) (node (lf 1892547) (lf 7010555458514021908492) (lf 1892547) (lf 1892547)) (node (lf 139105067245757) (lf 8707628905994274553894) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 6936804531906789441586) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 9298086833846011674640) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713566560397) (lf 1004392885984198664) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 792724803814817830) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449403407) (lf 9298167906335885885470) (lf 7449403407) (lf 7449403407)) (node (lf 8117540287063797563540) (lf 14161510460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 846766900637040676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 954857684640227372) (lf 1237015) (lf 1237015)) (node (lf 12819341483) (lf 1144014372453990444) (lf 12819341483) (lf 12819341483)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347)) (node (lf 17114783975) (lf 747687703466000420) (lf 17114783975) (lf 17114783975))) (node (node (lf 774711505958748292) (lf 1135030259721961539) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734143692805) (lf 1144052856032051324) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 8707709956493916209164) (lf 6778560549) (lf 6778560549)) (node (lf 14093884494345342271550) (lf 1044926379995037734) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4899086345) (lf 3375445) (lf 104465953177656) (lf 4899086345)) (node (lf 26941055082509) (lf 819747501761691678) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 129756533260396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 96766956011568) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 711647915559436422) (lf 100066498052112) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132503030833321) (lf 9371720700947792756776) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777863) (lf 720654014831771656) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 846770199171924010) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 131953610481776) (lf 1269787) (lf 1269787)) (node (lf 1126004373065187482) (lf 8265069181109560524844) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 14832804045) (lf 1098959682335047692) (lf 14832804045) (lf 14832804045)) (node (lf 136905641107641) (lf 7010555471708161441828) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26940786663461) (lf 7526983229984559317008) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 9150666034429723279432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1062930885450235918) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8707691958588081111082) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 97868346441776) (lf 1335431)) (node (lf 97318121824421) (lf 8264916043329066860560) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 9150593980134220103758) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 103363622961166) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9597722763) (lf 3342691) (lf 12751339582) (lf 9597722763)) (node (lf 130304007577741) (lf 918834390145531934) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 14161313828) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855504637150434525356) (lf 103364025778236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389090457605734408) (lf 774708756708950046) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4094107685) (lf 9150503887250951602216) (lf 4094107685) (lf 4094107685)) (node (lf 794713) (lf 8560027915313891016712) (lf 794713) (lf 794713)) (node (lf 8121131109) (lf 11946688562) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613777367054) (lf 1080976073842098252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 1117002670965456968) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095008) (lf 90169349013516) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056435) (lf 103365099356196) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 1044931877553176624) (lf 10000343173)) (node (lf 101716705222793) (lf 8855337954478412857360) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772278987) (lf 9372081013107238862932) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 129753110708332) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5167489029) (lf 3539313) (lf 134156391448686) (lf 5167489029)) (node (lf 7449485351) (lf 9298077834343338311710) (lf 7449485351) (lf 7449485351)) (node (lf 1728707) (lf 1044957720908464176) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 1099005862360285288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 100066833752104) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9372026945722454507560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 8560081958509419560968) (lf 1007643) (lf 1007643)) (node (lf 1135043461982748884) (lf 1062977066146562152) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 104466222612656) (lf 1117009268035223636) (lf 104466222612656) (lf 104466222612656)) (node (lf 1990851) (lf 8781442889593360089100) (lf 1990851) (lf 1990851)) (node (lf 139104127525053) (lf 792724799251415078) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 9002857882564526833714) (lf 13355786375)) (node (lf 1417261) (lf 9371900831738748370960) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 14966390792) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 11141283878) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 3441021) (lf 1140973575) (lf 1140973575)) (node (lf 3288703017) (lf 9372026940224896368670) (lf 3288703017) (lf 3288703017)) (node (lf 729159) (lf 16376291444) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 1098968479770247204) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 1135001672419213347) (lf 10671546515) (lf 10671546515)) (node (lf 12685041819) (lf 8265042159511796252716) (lf 12685041819) (lf 12685041819)) (node (lf 6510321741) (lf 78074720927756) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 6567806592340562624548) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284114751620) (lf 1117024657037197347) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 8855355999663247949896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 104463000387596) (lf 15638241445) (lf 15638241445)) (node (lf 1148555359906676926) (lf 6567833617236861780010) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 8781695115361749106744) (lf 92918464454791)) (node (lf 59926672416781) (lf 8264898036627138740254) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 122607358967856) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 1098975076034707504) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394321764486) (lf 918841536031588368) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879653521) (lf 954863187835650088) (lf 11879653521) (lf 11879653521)) (node (lf 2023635) (lf 792714907404861448) (lf 2023635) (lf 2023635)) (node (lf 132507124957360) (lf 1062942981286101034) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10671579283) (lf 136352529563768) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 8855392013067104190508) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 765699906978791436) (lf 794719) (lf 794719)) (node (lf 1121531563521802424) (lf 9002803831672416895012) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31339370061863) (lf 9297870661063897497616) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302181895) (lf 8855365009061525962828) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 765699907113009166) (lf 16577847527) (lf 16577847527)) (node (lf 3375377) (lf 846770193803214890) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 8560118009296671146032) (lf 1597579)) (node (lf 101716705222823) (lf 9371720687753653223440) (lf 101716705222823) (lf 101716705222823)) (node (lf 1044953874296258756) (lf 9298276019115222040654) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404841) (lf 130851414065166) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3309929) (lf 129755526299716) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 1080963976731164702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 14966636582) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1098981673104474172) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 900827138461597726) (lf 88520417992841) (lf 88520417992841)) (node (lf 1387172460931514418) (lf 9298086847040151207976) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 15101272277) (lf 7010510420318724866056) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 1098979474886524984) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014032031895) (lf 1135019269370642508) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551833759) (lf 1080976072969683020) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 6494019602851450667020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732019261) (lf 11006509092) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 8707908134668730171440) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 8265060158517142978576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162629) (lf 9298276029010826690656) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 765702106538917924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 3408249) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228210727) (lf 9298086841542593069086) (lf 4228210727) (lf 4228210727)) (node (lf 12544200349672429731908) (lf 14161428530) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144046262788374758) (lf 15838904428) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 900827139132686376) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 900819992575541292) (lf 8120639529) (lf 8120639529)) (node (lf 1810635) (lf 8707691939896383438856) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 15839002732) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 103366442483872) (lf 1117015865104990304) (lf 103366442483872) (lf 103366442483872)) (node (lf 7315726437) (lf 8560090967907697573900) (lf 7315726437) (lf 7315726437)) (node (lf 1139548160517701820) (lf 6936804525309719674918) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 129754318340146) (lf 11208417415)) (node (lf 59926672416811) (lf 9371954874934276915216) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 1004399483322499084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930667) (lf 882798995385647146) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301854223) (lf 3359103) (lf 5301854223) (lf 5301854223)) (node (lf 7583703081) (lf 819749701456068648) (lf 7583703081) (lf 7583703081)) (node (lf 679959) (lf 6051162634893771505672) (lf 679959) (lf 679959)) (node (lf 13577312605488510992464) (lf 801732003874881574) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159239) (lf 112163273752652) (lf 12282159239) (lf 12282159239)) (node (lf 12819259563) (lf 9371846803936382615596) (lf 12819259563) (lf 12819259563)) (node (lf 8389369941) (lf 792714907673296908) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466033208) (lf 765702101975515172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 127005875314855) (lf 1144046259834699888) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 9150512912042392404040) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1071933684510752780) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 8560081977201117233194) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 3391835) (lf 130854232637496) (lf 110512261111941)) (node (lf 59927477723149) (lf 9371702681051725103134) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1826976) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091621) (lf 1062947378527305778) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 26939175854093) (lf 26939175854093)) (node (lf 1080961228892078224) (lf 1135007172930797608) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1826967) (lf 9933225992) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 828759099197292592) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 138551552819324) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 8855446056262632734764) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 87970326118412) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 8707664933691781955620) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999399) (lf 7379454313390888255504) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 9298113888429124780108) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1071944681774759950) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 103365502009386) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 8707908131370195288106) (lf 1106053)) (node (lf 31338833158153) (lf 8855193839290336739344) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 9371954907919625748556) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 8781397854696597929998) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812293645844612) (lf 3473761) (lf 1071960072789819452) (lf 900812293645844612)) (node (lf 130303739125925) (lf 7822194193255813709854) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 1004403882979688484) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 882806691967041592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175837705) (lf 1116999919636250640) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 8855337967672552390696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 828750301493657608) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1071953479075741744) (lf 2007157) (lf 2007157))) (node (node (lf 1279072875734843404) (lf 1008916280780783688) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1564735) (lf 9298239971626505338924) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 6272631652368769122316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 8707691955289546227748) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 872488965) (lf 3178789) (lf 8560136023695180660784) (lf 872488965)) (node (lf 128104447402121) (lf 1080963975791640592) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 9298167936022699835476) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 96767761874992) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3309933) (lf 15838576720) (lf 1155085)) (node (lf 8707709976289488437388) (lf 8855337962174994251806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843385361) (lf 1062972119015325738) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735147) (lf 1062957274131955780) (lf 8523735147) (lf 8523735147))) (node (node (lf 97317584773257) (lf 1008913529518686238) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015777091751) (lf 9371900844932887904296) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 6936741458422261956616) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 1098981673909780540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805829777) (lf 1117005970372755534) (lf 10805829777) (lf 10805829777)) (node (lf 12819308705) (lf 1008919578443251790) (lf 12819308705) (lf 12819308705)) (node (lf 1876131) (lf 93467883945996) (lf 1876131) (lf 1876131)) (node (lf 14020088513050138345532) (lf 134151425392676) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 129754184122416) (lf 7231862348606289805445)) (node (lf 8560118009301034107016) (lf 8265069165716397735952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344237589254090412032012) (lf 9372081028500401651824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255299691) (lf 1062939681945911332) (lf 8255299691) (lf 8255299691))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449436175) (lf 9371900839435329765406) (lf 7449436175) (lf 7449436175)) (node (lf 134705007206549) (lf 14966784056) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974385) (lf 792723705108496420) (lf 1974385) (lf 1974385))) (node (node (lf 14228299922) (lf 107214598930476) (lf 14228299922) (lf 14228299922)) (node (lf 136901614297257) (lf 1080963977670688812) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403)) (node (lf 16712130743) (lf 6789149506826970382372) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1144046258962284656) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 8560136018197622521894) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4899020807) (lf 3539279) (lf 8781496956978144444472) (lf 4899020807)) (node (lf 59927477723179) (lf 9372062961325334003728) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197523471) (lf 14966587540) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 828759098391986224) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695639569) (lf 8855211866882985787432) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038938879508502) (lf 630578719991365640) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 11141382182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 153937533927446) (lf 116561320263764) (lf 153937533927446) (lf 153937533927446)) (node (lf 16845791403) (lf 9150503889449974857772) (lf 16845791403) (lf 16845791403)) (node (lf 15101305045) (lf 1044916486806503436) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554745) (lf 6567833613938326896676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486322021408760414342) (lf 6198817656675055681552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 8855446071655795523656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 130851279847436) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 8707664936990316838954) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 6789203556619568693296) (lf 1597573)) (node (lf 57728186064937) (lf 819749699845455888) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 9298113889528636407886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 96766553096206) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3162467) (lf 130854501072956) (lf 2885787659)) (node (lf 103915728511141) (lf 9297933719155262193694) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523123217) (lf 122606553006116) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127393965) (lf 1098979474081218616) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389073414974177288) (lf 1135014318145765392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094058533) (lf 7822338313941447966760) (lf 4094058533) (lf 4094058533)) (node (lf 729173) (lf 6125057697579801018376) (lf 729173) (lf 729173)) (node (lf 7852679253) (lf 846774597218435122) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960965571011592206) (lf 927853686511222860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089151) (lf 954873084379824200) (lf 2089151) (lf 2089151)) (node (lf 123709958095064) (lf 6936714439023520940044) (lf 123709958095064) (lf 123709958095064)) (node (lf 17114816755) (lf 8560136017098110894116) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 103365904662576) (lf 4630618117)) (node (lf 101716168319113) (lf 7527172381168909221904) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 9372026969911710318676) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 107762878152772) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3020038157) (lf 3457393) (lf 129757942218856) (lf 3020038157)) (node (lf 7449485355) (lf 7822338308443889827870) (lf 7449485355) (lf 7449485355)) (node (lf 696403) (lf 1004403883784994864) (lf 696403) (lf 696403)) (node (lf 8523735119) (lf 1212496) (lf 8523735119) (lf 8523735119))) (node (node (lf 792721505079378060) (lf 1135014319085289502) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 7010591510958326464662) (lf 9371954888128416448552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 93467615510536) (lf 761883) (lf 761883)) (node (lf 1135043461982863572) (lf 13154648132) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 123156108132496) (lf 1080980466318344227) (lf 123156108132496) (lf 123156108132496)) (node (lf 12685025441) (lf 1144027567264612430) (lf 12685025441) (lf 12685025441)) (node (lf 1990891) (lf 792710505600253964) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 93469628776486) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 8707691962986127622194) (lf 9597689991)) (node (lf 11611234443) (lf 8265096187314162008080) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 1004399483054063624) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 846767999343362086) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600015) (lf 9371954882630858309662) (lf 7449600015) (lf 7449600015)) (node (lf 9003002018649834406036) (lf 14966816828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 90170691551268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188435) (lf 1008900885470511148) (lf 188435) (lf 188435)) (node (lf 12819341467) (lf 7527172396562072010796) (lf 12819341467) (lf 12819341467)) (node (lf 9224371956932425629850) (lf 129751499767816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783927) (lf 8560036937906308562980) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026915284316102818) (lf 1135030264486920288) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412128261) (lf 7600977402648716738632) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 9002857861673805905932) (lf 15906709733) (lf 15906709733)) (node (lf 115457101795695841518534718) (lf 11140726822) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 8707746009480191049784) (lf 40134926016521)) (node (lf 59926672416805) (lf 7379454321087469649950) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 129757338566764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 1044931880506163248) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 900819992307105832) (lf 11879686289) (lf 11879686289)) (node (lf 2023641) (lf 78074452492296) (lf 2023641) (lf 2023641)) (node (lf 132507124990184) (lf 882798996190953514) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 253979) (lf 131953610063939) (lf 253979) (lf 253979)) (node (lf 1126004373065121946) (lf 8855364991469339918380) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 16980353237) (lf 9933258764) (lf 16980353237) (lf 16980353237)) (node (lf 136904835801273) (lf 792723699739787300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 9372062992111659581512) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 9933275150) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 9002839863767970807850) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 6936804530807277813808) (lf 1597575)) (node (lf 101716168335525) (lf 8855211853688846254096) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 9298167932724164952142) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 882783597659455502) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403029131) (lf 3178857) (lf 127556100358206) (lf 10403029131)) (node (lf 103915460010125) (lf 927841589400289310) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 14966620196) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 1044938477575929916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724190736521) (lf 878296495940796446) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236857) (lf 9298077839840896450600) (lf 7852236857) (lf 7852236857)) (node (lf 8120901705) (lf 90169080578056) (lf 8120901705) (lf 8120901705)) (node (lf 8121131093) (lf 846777895753318456) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615247) (lf 1117004865827602467) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819292319) (lf 1135017069474971720) (lf 12819292319) (lf 12819292319)) (node (lf 123709958062240) (lf 6272640659568023879692) (lf 123709958062240) (lf 123709958062240)) (node (lf 2056427) (lf 104464611000356) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 1062946276331094064) (lf 11074084997)) (node (lf 128105521225897) (lf 9150485859658302554128) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893197963) (lf 9150666047623862812768) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 130852622336110) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5167751181) (lf 3211639) (lf 5167751181) (lf 5167751181)) (node (lf 4228259855) (lf 9371864810638310735902) (lf 4228259855) (lf 4228259855)) (node (lf 1990867) (lf 14161412144) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 15570468968) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10109185075051814371347) (lf 107214598897704) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 9076653868811560468630) (lf 9298275998224501112872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 96766150443016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 1099005863165591656) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 1135023662652096547) (lf 417827) (lf 417827)) (node (lf 104466222612640) (lf 1135023666544738388) (lf 104466222612640) (lf 104466222612640)) (node (lf 1990819) (lf 9002803818478277361676) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703836) (lf 8560081975002093977638) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 103366038880306) (lf 10134610055)) (node (lf 26941055131685) (lf 8855446040869469945872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 122606285062156) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 792727002838073386) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080514063) (lf 3473789) (lf 2080514063) (lf 2080514063)) (node (lf 3288702993) (lf 9298275992726942973982) (lf 3288702993) (lf 3288702993)) (node (lf 974937) (lf 16376389748) (lf 974937) (lf 974937)) (node (lf 62129722695729) (lf 11007164452) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159251) (lf 1135001672419401772) (lf 12282159251) (lf 12282159251)) (node (lf 16845873331) (lf 8855337969871575646252) (lf 16845873331) (lf 16845873331)) (node (lf 8389402717) (lf 87970863480844) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 6789167521225479897124) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1368103) (lf 1117024657037197379) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7822347338732888768584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 882782498147827724) (lf 16443613413) (lf 16443613413)) (node (lf 1148553160883421374) (lf 6789194546121779052586) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 127555697705016) (lf 110510650499207)) (node (lf 33538124849165) (lf 8855193846986918133790) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 122607493185586) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 11812372528) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394254614662) (lf 927848735286345744) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16174686377) (lf 1008906383364194344) (lf 16174686377) (lf 16174686377)) (node (lf 1728663) (lf 828743704423890952) (lf 1728663) (lf 1728663)) (node (lf 132506990739632) (lf 1098971778305130538) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10671579275) (lf 138550679928867) (lf 10671579275) (lf 10671579275)) (node (lf 499757) (lf 9150539918246993887276) (lf 499757) (lf 499757)) (node (lf 778319) (lf 792721504743063564) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 96768029491236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786663433) (lf 9371657637358869921808) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 8265096220299510841420) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 792721504877281294) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 8560136020396645777450) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 8707691961886615994416) (lf 1335443)) (node (lf 97318121824393) (lf 900819990696493072) (lf 97318121824393) (lf 97318121824393)) (node (lf 972888033719779464) (lf 9372062995410194464846) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835915977) (lf 134149948997646) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3342697) (lf 130855037943876) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1116992773750194206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 1004399485335765034) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 12617678908) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97317584773263) (lf 918841536971112478) (lf 97317584773263) (lf 97317584773263)) (node (lf 1387172460931514404) (lf 8265096200508301541416) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 14564368585) (lf 8560036922513145774088) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 12349341752) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140627843104918) (lf 1144026466477916236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819341497) (lf 1117004869988712524) (lf 12819341497) (lf 12819341497)) (node (lf 1892581) (lf 6789167508031340363788) (lf 1892581) (lf 1892581)) (node (lf 68727329366077) (lf 127554355527716) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 8781695110963702595632) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 8855355968876922372112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 9372063005305799114848) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 792723704303190052) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 2886000655) (lf 8265096195010743402526) (lf 2886000655) (lf 2886000655)) (node (lf 12544308438262711230546) (lf 14966734898) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1080995317913796814) (lf 15973122158) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 12013723795) (lf 12013723795)) (node (lf 991289) (lf 918834391085056044) (lf 991289) (lf 991289)) (node (lf 2056413) (lf 101164197019656) (lf 2056413) (lf 2056413)) (node (lf 13798732086666477846630) (lf 15973220462) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1135030263614505056) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8707664920497642422284) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 7010591501604692099110) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 134152364916786) (lf 13356032135)) (node (lf 33538124898341) (lf 9150666003643397701648) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 1004406080392364044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722712141) (lf 1044928581971279914) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 7379472340983537303592) (lf 7583703057) (lf 7583703057)) (node (lf 778263) (lf 6124949611188743929864) (lf 778263) (lf 778263)) (node (lf 13577312605488510992432) (lf 828753601639153702) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 819742003734659206) (lf 113261912809550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259547) (lf 7600977387255553949740) (lf 12819259547) (lf 12819259547)) (node (lf 761941) (lf 801722106928054284) (lf 761941) (lf 761941)) (node (lf 113643491687329514818043960) (lf 8560054952304818077732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005875298439) (lf 1135043458626453624) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 8265096218100487585864) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 9395896332) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 8707655929791062081578) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 134152767569976) (lf 110512261177481)) (node (lf 97318390292645) (lf 819749700784979998) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998018190) (lf 1004393987374891044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057823949) (lf 1098976175546335282) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1144014372185554984) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 738678308946083848) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 846773497706807344) (lf 16443662515) (lf 16443662515))) (node (node (lf 156134677889036) (lf 139651064447102) (lf 156134677889036) (lf 156134677889036)) (node (lf 1548461) (lf 9150593961442522431532) (lf 1548461) (lf 1548461)) (node (lf 1827023) (lf 1044923083876270092) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 9002812838871671652388) (lf 8523849851) (lf 8523849851))) (node (node (lf 57727112241161) (lf 7527028265980833103888) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 9371900864724097204300) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 10738581518) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391763) (lf 104465013653546) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 1138821) (lf 3473689) (lf 9003074050948594499626) (lf 1138821)) (node (lf 57728185999397) (lf 9150341744470226436112) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 9150666036628746534988) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 6936741461720796839950) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294115631238) (lf 3490145) (lf 12617121852) (lf 900812294115631238)) (node (lf 103915460059277) (lf 8264916051025648255006) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 950362886474530852) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 101165002522680) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 1134986279256350736) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094107699) (lf 9150485872852442087464) (lf 4094107699) (lf 4094107699)) (node (lf 6510288981) (lf 846764700003172360) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 1098975076840013872) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 156136825651212) (lf 1117002671837872200) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523341855) (lf 9298276000423524368428) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 6493992581253686394892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 9002839860469435924516) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 8707709976285125509168) (lf 2483101701)) (node (lf 101716705222821) (lf 1116992772810670096) (lf 101716705222821) (lf 101716705222821)) (node (lf 1663051) (lf 9371954912317672259668) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 97867273502770) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140957195) (lf 3342701) (lf 15972810832) (lf 1140957195)) (node (lf 3288686631) (lf 9150485867354883948574) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192721) (lf 14161362986) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960527) (lf 1098986071150985284) (lf 7449960527) (lf 7449960527))) (node (node (lf 6493974569610265067656) (lf 1080971123556745246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101717107859607) (lf 8855446054063609479208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454554312) (lf 7010528434717234380808) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664461525) (lf 12617777212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123705863954577) (lf 1135020368882270286) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819243169) (lf 1080977172481310798) (lf 12819243169) (lf 12819243169)) (node (lf 1925351) (lf 6789194529629104635916) (lf 1925351) (lf 1925351)) (node (lf 14020088509751603462204) (lf 6494019617145101828134) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1105927) (lf 3178821) (lf 130853695766576) (lf 1105927)) (node (lf 1400875) (lf 8855364976076177129488) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 9372081032898448162936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1098968478964940836) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228177935) (lf 8855446048566051340318) (lf 4228177935) (lf 4228177935)) (node (lf 134704470204565) (lf 116011093852220) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 801730904363253796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558232961156) (lf 918841537910636588) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622825) (lf 1116992774689718316) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 1044909887320621064) (lf 2056395) (lf 2056395)) (node (lf 17114783987) (lf 6936723459416915230756) (lf 17114783987) (lf 17114783987))) (node (node (lf 95119098552453) (lf 1135030259721961507) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1135043457754038392) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 9002839847275296391180) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902398014) (lf 103365233573926) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1140924421) (lf 3211601) (lf 9002857885863061717048) (lf 1140924421)) (node (lf 59926403964941) (lf 9372080975723843518480) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 122608701046852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 846773496901500976) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955787) (lf 878288798419763216) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124826914660876304) (lf 9150359772062875484200) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777875) (lf 8559919828922833928200) (lf 1777875) (lf 1777875)) (node (lf 132507192107185) (lf 792727003643379754) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056277933637640) (lf 123158390030432) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 855787295240175770) (lf 9298077842039919706156) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 1062930885316018188) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456441) (lf 6789194542823244169252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035927981061849222) (lf 6346391609265000529936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 9150593976835685220424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 134149814779916) (lf 7986864231) (lf 7986864231)) (node (lf 3211529) (lf 97867943788586) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 8707664940288851722288) (lf 1138823)) (node (lf 57727649128457) (lf 7379472327789397770256) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 9371900865823608832078) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 101164599672846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812062219) (lf 3195235) (lf 134153036005436) (lf 1812062219)) (node (lf 97318390243469) (lf 9371720695450234617886) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1044957720103157796) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 12349243448) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389090457605750796) (lf 1144021517400522768) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852236851) (lf 8265060171711282511912) (lf 7852236851) (lf 7852236851)) (node (lf 6510288969) (lf 6493992579054663139336) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 1044932980823097394) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613777399830) (lf 954875284275494988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 1008916279908368456) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764448) (lf 8707601870102859120652) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816747) (lf 8707709969688055742500) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 104465416306736) (lf 4630814725)) (node (lf 128105521160357) (lf 7822320286348798918672) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 9298276022413756923988) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 10738630736) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5167521805) (lf 3482023) (lf 134155988795496) (lf 5167521805)) (node (lf 4228259879) (lf 8855355976573503766558) (lf 4228259879) (lf 4228259879)) (node (lf 679955) (lf 950362887279837232) (lf 679955) (lf 679955)) (node (lf 140203907735787) (lf 1062977065341255784) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792721505079378056) (lf 1144021518340046878) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 9076653869361651925158) (lf 9150666016837537234984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 6936768480020026228744) (lf 1007691) (lf 1007691)) (node (lf 1117027414004498644) (lf 129753110380624) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 303139) (lf 1080980466318344259) (lf 303139) (lf 303139)) (node (lf 12416589985) (lf 1008922876978135124) (lf 12416589985) (lf 12416589985)) (node (lf 1925315) (lf 8560081960708442816524) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 6789194543922755797030) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 15772000427) (lf 9150539902853831098384) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 1004403881100640264) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 1044926382948024358) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11142328842870677880846) (lf 9150666011339979096094) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 9002984002601856041108) (lf 14966833214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 1044925284241702948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253975) (lf 1008913530458210348) (lf 253975) (lf 253975)) (node (lf 16845889725) (lf 7600959372857044434988) (lf 16845889725) (lf 16845889725)) (node (lf 1810525) (lf 720654015100207116) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943))) (node (node (lf 8412490009117514285188) (lf 1144037461594194016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 7822338331533634011208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 103363488743436) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 127554489745446) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4899282953) (lf 3424597) (lf 1071957873766563896) (lf 4899282953)) (node (lf 33538393350157) (lf 7527028273677414498334) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 1728660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 1062946279015678000) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927820697673220230) (lf 918813493921341456) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16174686381) (lf 918834390816620584) (lf 16174686381) (lf 16174686381)) (node (lf 1777815) (lf 87970863448072) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587504) (lf 93469226434602) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 221203) (lf 131954483052656) (lf 221203) (lf 221203)) (node (lf 1126003272882405530) (lf 9298086849239174463532) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16980353229) (lf 738678309214519308) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 8560081973902582349860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 22542605918217) (lf 8264852992934283558928) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 9372081006510169096264) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 738678309348737038) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 101166478721066) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 7010591507102250238000) (lf 1204363)) (node (lf 92919941079177) (lf 9150359758868735950864) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 9371954909019137376334) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 1071934784022380558) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3211625) (lf 129755123646526) (lf 11476770955)) (node (lf 130304812884133) (lf 954863187164561438) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418185) (lf 1004399485067329574) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 1062952876085444668) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520417992845) (lf 100066498166814) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852204069) (lf 9371864816135868874792) (lf 7852204069) (lf 7852204069)) (node (lf 729161) (lf 6272640657369000624136) (lf 729161) (lf 729161)) (node (lf 8389566565) (lf 1044936279357980728) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357582479) (lf 1117004865827602499) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325175) (lf 954875283403079756) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 6494001588452941152268) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 1044925280483409956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 1071953475720052784) (lf 13221568645)) (node (lf 128104984289417) (lf 9298059812248247402512) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634004080183119200394) (lf 9298240000213807661152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 134151157219444) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600049) (lf 8855364983772758523934) (lf 7449600049) (lf 7449600049)) (node (lf 1728659) (lf 14966718512) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 1071986463619268716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 900812289282998307) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9372062974519473537064) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 6936804508817045258248) (lf 1827037) (lf 1827037)) (node (lf 8523817079) (lf 15570567272) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351843) (lf 1135023662652096579) (lf 1351843) (lf 1351843)) (node (lf 104466222547104) (lf 1144030865799495764) (lf 104466222547104) (lf 104466222547104)) (node (lf 8929278100447367282850) (lf 96766418878476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548161054703804) (lf 96768163708966) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 104465550524466) (lf 11208351879)) (node (lf 33538393350187) (lf 9150593946049359642640) (lf 33538393350187) (lf 33538393350187)) (node (lf 990904631520952460) (lf 1004392886252634124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 828755799857102890) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 9372062969021915398174) (lf 7583703085) (lf 7583703085)) (node (lf 729111) (lf 666609719791681544) (lf 729111) (lf 729111)) (node (lf 62129722499121) (lf 765703206855852070) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 1135014320024813612) (lf 10671546503) (lf 10671546503)) (node (lf 12684976283) (lf 9150485875051465343020) (lf 12684976283) (lf 12684976283)) (node (lf 794717) (lf 738671712144752652) (lf 794717) (lf 794717)) (node (lf 66528306077753) (lf 6936741473815424745508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10847144904496058220550) (lf 1117024662070427760) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747322053) (lf 8265069196502723313736) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 9002893890470824935436) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 6936768498711723900970) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92918464454789) (lf 3424599) (lf 9003074058645175894072) (lf 92918464454789)) (node (lf 59927477723173) (lf 9150341752166807830558) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 122607895838776) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127639725) (lf 828760197903614002) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 954852740864573456) (lf 1187857) (lf 1187857)) (node (lf 132503030800529) (lf 1080963977402253352) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 846758102933405704) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 11409817642) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302683) (lf 138550680248444) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 9298113870836938735660) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 846764700271607820) (lf 1040479) (lf 1040479)) (node (lf 1121531562716496056) (lf 6789203550022498926628) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57727649128487) (lf 6346436645261274316816) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 8855392030659290234956) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 828750301896310798) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 8707709972986590625834) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597587) (lf 3473695) (lf 9002839867066505691184) (lf 1597587)) (node (lf 128104984289447) (lf 918834389206007824) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044945627757707400) (lf 9372081009808703979598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915945) (lf 90170692108324) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 3178861) (lf 1062977062656868432) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1135007172259708958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418129) (lf 1004406082405629994) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 1062953975597072446) (lf 8523751535) (lf 8523751535))) (node (node (lf 88520417976457) (lf 927848736225869854) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 8855392010868080934952) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 91268592222216) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 103364831084604) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843104910) (lf 1144026468625399884) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819341489) (lf 1135019268498227276) (lf 12819341489) (lf 12819341489)) (node (lf 1925349) (lf 6936741460621285212172) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 9003074047650059616292) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 127555160834096) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 9150503874056812068880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162573) (lf 9372081019704308629600) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 801730903557947428) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449436199) (lf 8855392005370522796062) (lf 7449436199) (lf 7449436199)) (node (lf 134704738771141) (lf 1044957721445335096) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788374734) (lf 16375775348) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013756563) (lf 1134999473395925027) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 927841590339813420) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 8560136001704948105224) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 16375873652) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351717) (lf 1117015860944044067) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1144037462869262432) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9002812825677532119052) (lf 7047258181) (lf 7047258181)) (node (lf 1139544861982818492) (lf 8560118003799113007142) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 7010609525898806263864) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 9298239956233342550032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 1062972117002059788) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478797) (lf 1062942980480794666) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941055115281) (lf 7600833269868454576168) (lf 26941055115281) (lf 26941055115281)) (node (lf 974919) (lf 6493884492663606050824) (lf 974919) (lf 974919)) (node (lf 13577312605488510795824) (lf 1062940782262845478) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825393673) (lf 113262785380430) (lf 3825393673) (lf 3825393673)) (node (lf 16845889715) (lf 7822338316140471222316) (lf 16845889715) (lf 16845889715)) (node (lf 8389369933) (lf 828743704692326412) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543862660726840) (lf 8707628904894762926116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 819747502366670982) (lf 1144050655733727352) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377247941) (lf 9150539933640156676168) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 9002803834970951778346) (lf 3326211) (lf 3326211)))) (node (node (node (lf 756683911430455428) (lf 3375457) (lf 104466221613116) (lf 756683911430455428)) (node (lf 97318390292621) (lf 7379472335485979164702) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 1004396186398179364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 11946590258) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 1116971880478433296) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 7527172394363048755240) (lf 12282388627) (lf 12282388627)) (node (lf 1630359) (lf 747685508200841224) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 96767761317936) (lf 16577880243) (lf 16577880243))) (node (node (lf 156136825372684) (lf 918844288233209928) (lf 156136825372684) (lf 156136825372684)) (node (lf 2072765) (lf 9298167914032467279916) (lf 2072765) (lf 2072765)) (node (lf 2089183) (lf 1062937482385784844) (lf 2089183) (lf 2089183)) (node (lf 8523833459) (lf 97867541135396) (lf 8523833459) (lf 8523833459))) (node (node (lf 31339370061861) (lf 7600815242275805528080) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 8855446073854818779212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 6272631653468280750094) (lf 1908841) (lf 1908841)) (node (lf 3424531) (lf 8707746001783609655338) (lf 3424531) (lf 3424531)))))))
set_option maxRecDepth 524288 in
private def p37051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2260ab83f90a05021e0438005011146b631191aca40b15e406a8192a407032c0578dcea40301ac206486f90de46fc57551b5895a46d28ffc7770b9e1cc28f9c6af0d6616da8e0c5772381474646e887ea39316041c78159033947062c4887f11ba206446d91c08b2315ec2c851c58a1a12b48e251b78a4a18b43bb486fa39229a48e88ae10e0a21bc8f98ae30af646dc8d9837915d147f643f91fb91ba236a8e3c4ad0e0a471a437d1c914d24744570870510dd47e631686f490df15dc43791cb15c521be0b6855d095a06ac4fb850d029e12f4436886f11a222fc40d8803102206340b191e781f205fa8e4d1d115c212b438291e703522b8c2a891c8a3ef1e2c8fac56f0d021eea8f9d1d115c247c638291caa3df05dc2c090c506d6054c0ac8304a3cf479c2c090c502b22b6a8f3c39515b547463918ae923a22b8c3be85770e0a0de48f351ed870e063a8f3c55523cd47463918ae90e0a47428f5c39502b243128e8c3790ac615ec3be8591035229a40b691d0a3d31df48e8c18123a220528f3c7a3119e234444091e2a3cb18b437951e38a2616222c8c51f0aca16428f0c69f0f91477e2bd91b6a3bb0fd421151dba1da1e8a8ecc8d1119d475e87c84bca3ab234c8e684bca3a721cc8e8c88911ae1e8a8d9c55d095a05b48d9850d0979104e20991cf90da234442851cd917e21ba8e5c55d095a472628391c7897a43e486151c5897a05948e1c86d11a2200a8e0c18f09c61f1a8dfc7910e8215fc3e8839715b546f63c88741237715fc1c687d0a37321b4468881aa36f148c8d151b5897a46ce43788bf102206028d8c5eb0f9d46be3d1858921db43b446751ad8e8215fc30b85b70f1e1abc3e751ab8e361c842db4821911220828d4c7450ee5469e8778180a34b234440751a38ad216428d0c5010ee5467e3ad919d910e2224461519b8afe1d043e851998efa1e8a8cbc1811032237440651958af61a628c9c51f0ee546461f7840c838b00bc0e2518f8ad60f5c265518d812e448a8c5c5fb0bf2140a8c4c6530d75461e3c8874d0fa143f60dc85fb21f9461601c80cca307230c8c0c889101145fe04b80c4a2fb173431b517b8b9e18da8bcc5cd0d25229e08c80c4904f229c41351518be245428bbc7af0baa1a5a8bac5f70d75033e17c80cb8196001c06751738a4a140a895c5f70ca644ac0f351718bb61caa8b7c5f1043e44ea8b6c0eb00aa140a887c4eb09da443a8b5c5eb0d7545a62b284cca2cf1d148b2c5250c661dd28b1c09d04a1112e2a68095089603328b0c1bd0dfa0c12426c87d1099457e4178824a2bb1134229854ca2b704ec8acc0390281455e2f685b69a530aac69451558a3a140a882d1050c7143f602e81e48ef3010487e47718ee213b43bc4899916e22628a9c17b02f200828a8c05703cd1fbe46587eea29f15bc3dc514d87221aea8a5c5ad0d751f663ec8002a293015c12885a703cd451e0bc836aa28b17643485143916e228a85dc1b72175202e0b387e38fc6202a3dfc59b113e231c44647b78f6e14f43df43eb877e0faa8a0c05d0a0544fe2f58638a27b17ac31b4295836e00ec14a81caa277015c0f148a7919620e23f0c7e1114d20be463882e912706dc02185df03a120c644f866a8fb71f6c4184835906a166c3f0889288eb0f0402c84750bea0ffa89cc6490c9615320eec5b7004207742db80210e9e44de0ad8332a26b06dc2ee86fd03a60024182512d842606dc89a81cf0b3a167c8965135800a001c0f185a704a144ce3268250a2630efc02185df07cd44be1df80430bbe0fa2896c1e32257003c128445f89de0cca22cc45f0a761162894c8b71095449e0db80430bbe073a892c8a3105322dc41451238ca60942419c66b1066231c44f46998aca146c2c746958d2a167c34c51218fe6447e46e8818a23b174431a511b8bae1ed2079c2d1022103c6078800f01e5446637e872e9a63293c38c8a629a4f42bc85886c72165345e6988d171a420abc6934d319a62346c1548d189a630aec1538d30a22f028c2a651158b6e1ad434951138bee444632386c2a21f15ec3e7854708ed18fe31f8a6d154e181c552510d915e2152885c57b0a42163a31fc63f14ee181453a463f8c12182c567463d8c7e167431e4d1383ee07ac68951098af6148c2c850e38af6438a870c57d21c1441e04b827f0189441620b84150a05440e32986bca2031e543c985b6a1ff43340d1817582ea0082212c3f707f2079a20fc42509d6107a87ec3bf098e176c1f550fb8ca2193c2a650f991021856468886c8c2718542cb8612a1ef157425d90f582fe43ce43788bf102143c62ab817f0b0e43be40790ed91a22202875c429088943a60db81b90481439e290857b21be14ec2c644dd89c613743e350e58afa0fd4871c42d08f143861fa847ca1bf0fd486ec57b08f1436e3c887d2a1b315942b48ac2a1af15ec2b3858ca1ab1e2c3de46c1885a115235fc6c10b4e1afa869c16721a3206446e8800a19f1f1c433c8211112238a255c6550a990da620283d109562124465886686cf0da42a58366a19b054c0b981a2a197173c31a50c98d0e16da863c6770d1216da862c1770339430e2b985070aa21622860c573094e144c2c550bf8aa615cc24e80998a26161204ac0950132153285ec5b10b3e42ee01f81d2a17304ec18250b7835e071285ac039018d) (ReplayFast.packedGroup 6 0x1c3c939926da4da1d72070c0dd01c20082939c5190ac649ca953c519067e01bc30592a6a36b158c1bc91b48b1315cc2c452cf8a320cfc305875f118622244048160a59b0e1c86752cb8a320cfc037860b2307059c8c1875ea593159c22a48cf8e6e1df42b183790e22233c3d152c791761d62956c5792559491e0db92468f131e243c385b690a722fc42952c5a44a0582960c67b2581205e4228816a58715a42c64a0f80de283a953d2a702cd4b0633785b6a57f15a493252bd89022d828d1c57b23454aee8ce875ea57302bc67451c1a382135c95bc4d5219d4ad60578d7aa56702fc01044bb895a12ea958c0af03054abe057849d1bb94ab60a7818ea557157438a91c4a55315748e2406d80da044a953c4e30ebd4a963239266a54721843f94adf8ac22b7a950d2791701133628f84cca53f1c143918b71253b15748da529b8eee17bc28152998e821dca8f5c57f23d62d0a3eec00310fa1f7294bc55702da48e62bc9238a24706ec8915295829e0592949c06902cd4a4650d80af16d14a3e50680af16794a3619d875ea51712b438a84bc8ff721143fd52898ad24a1e291858d8af61632430c8dd10c14a16019807ea4fb00c406251338ad2164a0b4c1bb226505860b484d702c1484e299852b0301133625884cca34312b428587150aba12f28c7c4b12425461e0578487021d2ba6258918e95cf16041ca9186915b22bc4564adb89de4682534c56f0d021ed246dc7430c2e1dba266c723099921be2868164903315bc3dd432f91b60cbc0d48a6902da053c4378ae70a3220641bf8ae9067a22e2467c75b0d331a64467481995b6206493e48b98ac62b7490381649033236c19781a914d2053c4378ae70e6e206445c8ae8a19f15dc86748b9867a1c44407481991b60cbc0d48a690ad21e2c3dc83871031203e28c880e90331c140a7886f15ce146439b85771032237445c9281867a1d6a575c5190ac612b438784bd15c749b43ad48db865e2b6c46d83a115c64a0c5754ae391b62b8c4378ae706fe4a0246dcadb11b649f2941c57f230d236e4378ae715c6236c940cae9199f1df44984ae58b0205640bb81a292630de438891ae91b72b8c4378ae70a2215cc2ab8589110e2224461893111b52b8627f84fd066124c63c58adb071221bc573873715c61444498838714d216040ac817703460db404e82510c9a0cf43ad919f0e0a2b842b687bc95bf02bc0bf48db95b60e24667886f15ce2b8c2b985110aae162443f88dd11b62b8c2b9886f15ce1cdc3e588871112230c356869f15be2b94941928114d14a0e4378ae70e6e2b8c2b9814f10314a063c58adb07122b8c4378ae70a2224c40ac817703460db4073833d04a21d6c33787050f6d49fe216854ca4fb2bac93cc57f23d5467e28890c30e2a467a919c5730aaa1df491948199032236c0c785330f8d21b62ad886c901f05948c1875a865f203c56d886f15ce21cc534816d24f22ba42b1832f06e61c4493791e915d549be1c4857b230d1a6646888ba865f203c2bd926f0d322b82196c32d0a020cba937cadb10e629a40a7927915d2158c1c4886f15ce1c3c93791c4a4f7205444488d690db1df439b84ad0a161c3c436527995b621cc5348389101e15ec8d1856906fe146c8df83b515c21c1419b92778aba053c8e250cfa19e063a938c74d24b715fc92d480f95c621bc57385110ae6155c2c4888111a2203c56d887314d205b49388add15d149d629e853f06d549ce256870f097949c6571857315b621cc534814f06fe0e24914926f866e0ed28f5c397230d21ce2c091ea8b2715ec2c9486d897a21b443988d1111222ec46f88d70eb21f14363879ea4db185445d51af8ae614442aa91aea4d722ec3ad51d7895a1544861871523ad49a68fd88b8a4cf1d1c3a585b6a4cb15ec290858ca4c70c34764526191c2218e4578862a4bf1c3c8e2525d8e0a46fa92dc7850fa149660358166a4af13f421052558ad246fa929c37f076d492e28885570b1148ce3e391fd0b1143162c08399218948c628a922b8c0a1d7a8f0c577070e47822c2c50f0942161290ec0e521c947b625a854c93ef17c431c486fa45621bc4fb9232a37f0dfc90e4add86f206024fbd1bf15d615dc4fb8a69247a053c0b691bf15d615dc8f649f790de48ac3b885ff0aae46fc575857723c6220c45f8853100a48c492581a513ee144c2928add00d6128c928c411249f13840b1524ba45621bc919924b14d2053c0b691bf15d615dc2ab91e323db21fc46e881923d949360358162a4974904915886f0ee64926277923ea48f174c0e6523f8b0248fa922c1730041490e28784a30b0d490627c8501247f0e2c86244cd8ada133291ec55723c548ee34f86e0a2d312c48b45239a3c6053c445818f1047211441152379e2a3c9418b8ecaa46b159c2c7523395c6148c918c7730e8a2b6a917c54b0f7148b618c8f7ea4570d0c56d52298aae144c8f1922782ca48964419223917e2012910c6632161487e3a1873f0b6d48763c587b8a43715fc1c9819d0a961f428e8d1d110311e3e3c7878d0b6d486601c8141002e033290bc4b10ad6133290ac4b10999484e1eb84c8a42312c4264520f9112221a906c3ef0a1e12242ba85550b123f3481c887f05622374430846ca417191c3729178a4130604903d1a5100543460b6814f232e063a1fcd0d102c9)) (q (ReplayFast.packedGroup 6 0x4eb6028823ca75714842ca53a9a34a05fa912d22525d14e9e0579366a74b053c0b69388a74703e444e53a191024e7e30a91b4a73b18bc3b84413878e156420984ba95c72b8c25e539b8e0a12f29ccc03d07cd4e5e38090b8a72b119c93087c4a727234412253918a02067297bd2f709794e3e429840ca36b156c8da538d8a8e11729c5c7450eed0f6e28e872507b648429c4c0d503194e1e223885b10254e1619e8160a7070134040536d8efa1cdc9b653778cc64dda9c0c39926f14dfe040937d802205029bdc77d10a94de63c887d0a6ef02bc6f1537590c6207a87fc4bd02c61c1427090fea6e71df43e25371867a05949b7c4e30eb54db634e87c4a6d700dc0188458a6d3151c22d8455007a0fa29b3c561234a21640bf853108894d9601c80c4a38746848e18160a6c321848fd9360a6c7468438a8ae2a6c3119c9afc52f0f8901ee03d83dd08394d7619e8715101d4d6e28c935a81e70344079535b867a233a9acc77d26af1cdc3e2535581aa0e1c0c988670f8d4d4e00b8140a6a30274891534f89c210329a6c6590dbd4d2e39b87c6a69343ec2398436a68f0fd423c48db91b61e243dc53458bb60faa9a1c43108ad4d061f784688c1b18343ff8896a67f034499ec2dd02214cee2ea8690a67310bc2a6533785ee01f43188131025e107c01e88bf812603320adc15b117d20864108192a6574cac43550f58ac643d49395335870e4a5a999c14f02da0632998c17703454cbe2ab858902da4cb643f932ba23e0632994c07d264f149431991dca64b18544408588a64712ec30a88810b0d4c860a98020a63f1cdc98ec77d0f8d4c6e90987a2a633198c36f524b8a4a18cc9258420a62f01840b153158e6a17fc3ba53138bb60f9a399c3c71d451cb639985a10e5949ae286870f0ab612f48e2861509c649aa988c5230b29209e85b882705cd4c3e2988468a1f3161c87c84bca39f473c206530d8bee079a985c6590f6d4c263c287d2a60f1f7443b5305a55a208447193038d3e1f2a980c74d0fa14bfe28c8164a5fb18c420f52fb910218548d052f98a3249cc97bd1c302c544de0ec9136a5eb159428d858ca59b1cdc3be92cca5e71c1426852f18086177c0e952efa33a162a976c42908cd4bae8d28890a5d3155c973524b89fa1dd2921c775078a17fc2055229a25648428a4c4fd0eed44ae02083e6a22b196422d50ffa5ba104287bc52321ad43c6319841ea1a322f43794d138c5a2b761fa841a91bb489440448d1806600dc265405382b6014c28148cb87be4842464c3d7118f0fd420e48bf82aa00820b3c57502cd22f6323911486d30ef41b448b78ae648a245ac57921a122be2c090fe914312b487b489d8ae643c2448c56315b9223e2b99242838b172c0e2488d8ae6492a044c581011122260dd914890fb06ec895484583ea344a0c8c5790321162e2b9858a849706cc12543d1877a0f421e9c3bd07a50f3e1de83ce87ab0ef41ea44698aea11a225ec4ad09791f1e2bb87c6831b15e40c641938af2064a3e4c5770f911f162bb87c48f9b15dc3e6446f8aea11ba236c57508d9119e2ba846688d715d42354841908a21023fcc8890ff1205644488148fd322dc3f4478391961e0a3ffc8cb0ffd2126465884890f7232c450485b915e216a3fbc8af0fed139645f84e4826b22fc09a4879917e22f23fec8d10ff91f7e46887de90b3234442c483f91a220fa29ac8dd0a6920de46e88369087210c44e484f9086213a3f5c87d0fd5166e463859a8fb3231c3ec478391921e0a39ec8b50e79166e446859a90ef22442cd47ff911e166a29ac8790a691ff643d853489cb21dc27241358ffe04d23efc7fd0269000e3ef800283af17940d8c1b103ad16162b98584831f15e40c752e78a26161e2b98586a5cb1bf409e83210609463e28e856b231d1f2e2bb87caa36315fc8d852e38356164a8a8c1b922a1458e0dd9162a2cf0d148b3513b837244ea8c6c1bb231944662ee9118884b06e421250db8afe436a0e9c1b703a507460db81d087c70efc1f143e9877e0fa2381c4b50e0507360db81cc839f06dc0e741cb836e072a0f2c1b903c9079e0dc81e68b1f15ec2c741e38372078a0f0c1b903c1077e0dc81de89a312c426844cb8962132a267c4b1099d10de1e1843687cb0efc1f243e7877e0f9a23cc57d08f116562bd859487ff0f041ff42518376094223dc57d08f511de2be847688fb15f423e447f8afa11fa3ebc57f0fad1f3e2bf87ce8fa715fc3e94305837a0c1285cc1bd217106862c081a0833b16040ce419f8b02067a3e8c57f0fa11f562bf87d4a5c3148491a4ae5872a2b928cdc785233549c61c89270a2df06e48b7512d84fa44b296fc52121ad43362c090cca5bb17fc3b841a38b02068a96dc38525594b661fb850282cf063429884688133144c2b98167244a026296bc42d08b5202e405888aa5ab49a43ad52d3806201fa8d8c74b2361132630584c8a59f15f41fa8502a54f0e540ac8330a47b0cdc45c48558e32215291ac57b2469478e2bd85250b29475617286e0a28719ac425d143109546d625687190979221e38c91b490bb235c444885c90ab12b42b1837923aa1e8a402c57323c6221c4418889117e230c40292a6901315cc91e44c9896201bc28c833f259e138c26f8167100e2024457888910aa230c2078761078a1c1426452d18a32) (q (ReplayFast.packedGroup 6 0x1ac30281631002200c403911f234a22b40c6817f01f61b82a3cd26f14354ddea3b9376a6171c149855477835206ac53e850d0ad215740a78a0d24ca2cec035925d25ed46e60c791b909794fa65b392df16b14ec68de8a1aa6ef06a40d593772657283453e8b4921eb053c0b690f524e64be407c932aa6ef06a40d58b4725234a4453e52fb93ce2a34362869501964ddc54052918a4614342ae816d029e2834948817f1022488c8e6816502c612f4034806b0e0a0cbc59d833727614a4686b928e906b1b1441a8b87142e2e243c8838d0fa213b486b869501964ddc5b248358d8a148c8de8b8b21ae1a5494880cb27d22da20b5d401106a05ac5b892fb16ea2d049388b790e6e155c2c4888310f21e2c1bf838928ea2a140bb836b05fe0cf40a2875f0c0e0cbc1a08e8ea8eb49c499a8b78a8d70cf445b52fba37a2de45a083430e8a1e2c1bf838925f605640bb8ae506620db48b182ff0ca6051434f8ebca5f72dc499a8a8492934bec861416b906a51ac9388949280205ac5be8b81067a51ce39b936282d7430c4408615234205aaa36c3d12837213c001416ba802157486188810c2a12f48d2894928d620d4938946d034a506c1c78a17094e51cc18a818102d61e2c1bf836b05fe05147495473871e1e2c1bf817706d60bfc0a28e8ea8df00ec062541b866e0d04197919f16fa2e04303941b23421c54936519fa18622dc44184e324460584034919f142d51b641a946b24e22524a00946f28d951c638284bd10d6509e88f9426a8df15748618881234a185425e91a11516053c9eb8315116d51b65438b7d26ba2e02a35c94928d548ee16e923a91130274444546b968651a686188810c2a46845a3546787120ecaa2ad45527ad51962e687b6a53f02bc6ad4949906a1574a00894924e20d0c3a2929f071e056419981d52736430c5c09465097a21ac41b878b06fe05dc57283b306da034416882470d3e0b3aa32c15906861d141c7946506654e6e2ae88810c2a4e6c0ac83430e8a0e3ca318332a8cb1c14a31c77128af0e3c1bf8ae522de0eca94fc9490686157436281ad28ae2a1c0b6814f267e1c1494f91c506e60ce4197945b8712516a99fc74506864cfaa2bc55d2186220430a84bd0e8a0d0c3628705267f1dc43b984ef0a4a0dfc1c487b707660ccc2e682f313ed25264a481a51686157486188810c2a12f438290c3110221648d2855d141a129c99f817f251e15bc8df533f8a620dfc8df87b70ade19649478447167925265a18a7d2186220430a855d273605b48618885115a22048d2887f223e15740a79297116e4f5c0c68385066e0dcc3b883b30f6e17fc1688659059a1b7241ad401106a25245bb8b7116ea158c4a5c589110621e4911871126e125264a48b7f16fa4e7c38788bb10064dc24a4d0c3110218549cf91a1170d20d6a2b933f16ee2dc45428809034a21fc4408a11234a47645a0838f06861d140ac833303aa47ec41b8563129625248de8ae516f203443be889106f205c48cc87a50e161c5c32d869f05ba0b3c3e2824b0e7620d299fd4572802518c99f8b7f237a4dec5c0533f8aba2024440888b0c2a1fec25e870528ca06949d08a19094e519c99f8ae4a8cf01a4035832f22ce2d62a32c615236a2a32a31d40116864e845a454618b36211a9d0d3a11011515ea00945728bf2ddc0b68b7128bb20249758880a8b70bcc1d9545782da515c0a7855d02da202445b8881234a18540c08315097945163269144a8b32d0c40488810c2a2d249398b46a8af221c5bf545586e60ecaa29d0ef1011514629d858ca89f1cdc19e919ea89b511c3db544ba446058a87fc88111061854429922321fd4a4e19f9292a893025c12854478dd61dc2a22c03707d5510e1e1854ca5031c44940544186820bd41d9543f81b60632a1ec88b0ff60442902c387240950ee2a88586a8731adc23b54378efa4a6639b935481e70e3c1bf8ae501e60eca8ffc3430e9a47fc94c543585ba035408854338a02068a9aec737029e4d72a18c65504a150be2a6836d285b19540518250a8570ce419754298e6e4d72a13c3872559509601d81d2a8471cdc3ad54218b3e0942310c6210c5616daa0fc7bb0baa496c95287d2a83b1754397541b8e6e2df41a18b42a8331754a0bc6470b6d5056034832ea82721dc42683d0a8231e441b54761867e181c3b053b381ae4ecc235540f8c661ddaa06c531088d502e06b810ca813035c0c653b180c24ec49255407839e00140f1540584024082a01c14f141a069453e54018a1a144c5b853ff8e1e2d229fec84f10594fee2eb83e6a7f305b40c743ff87fe140a9fbc0d726814fd6396871927e70de474d53f1901a447c43093b7a76e06329f7d1870d96111a9f6c5a90e554fae3188422a7d3198c6f153e781aa38329f2d3d727c743bc2c453e18df61caa9efc09301894f761fa8476a7b7220498dd1a523b24c6a9ecc52f088d4f5e0b68180a7ab10a429a53d38d021bd29e8c03d07c94f3e1f792eca79b15442838495078e4c8a9e5c0e300414c9699284bca7930fa42eb845aa78f015c0f34f198eae3c629e2d38d0f7920c62cd8830a78747442c347bf8f7e19b29e0c785277f1d043e7470386021c0a6eac0af1ba94ef631485b6a777177c1f553b990c622129dbc4e108d14ed624192eca76714c40c653b1878a12ea9d7c6470d25) (ReplayFast.packedGroup 6 0x85c7244d1396e22d04a3a945e941f0dfca334413a57e15a4340936923e9103e20781a9035615740b5850d1a263a1495f94770826283c54589e714fe01ac38a84bd10ea1f8c9c24a0fa57e15a4286855d029e49748e28a0f066e467a742c50d0aba3a1487a841321fe2a34545939f24e61df439b870f11be473493587c711a60cfc1c287a3065e0dcca2050ff8a1a15740a790ff2902471450b8337067e467e4a192daa1ff053c0b6850d0aba43fc8cf870f070e4ab440d881d234a488c0bf8163015e01ac9f4519f82da1434a4250ff94321c3c50b44138a1a148ca4183430e8a435c38291b70eee17fc317832f141e279c5408a7f00d212642094a0f8a1a15740a79481141e4bda87ad29114fa43d4a408a0ca1eb4ffc5a350e980d2058a742ce8521ea43a4a41870521fe47fc54750ffa9024ec287ace8528f63a14a3c90f524de2e2a874d26f17113a1699592cd168d344e0d481ab142a2a24a4087051a2649545c24d13a9021c1487a8b8329062d125aac3430e8a46da4a1c2f5065d103e950940116aa250c1bf840e94d30cfc489c06902c1103e489840f16fa29a40d2838f14265104197833f00d2470a534c913081e2df40d68a8705f229a419b946694d3053c955440fa80215741a18745236e2d4c2078721028a1e2c1bf838923ea51045b083e3065e0f1c19c8e84881f25344a787710bfe18bc30b8623065e1e240378a6916c20f1c25d887110ea44343f1924f081d244ea00855d06fe471c48941498ade1a0422a4145829200240a249139a260e3c0d28913288243a48cf832e9a27344c0a7891312922a2a689c9130aba344c0d2838f116e0dfca2090e9065e1c1419f92f700d2285a874d4410f6e0cbc340833f01962d949578a169a27244c45b91e9067a2a2a489c55d06861d148db90e90296053c689939b035a29fc17c89130e0a12f430a833911024bea689c3430e8a46dc2ae8d13034a0e3c198833305fa43fc38284bd10ea21043f1831b02c20dcca20832f00d2283a87fc34328c5344e1a18745236e157453f89130e0a12f443a87e302c201bc197837f07125102489c91512261dc42ff862f0c2e188c197878900de29a46898a80a1d343fc874939b871e0ce4197837f28814cfe0308244a5f7161c19784950c5e4f4c54050ff86861d142ae91c50e0a1dc43b984ef21d20e3ca2b8332a1d306b417c8b6d86fe0d0ca33494392862d0a59ec38b07652cee24e80af11392516a0a8160928751a42ae8b6d25f6069487494031286251487f933f16761c1439091b7097a1d0c30a87891102161c24e837f23ea2cf2874c55d141a43fc99f8705097a4bdc30a806100d22204197858705ea18bc24e90e90de61bd412185f70c8e1a044a391aaa67f1dc43168b3aa5f72db40d682f925f61c1496d8a7ca5f71dc42ff862f0c5a185c311832f1286251459d878900de29a459e8d13892a104a5b6c55d066e0eac1a3832f16da0694689940300d2058440192230c2a220c25e85870e0a12743c58a691679344e2ae886f238a200c91187050c2a220c3db84bb0b0e1a041e28a0d111e124424e8b4d16ba14946894b6d87560cdc2ae81ad01ee500c43791c51006488c38291a50c2a220c3db84bb0b0e1a0453e8b3d02da10f40bf4b55a54250040b58b7b16aa25245c14b5596f62d142ae83430e8a4bec0d2838f02b24e6c50a83330b0e43fc248849d16aa2db45b18525085a0fd487284770eee03a42f5863303c54bee5a283430aba06b4544814f267e1c1496d91c505e650aa950c16b2542500497d93a116fe2d24a2c8949170d51665bf855d06861d148db8b5921fe28640d282f9151a51f40b6814f25b60e14382818f0ee220743179458a1ff01ac44784a321fd51f62ae81ad151a0be40b6814f25b60ecc38283730ee20604317881128b30cbc911806f02c55156292862d083550a60d682f907654e86a00937aa5f74dec5c252a1a8024bec950927917154a869d092a0a83f17c40f352db82da157425e929d10d60dcc88f92db07654bee9669458a3d306248f482f903594b368de8b4aa3d3053c2ae90c3252e22dc4408385066e4694a2a4759829e05b4966416b82d606ac0d48759150a47a45a0927116f205b436292fb16ea4dde39b9305870e4c1297dc52306861d143bb837f07124ddc1d982ff028a3a74747831306723924115832ea5331e141bf838d283e46fa8f4c1a9150a053c0d58a110d8a2ddc97d8b790efa47a494c8b74a3d305b45a0852306861d14a4187770b9e1c145bb856326ba4ddc1b991e8a6ef0e24a3e535d86021cc297dd26f168120d600380808eb305ac41a92fb035606a49bb94290e6e142c2b4855d26ba497425e861511761d64302926514fd51c634e8de4a85315a4a149287151550a62b4942924ba5202a14c16d0a1a157450b947129054bee9bb9271035206ac50d8a8f29024a2438a8b88a3ff1d341c887d10f1a148c8ff483582d64ddc0d481ab106a15dca148a8d10da2a2c29190d725f550a60a7942902da14349bb81ab28fe52043829483290b221c5c354838a4646a61a191a8a903053c0b6850d0aba4bdc25e886b10ea447c40b91e7a3ce0632a3fc16d110e2862a3ec32d0766087c17d4835906a51ee9378a8ea7634ec450b4835829e05b4286855d106a51e487a8b8b0e9a0e443e887d50a7a1a6c9328b59094a)))) (q (q (ReplayFast.packedGroup 6 0xfc26854f1807e010c26554ef8b5616bc35e54ed8b4a002c2da81410e564852a75c1e70e9617dc3eb52ef834a48fa915c51109424bbc91554e9915a1b7a916d22d1101539e1bd8182a9cb14748ee54e386ce0dac0bd8250a9c306f40dd8366a753206c05785612751537e2978466a9a7146c2b294d10dfa42e4a6954dd8dfa536e2ea872aa9b3146c2b294cfa422533c90a54d78756163aa6ac1770359534e39585db0995534690a92110276533e0208140a99b14f429f836ca4d31d6c93487c4a9971e249f054c9815e12640864ae98a3a2ba26d6c49f015e36b2a63c2510ca619343784ee185623b82a62c039007a132a070c17301c1530e3c487ba9c170af4705539786da4e5c1b354c18b9a08fa070c0e102eb05cc0d0819f02ae05d2a30c07700e6008297dc03b25f5489604980ee88934894437442b888e1124215946107a552fe2898588a3771e448dd54bd8c1e52ee421882ca9730694a5554b78c621bcaa5ac38b02ee0daaa59c177033d52c627784ff0841038e1fe80e308f152ae1c583b68d471e0435187c4a86f16b439752fd80fa4bf296ac73725a90676a1b8e2682e705cc0a9819ca9371c648e553258aa24c929fed3fd07a14e7e1c5819e9cd7054c91f46998eb61a643d34165a956526c735816506820cdc5d7939f24ed52be29f927506da52b6182801704a152ae73594a9866e5272a4dce6b066e526ca4ec14f116d526e1a3816506822eea864c647219139aea4d83471cd605941a08337293a2b248e388b6a93b0d041a3814502ca39ac19b8bbb1766141ca4e837906ea2f1c5a3878b295248fc0a588b6a9530694513930b173a15bc34687baa93b0cdc71583af034a399ca4e8a26a617141c2ae849d015e161c44e88810a62216430a8447261612f2735ce6b074a51daa53c60f00e252963f5889a9cd739aca4dc145292b0eac71c52a191022022735c347028a0594950949528ee0ebca4d8e9d06f2529c55e8c25034a5074a528a4d0ade30845fa82dd093e39aaa53c341028a4a84a4a94771d3a0de4a4d94a7176a52945d884a71d59529e1a09495294e51daa52c3af068e496c3a394a4a94f28840d28a96a94b1a0c3db872f0c4e1bd2a51c031018d5286241949f885211aaa4ec557293a058408581050b0e43bc0c3549d8aae200c91191a51106061c08492e8a93703cca4cc3751d39525e182836aa92b4a840a28347066e146438a855d15c63afc39a925b0e594a861a08165028a4a848d08615117621d43f18715292714649b852a18a320cdc5d78bb7152e4a849ad8e39176a3a7440483af034a0dd44418e75144203cc43c875b0e0a0b743db8683176151ce1ba8f26a7e71edc8e2c00922c105960a2834706820cdca3b83ab074a06a48e2816527e6522c54b8aa10a3251ca9f9c72d152e2a7c38a93f282cb47140b2948b02da14640a788b925562ed20b2c16d238a14640a788b902ca200c30a91a1176a4a842b491bf29231c1440753638a164d8aa47c6830f754fae29093eaa91b1e2c1b5548b8ad25072a44c0d505ba043aa43c179060947160d491c50ad21e2c8e387b90e0a4aa45d9541da4b61e143a387b9283a1eeaa42c70106094c860ab9320a8ff1c645e3547d838e008290dd3910b1e103e27684ef24350c6e207831aa8f70cdc0b253918a7e14f41c9939128f30e4c3e85477828a38e2a3ac69b0f9d51a62b38592a4db142c93684bca8cb05b495654638d061edaa2fc73715d551662d68692a8af10dc2a654379c560c3470f51d3a3a612f23f8c8290fe1509e33487a4a8431cdc5e5541589de163aa01c6830549381615a82b7055e38129f4d3e9282a500c7eb82751b35505612a826b04d2367aa01c25d04be36a29f4d3e91ed2361c1318f50a7d34fa46c2826f1ead500612a826d04d23fda9ffc25d04c2409a9f4c25904ae36329d8c03f274317740e9539f8e2a2eba9cdc68305390fe60a783f925594e168fe85868bdb17bc2f68502a6d3154425e532b8a26308a916c859088d470e2e79464a33f09741348fe096ef2ddc8cf922d20a9467e18783111f252dde7d28b77211d43fe8e190ff061e467a97dc5d90532074a96dc73714554b562a88ae2a44f489c85f51c39e4a470c78851c5976647145e352cd878e12ea957c77d25aa1f1a950c737176d4a463ad919da33a161a927c737177d48f628c887924461d7c2718164a3ff1bf485c51e9800e09428e2c55b0e3247148e3c14f1539470e1868ed2a33f0c6476350ff9e1a0c4476550f5851605a2742c0972841344e64a8ccd061a32f25bbc30d20b92d4617482a49083093c2db440f908223120b5cd4f19d604146fa40f382d6103c5b980f3035606a45088a8502da053c5bb92bf16a2145c0358b4124e22de40b1942710012dde0d481ab16822ddc28285170a322d445ba862d06864e2a5bbcb77150a053c5088d1316ea49bca1b8b789a2705b40a78b77247a2844291874521ae46dc3bb8b5f01962d4431780af00d6252e0438ce8928b511420d40f396e650045b885571a262a140d28a1112962d040a280f316ea0cf42c48e8f11060d04911894481e7155c1a18745236e2d4444784a300d6222c3fd80f292972dc42ab940116ee2d04742894b16e93a160ac838f1422155c5b983430e8a46dc1998b51111e01ac44091d9237a2de40a283791d1e33ec8cc8317010e) (ReplayFast.packedGroup 6 0x557c6254c4f83d207ac0ff82011932557c6274c4d83d2323c64b955f1899558e02881e2aac301440ef555f80a255762f881e2aab70bb41d9555995fa0e1c535555783c600542db51c18efa4702aaac21d00a217dc0f141b1809606c2aa9c73724d955462be857f0d7d553e2f1860eaa9b15f42bf86e50d7d19e633c85b6aa8b05b42ab817ea877141ca1d4cbf8fd220ea659c5f72275323e6478cbf195a080c6424c8f991e32cc1038c82991f07fc1068c8eaa87009c85b553980ba015c23c55338c9a0a048b155218b8e547c892d1250cd552f62f185c1297a547e01590b687cf44c41f38037048916662cb85990cd5543619c88b6a9ef1ab43e454e987de122423454af8d42123c2354beb8a22143c5f54bd980620454a7b432b97b22f4c2448bf2827b04f41958304979b126c5e654ad890a122c5e84bcd891e12845e64bd9890612545ec548b8c8e1a3aa0ec51f0ada1c8c90846b58d6a0fec23b540b8ad610b433e83df08a94f1e243940aa6c3143c2448586a54b143c2c5526d8a1e0fbc24486ad0b164d8443f526980ae53aa92dc48f0d3a23843e284d509be161c9dc846691c323844718863241e119c2698586a33736a47b48279204d446e3148774a19319342ec82850d253fd6303860516053f6e141803b01993d7608f84569a1f0a14a8449358e6e49a2067d25b0e8e466c1bf89350f6e343c06785a30f0a1eec2b6872e926b3d742b7856d1a1e033c00685af0036168c1bf87850fa63f6c49a8693019a03cc373953904a2073c9f449359eba15b468780cf0ad2153c1bf925b0e6a466c93886831f720ecc19b8165126a259a7edcf5d1a1e033c2b785af0b460dfc3c287d3076e1b9c3498fb9850253327aecd0f019e16bc1bf919b278e507268cc5111a32162a6ddc8ad11093466a7488849a1f06ec1bf81bd06cd34362eb85db0f6d1d763ae820303ee083c686475d9a1e08240f88d18819f033c3ae8dba9c9f393c7ae902c9a1f54346874f5d9eea09d46db4db59ee609d46da4e4f9c9e3e4c1358dce9c9f09a41378d929b770dfc1d98165233649c41a44b1f963e3fd47c6825520492c7e58f825704d23d7258fcf6f04ba3f6a3aec56d2549033ea45953306fe496c3a587470e6a13b43c287d3233649c4aa2859f2386446c06790c9295e52b486382e905da1eec3db86bd0e0a17742308b1f1c9e1d746dd8aef015e27e26ddcdbb21723592727cfb92172393a3aec5690a9e547c3ae8bb3173a2eec9858a268ebb54843ae90891f3a2e5c189926caa432ebc19d926c8ebb126c3ae81ed1f392c7e1bf87b70e0a1e143dd85690a9e14fc92d874724e20dac85c8b1f1ca607c47244b1f963e3924a9086d31d59548674b83131d120ebc7194b1f940a2c9c58f8b11093a43e2a57c56f0d0e1eeaa56d4ad06fe533495254adaa8a1e1492d837f0b3e52b2864c78524b60dfc2cf87470fa649c437382ef295d033e1bf8785219247d417780cea1931e1492d954506fe167c3a5874709fa1f4c86487bb0a76548413f837f0f0a550a864c59f0d1243242ea80cb0f72046429d953188f21af2a71d4e31ec6369413a8ffaa9c7538c131825d1b25538ea988f92a95b1d1c93894ad29c5552e6c182751da952bea5787baaa43496c3a584fd0f0a1f4ca9082f91fa61af2aa2c37f24b61e143e9954524cd549eaa595271b3e09846c6552784ce549aaa5cdcb1f1e097c7fb5549aa92098c13a8f5eaa93368412e8d8eaa8f0bb4079548b86fe1e143e9948b2a8b191c3299543a99a1eeaa45d25b24ce1e1492d84ed22361f4c93881870e96550c0f0816505e60dfc1da925b0a02466c952948b0a7e068c0d655438f0a496c276911b06fe1d2c93883b302ca07827e9c11908f106560038fd28137065404d80eaaa83006c00680ccaa7f49d43dd553d8bb2073aa9dc2e9076524d649a896f257625ca87cc50721f154ce17e837f24ea54caa9cc37f2a6f0bd40b283b2a33b1fec445475d8a2246743ae551f8ade15a42b68b9b144a2ee4985951eaa6b02bc089553386fe1e143e9919b283a1eec323953303764f1e9e3925aaa670bf41bf8366aa63373c12f8ffaaa5f17740e6552da38618daa95cd7304ba35baa94c0b5015a287aa93c2791ead549601d81caaa4705941a452a586fe496c27687850fa6466ca0e87bb22364a92a90c37f24b613cc2768785233615fc065856f2a2250729e1d3c303194f1e27687850ada446c9e35013a02640841858309209239d49d88f74a23715b4393911b2421547e5d886b71745543e8d2817ca78f543c00d93c69f3f43bc0c14f619ec23e7c12d8f72aa3b36447cf82731ee5546e1888ebeaa333dd46c982731f41545e79d82671ded54561848ed4aa273ff4817825504b609647ca909725f6374aa87c56d0f0a499c393950f0f6954360fe8f42a577144430392bb0b11541611481ca9ea73d4ca82900f04aa3deaa82c25b04c23d927e9c017028d3d4e7f28fd304da3d4a9e3c4ed278e543493380152a09544604a94c5018939de73b8e3f062e39f2a87c4ed299e48442eb950d803a007c933550b8e2a49b2a84c5d90399541e01c8146a78f002c0069266830f17dc9e3417d82fa14b40c35505828200841df84caaa0714442c4550188d653fe2948586a9fb1f4c3ea874b0f1d53ee2a98586a9f300f4a7bc093018d53d604b80c6a9e7)) (q (ReplayFast.packedGroup 6 0x121406d95b6ac8b01f42115643807657929f6c59d27d959062d185b30e5558fe3888715185558f62d185ab0c69454611d9151048911fe2d583c10b5e0f0c23f4ae38a162b8ab1dc0932c730134075563782ca0ba41dd5635a3f61f2a9ddc043277535161e3806f1a8946c68d8952cac6700fc0e856318baa4f5a642c069190958be03e8242ac5b00fcaf5562b812603aab14c74f0e92431ab13d3b1226256929aac14f26a958960ef81e100b6462ab11c51b22d24c4c8e0562183c6016c198561f8f160dbc87a87baa02f0e1c80b561d87463ca2a2cc5a128b107661348fa080e701cc0ec823aac3706dc0dd829aac33091431090caac2f06f417f81dcac2b2ef41a08b2aa197091411d85f12195584e09d836aac2317640e8560f8c9a1a3ab06c5cd0c6a169c347560b85de0eeab04c4ed09de0cc2407c14f101d58060a79600ac0f167c2d6872aac0b035c2345603829e0cf4b00c737101d57fe026807ea6030e4498055fd8b3e16b439455c1847a570412253cb84fe4f2a9a2d345083d57ee0a79408abf31d343ea429385261a52afbc4e90a9957d637e9116abe717542eb84d097bb142c28a8bdcabe310a424186ad11c21f2aaf7c0d9293d57b63889370a9f7120ca7d55eb8bb2074a9e5c0970191037e06f93caabd30be41dc47c78e6e0e1c3e355e7849a0db2af2c5dd03a1578e19b83b2abc3196415255df8baa1ca2aeecffb1fc209a47b155db874a3c9aaecc57d07ea4552aebc54908f157561c690daa75b4eb412255d3972a01ac51455d18e5a3a32ae7c2551da9573617783b2ab9719cc2db445f89da117a9d6d3ad010157261c683b4ab8f0e341d955c58e6e2f129b8c5110b12220c43c922326e1445e2ee872a8aff15fc3c8911706d92c16502806b1609570e17483b0ab8301440f355bf83823b52a1bc59f286d56f624a8a328f8f32243e355bb8a660642adcc6050c0e27eaadbc6a1293d56d6002800701d556ce29091dca8eb1cd4a3a55b18852035c0c6937508d156be3d293d98a564f629a5d34b0a664ab2642c519190956b67b893231fb956761e084b30a05410e33386de817302e405e80209fbf3e2481090752ada37227b0cf611fbe09b412a90069fbf410c1308fdeab07167c2d3863a948b108c20e85d107d5198602680310105110e24f849b090a29121e4c4970cc20f242214917922e24640105557925624b40105521833e068429f9414a59b1d343a383048ab3156496655058372555aa56c2792a414b5628892d4a563158495852938a324a4a3b0c5190ec14ffe1a3959ca7af1934ac1432b979a0caa995c48f295943e62a890f8a64709549ff51b58a324caa03dc51d00f512be2ab93d6826b12bc09a47df895e1f7a7edc0971fb521b601a9504838b14348da41af835e07123ebc6ff0b5a16a435e87010fad15de2bb886ca4bf141c2a89322a383146c8e0521b8352486a8f9c56324bd1e3e3a587470f1e47cc3e95155896245529a4c48907de119a443c54d013e4d2242ac8870a662152ad5c1770b021e2c2b7854cab5301ac99e55a78aa2141c9f24957885253a24a3c94712ae266c33389d8a3a71c5438889b892a31c648e94947928e198c3348950928f264c3328946ab4b146c2b29210ab430f0c2d783c10b565682964c3bf07864b22ad1c3bf078216ac2d185210836107403e8636a14302d4479509fa13e40cc36590a0ab431aec23b559f9cee3a341848e4688ff1aec23f4d338452073a68ec54b0f75211635086ad13b51d763ae8d33108a3d341008d1c831f138c0c7559d85ea18bc121559b87060bb41dd5599801a006c0a480ccab2f0bd41dd5595837e549c13b954886c30d842a6559386125646ac78feb04da3f52ac7c25504c24072ac6c78b0f7546e62ae91b8ab17562c24184951301562e4c6848912fd05261df83c3029148b62a98483085248b4a1d5589877e0f0c2b7868108b9369e6d38dc504b63672a1cc3c3078250e2699c75d1a663dbc0f78fb4a8ab0efc1e094549f3f15447cf943aab0f147c26551b982da46e2ac2c1590665560e1408692a77b057428153199c4e0c4470f5239933e262c1e389ba886b037c21a8478a3a3127c98c51c18aca132a540c0ad015e2a02664c00502811e9e30f93bc8f431e8429587a69963155c64fc16d2381327697391d1032132262958533247131fe64e8c89193e09a463f4c8984ae322264eccb11906097464e4ca399460974664558199520974666557f80c2044aabec005000e03d2a03c5f10426174ca03557b81aa036455d5579837a06ec1b750f5812e43d2abbc915252e253a668c05100fd326e2d3825098a70cbc64d8cb703d607d40fb8c9518a655946684c8984aa3222abac00b019954f601d953caae7174c652c03b039d31e664a8ca904aa32da62fcc7118f209b46394c59994a31641308c5e994b097c13c8ca4aae3315c63f8267192155be654825f18c555a66568273198131762f881e098b755a462d8c5d04d2315aab4d569190609bc644556d840609ac197556b801e0942ab4c26b04ea32c2ab3ccb718c6096465455658ba608c401a81ce991f089464751838b4e1a4a64cc4290efa496a64bc5f103c9323e2f8805103c932160a7918298fb17dc0f04c4f80ae077a626c6410cd5312e6478c4b189e32b40f682051899312e64781e9190632140f9820b18fa) (q (ReplayFast.packedGroup 6 0x466e8c38db104ea466a8c3c27704f209b46d44d8da30e36346c3827b233536361388d8ca30f3dc46c7826f1f1d0ffe8c583fe8aeb15d42a993d488d710a424380d908d64a8c8c3413982720502930c4b1096a1cc23e6c4a52b5114a625196c088df11b423584df26bd064e248936910fe5c0c29441918326064427084e30a6214cc23792610f994ece248970109a621fc9d948658852121c06b8561015e05b40c688651036207c42c87f727dd1f3e3c887ceae2700942dd84412e23101c1e8570f850a57aab82c3472b2d5aee7408e8d06323902b5bc56d0e4646fab10c64d22c556de2ab8588a8270cb42d487492c411c362e4870d28254ece0c9819109ae5aea9b4c861223e4eca269c81f2d6e218c269846c8a534b9c2c585292e094c3e2aa92e68a5b4c3c43f852c8027004c00c80ea91971c9428f88ca890b1214adb51f786fe47da5eec50726d11c0e3a487028ab314445ee45098a121562330c1150cc1494628b9250aa2312c4a8854ed803a53b297bc50d25ed47bea7091ee86d300a41b45689ad12115ab86c42f0cad5c2e391918eadff147cb7f57098dfa1cc2b83c87f09bb0e1c26e56ff8e4646a28a4c4eb22911f2e1c3869f0f9558161b683332b7717dc8c444dda23e56ec26e452d81ae1244b7f858b0a5a14a4269819126ea5812b39c09d2ce55c1626b8864ab770354add57038a5a4b9a432c0d710ca11aab80c491261d4a9625192a4adff1244973930f10fd5af630e83f7083553fe06d96bc82cf124406b850f111e0fbc43f94ff10c2059ab7ed16106d55b8e2f585b68f9721fc0c7d11f23f61f243e58533031d58462ee8730a40b0a84b08829a86ef0ddcb7144dda3f6447c1c384dd240936361398d8cadf71d0c3bb56f98e3259d2b7bc87f25cd5bd63d38244960328040358b00ade7174c85d56f18baa1cc2b77cf89075e3dd21efd3a107be074ab76c78b06d95bae29894aeadd31e4c3ca87a722021d0c3ba56178602585ab73c77d0f4920861c38820adcb1c148cc54f7896e12d418248e381b62e9a410c77d29ee208447184d7241e598a410d4f711c6036c41056e38cca1e9290bc51f242d5b862ed8454accf005400d83c101d611e2987c861223e035c0c9819109c24c3a945c511251559462419650991332240a785110e6e4d2cb3346198c4a1862b5fc5112d7d186630c85b6a88712cca21563584c63f82abfc0a52afd331eb1a887e9943331c12e8ca0adbf168c2d9872eadbb15548cc56db896a1cbab6cc68d0f794a2e2a8928aa1db43b43d251d78a22475c5d856618e225982b6bc4a709222e9ab6ac6310835502e258857d085a1ad4a05527f8afa49fa9dbc861223e14cc29793b687c30f8426556d385de571ab68c0db14955b3e1c39302ad9b52448c756cb9092225ab64c42f04a14ece06b93b2ad8f0cfc95d534d885a5b0c22d869b26994ece9d984e108d944560529114ad8b0354ad456c3885a4f72b60c06b02215afe19e9294a9ff207c88f886310fe53fc23454b785ea52dab5ec7cf0fa21a6c1c296b7032214b42988587277211aab2ac4910aa6161c43f911f10c25ae2a05d40b2ca947b62db910123d95aee2968586ad7310a406b93b6ad6f207c88f886310fe5402b5ac1230de95ace3dd87b90cf61cba9c7c489271e4d82a87d50f11755ac644091a506ea060a6a3cd471f2e07bc7e553e38aae4f8caa2528d87f6140a305c60b251957c62a995f0ad5f0dcc257568dad1a21fa36dc5ff0db54aae0a7833d25555ab6005801d02815aae04a80ccad53053ca3556a7a42a134428e91308f1f1e3c3e856a58bae0faab51c2611dd55a8676a81eb1dc95a7e1e38990ad3b09e478145978b2e06c2989c4cb26264852b4dc3ef254a21fc43093b4ad3300fc0e556979a163b540f78ee49b7736ec370569582da0fe2b49c71f0e055a461c38190ad1f175c2ea921090cb2194411818cad1b2184b23568ba40e4a52b44c5d70d215a1e2b19686ac8b13f427686312c895a1e1bd86692cf25a1693d87a4a8bb05b4a2e568382da2242b06cf3b2c1a3cdab40c5a70d2159fe32c8da704ce09cc7ea50d3829e434c0c6567586ee59d24a8c55b12a159f65288a37078e29029e4d3c908ad59ee1f18f3aacf3158405a81828ffb1ff40c843df87be1342b3bd5b3110159d633287a0ace7015c0755671a98a031ab37c3dd11a25314a7880448af315e435b853b0a7a11dc27e87ceab5f198c2b180af093e060c409881710b62364ad7566d84a20dc29e7c481279d599e43f9667219d59ae2889662acd3454c2a6538fa71e220ab33c52d0b11599639685470a7a4f841ef85d508a9598e2aa8588a523144494856618e2a2ed29b7c4d726dd45c626591712429255e06d8956acbf3c2468582011da94fc606b842927e2060ab2ec065260d4e1e05793872561596e39b92ba91671fec45956538852594a96cc74f25b159663a683970fa90f8e2eb83e2acaf1c4438a8c248cab195421b50eb890e43aab2ad1010a99594e2438468a7ef126421493f6a2d3146c8b4565189be4bb2463c521118d56ce8ec87a0a4031264900510f8a365314b11494587ea14844a295b28ffb448408745798d6e443c2c644d98af210a406b84872b62063426c87fd1035593e0358ce8ac9b09547c946358b9a18d2b25c70f0f4559261c3931ea697447c8fd934aac8f) (ReplayFast.packedGroup 6 0x5c426a3d34d1e9607f46a3534d837e08246a352c58ad60f5c22a51d5a11a3fec15f8fc6a1f302bca06889c9bef53dc2a64ae3870e478443393f895134b142c44a818e2a0cf457149e78c0e475247bc55711ee2a3454095ed151523de54489e711ed2a262898337101222dc44184e310f229f49388343151e2a2ca27875b150a2a0e3828a7e9503279c47b834314f9279e1c48a7c91ef155c54088f713ce2a2c9b887050e222a3453fc56d237d279e54088f72d6e2a042c18a8d06f2279c0d683ad05e60cbc19c906893cf2a0478e833914fa0cbc17982f514fe2a2247bc583150a05140798e2906720cf453e832f15160bcc17a89e71512129c87c871911ee2a32540ca8101e60ee2540c809110246948ec8a7d0766155c1b9837f24262a3449887a315161c143a2919294ff279c16e84a710122214456888b0ff62a0c93c8a8f0d3e48ec2ff8df701a21f340878a7f014a2a049a6856b028a38ba6fbc809110247642ab8df715160ed41b9837f151a5b943b84df7894e220c911887f23f6144c9ab833d0a6637dc9d181609507279c0788a8301b237f282cc30920b14c8e8e99322813f027c0775783af062b5438c8ac0af071c4438a8ac2af0335d407c8d02aeff182451a568184ce3d42b1fc59d2d0134c6698871513d94c8e4d9871913b945ceb1f8c410e3230a2642c607067e32127c7c6390c6e1d148b94f579eae50049918fd69eaf3da47c7825b1ead46e6286814f02da22d41fc831523715df68348f9303da3f1abbdd08f0eae42228d8c78523615de618c8f76a0970c3c7be4f79a0960c2c18b8f78a0973e04188904aaeef08ac9235775871242e2bacd5330f6d033e1c680ceaa3f00848a995e6a73f15740c0515fad96184267ac0270362457c85b4b73851a21b2528c5c704f2547a527c1a9273d293643091fb25da137c3e24a2186861d141984a018cd2198c5b949edaeb2187452789ed06fe28824f6c61d149e29444f6856914022932529c3752cf1280630e8a4f067a20240a288831d1e38e4911923d02ca0ebc0b08a01041e39d2528ca510e5a1c441bc908e93db187452789ed14434d6c52849ed94420e2430e8a4f067a146439b878b237e1eec38285d50eb61cbc46186fd23020dac0bb929513d928462b1837691f30e1c644461d944218745268513237a294c47c89ed10e605142ab8cf514a21df4b318379110246948ec817d0f4a5dd41d6837d1cea09cc508577599ea2944bb9c3792ee3051474e4e9584323a5267ac74506860e2447c89ed02b20ccc0a2817706fe1e2c507836d225a3a7472483131d1d23e647c8881234a18745268cf52d5e0d0cbb7c389076933d60c4861d035923de1a1838911ed23e630e8a4d03120d0c1c485132cc6294447bc37f0cef06b41da461d91f223dc29181452ede29442b4837f0f1646fc3dd871b2ee20dd45088677218e1d0c51083430eee1e9c30e8cf4aee32884bb78a5106fe4c440a281a913da46f45298389070e3a42bb7d311035227b40b691bd14a6158c1bc8891102e236451096e529055db61bd9678aed717ac35d859f0c6d33d65008a2f010e0ce467a5769870657328d3d1a710115d9e1c8907eaecb5d941cf839d20415d9683583a9205d5d8e1d1907eaeb35d645295761a67216dabafc05d03c55d763a09380aeb71d043e75759a4f22882babd6c110fd5d5634f818eadc3422c7c982611ff5104e34085690f761edc20985472dc15d4e2b497518d065d3e3c583810f755d3633e85b6a71f143c1f7938eac4715944689622ae9717343b85749abe6134490a84510a3a4e62ba3c5f122752c067158e29062a38da517cb0100de01a451743e98ba20fa2ba2c43b080a0f42ba1c63d0b9e4b9437e86370bda1474397574184a61a4a254c6c908c612a2193c4ef064e079287ec68508b1079687e81e500b6140ab9dc6eb22f93b8620c973a9cfb39f47828ee11bf539f673e82b905963b6273ecdf5056637c2041c00f000e020a71fce3f2e820c641868e7c9c7f38fc721830f1c8d5d0673c83111d355526007800700fd549ea93954904f609946c24c4d8d9231325ecd4f917b21072b9fcf271e520e7c784573d8a96068ab9dc5d10c75496628b9258ae730e4c06756b990c2447c0b696b8ae6f3a3c1848e7eae6b07bc1008fb6ae673a74724830d1cfd5cc66a0840721015cbe00d800d01911d8e2e787630e555cb6008801701dd5ca60039728ae5705b499692e6ae530274902572794f229d43318a6eae4b1cbc3db57238ac2158c6015721a34a220497353c382da14442ab93c2ae3f14449974c9d82da3272b8ec37d077551ee0d2838b247e0ec40a5947aae3742fcb8cd19d021d5c5e1cc817726f2436c2809351034542568178fc903ee07d40f590951a863e54b8ac0350ba60742b37c049004a03e403854338b76179420486d30c1d4c3e248930ea30f468443a881702f936368c38d8c89af221ca19441189ae13842085067a9d649a40ab81a282bf145c270815f0821414e28e966ea09f23643d14f7da0ce3df48298313209d419eb8a8f910612419ab8ac307061a3e1a65dd4f719755c0e288858aad8321848fd846eaca347ec43086ad2ca21f12ad4c64d0c920db29f7c47708f60ff407553d5a246003c0f153698e62561c395519b811602da7c1cf671f0607dc7a25187a30e466c134826b1b95))))) (q (q (q (ReplayFast.packedGroup 6 0x21c45e0409982be22ec04c8bc31186483c4048bb90c2a49cc2de409982be230c9078809177222ec30a809925122f0428c85bd097b157425e415f8132289444e815f178214644638bb91a522ec42ae9481097a2a6c43591fb0352486c5e295c50eb60cdc19f8af71ba22f0c2b485909ba30dcc1bd931f168a0e14ae14d29913a057ca3688c797820264428c55726e1057e0af8099144a21c45dc85570a26128c24e880917222e6c4408615097a2ec4b85885090e302644388a24913b057c512889d02fa02bc0838b9b1a52488c4418809118e2ee2694c15f01322894a49816117820ce457b88c71772144c25196d7264a2e441fa8bb10a4a18cc1eb841a918f159c2c8489d8132289440891a524462204a49880917822ee4438d1d725ea2a6ca408bb08b7b4bd45d845918132289497a8593176206a4a408a9a82bf057c54d8a25013252045d892f5014d103605796b90fe64f1a0afc0a7013228940d48177071648fc0cf84ef029603448d18bc30ac6057c5d8850d255212f497b833710e221d403587f7102e2e449708b9b015e05f4bd2810e82bf029c90d8bc5035248fc27791a3178616449ad8bc0814f0264512896d12d22ee42ab851325d222048d2861523b212f45d885bd1736231c0bb838b014e2e448c78ae9081a05f490980ad168a0df40af87a3178510361b983791786057e38f878b21720daa053d2e911161fec441922310a6144c035816302c2052c270814d02a2057c998840d0b7e034444e80ab014e1f6442383d4918f2ee4974887f223e28949d28a9a8b7b2ee4974887f223e28949d280991772155c28992e91102185425e8bb10b7a289405791a502fa2144bc99371178121461bc8bc28b7b2a6c5128b9100d616f442880311a91214654d8bb925d2222c3fd8a25172201aca9a94c9015e0e2c15a8dd08b7b28940578bb925d2222c3fd8b9100d65324a9a85bd01a225ac4b7932107164cc22deca25172201ac00780070102339404b8d28888b00c404083ed801e031a04cca250b7a2a6c0a7816d22ca02641f68bb90aae4ba443f8881223e46948f343ed944a02640358b9100c245942de8a9b0e0a0fb496f8b9a87db05b405783ed1762143445090f9078a203446396b9174d0fb6057856102da053cad283c5274e2b7c40d881321d6063442d8ba701a2111421390de813345942de8a9b02da053c3828a252f222ec4bd08b9b0ac202bc04c95a5078a4e9c56f881b10a2204c875818d10b62e9c068844507da109c86e4099944a5e845cd80af0ac245942de8a9b02da053c5dc81ad25d2026443f888111160cdc88f91a50ff64ab40c19535070a5e961b982d107615e8651285bd15364594bc88bb1029e1c148c78b910a2e058c51285bd15364e260b6814f1002447c9c4579182da053c2ae850d02c620044019223223e469430a8883281243e456f84bb25d22e9c0528b9b078a2ee4216856708ad45962de8a9b02da053c3828a2522ca5e445d8850d02c62004401911f234a063407e90f8af232894382979128db4bd45dc516582da053c035810702022e440c6881b234a43e45d8918f15be2e6a87cc55d02fd1ef631997848b7b43e42de8bb122ca1c14512871917861ef45dc930b8ad206a42c947bd89461274b6b8b91173610b49ee856f02ee0e2c3c5837f06da1ef43469350a3af148c0d48594a1f316f45d890f917721c1438c9255178543e62de8bb10a1a45940688a2512da25a4a1d925f111617243fd90f91736227405280ad168a497c1e2870506fa4f148eb5201856e1f1244ec10d113a019c035806302de05c4a3650f9944a16f45d8943b110221648d2850d0aba02bc87c817d06e61e749858bc28b7b45940688705144a48045dc85bd2f23128c24e97a08b7b144c25c896d12d24ba444088831116214c91187fb0b7a2e6c057810d00ce01ac031941b90b246942ab90f9274e2b7c2e183d302de05c4a0d45bd89721c144b689690872463c5c8806b021a05840b180ab014e13840a6815102be000c20685bd109e0f529a0c1a9247d468e0d491a2a40306a48ca5191891a4d028b2d165149f05dc52743ed87da0fd45c88517240143ae409885b1022214c8758b9b231e2e4428b806b091a4642875c561015e43aa8ebc719178545965128bb922ca5e445d8925f078a155c28985871106488c382838b2662052c4378163066e0184035806917222bdc92591d7178145961c593310a0245949c08bc4a2cb2ee41c5933102964594a358bc0af471df4b2857a19736463c5c857998ada15328b2c50109fe052c27787052f32459423c579997722894bc885570a26161c43f9799174d459629d842d22ca4852bcfc6ad1e795e7606880e5174e1ab4237579b8ade1a34ba75791af22128c5c857998d5a5e5e06c96c080db0b7c036579581aa5a42bc9d70b283a2e6c1e293a6af231274b6b90e517355e3e1c393f8af1b0d9c1b6817922c1445688a87a4a7e305b4057848727e1539e05694e6af1702b408952278b3a17ac398876ea2cb2ee45cd8a25217e220c9118513244e058c19b806100d601a45c88af722ca18cc3bc841e87b30f6409c8ae887b3152429f83d9017e115aaf1c16d255a4a541c295e2a78b15bc34693c4af135514bc3d2ef15355e162928422ae231774b198367299a1bf44499368a81b1774b1953a3837a06e4196534d8b7e) (ReplayFast.packedGroup 6 0x46126f9c5d3284937460f48215045e3b5c77885e5080e1b543074bc597723b0c32c8253006a2f143838ee70d56331c10b8ed7056237cc699c11527bd331e1298bdd806a072a5e2cbb91d8621b6129886c809f013c03f4bc3801e03125e0c43907a127de10f89f6914f024c4534bb984c23bda5d3c25327621774a128d55174e38ca5d8c82f03612e9e1338e229047208c6bb8d7304ca35fa5cdcec31da209947654b91972209dcb514b919de609747914b458dd645e257bc0351a6523964728ef704be3b52575c025087a4d3254dc43d020e28b24b7c73f060925b64b68ec304ea3baa4b6c26304be3b2a4b5d7770ee1231e2d687308b73094c9d890bb0b72176446348e584a6545c2ec90bb1c71231e1299777004a00fc46381cb03d2084c4b582671e663cac4728edf0bca012c3088897113621243f583d1016201c24b5cef31de23bb476b9713080e17948af49698f5e581c34b4785815a1e12472cf33080e3caa463c25311ca00fc85d85d30bb2072c11388c691cb00fc12982671dea42ec2e981cb1de2089c46ec7571dd1231e79c8f191e65208e4118ef304c63c8a411c27b04ce3baa3e1cf3f1e6e1d5c78e4785816a28fa3c1cd831e12096477b477bad96184a3aac5ad0d2d12fe85d93a10e624da425f94f08e7b094c06547078e0e09cc1338ee68e0f3bcc12c8f028d5735d46bf825b1ae5104620892588d4f449c26746a3a6de22da237c82311ca207c43180d70d3a11ba322d79510ce47822f3c52128a24f722c8c5250e8a0d14a074573a212142229ac04329e513961c1948e895b12c428f83430a060ccc3bb85ef0c5e44ea234c06b091a0432232d3210a05118626e87f3286911261f7848d08d90fce356975728750fc638290d4879b005400d80ee8797142c3878737255d057e2b1837b284d053616a978a81334d84356887f10c247ec9af9348811f057c04c808f177204d62b492e281c70abc7dd408f82be023c5d8856d0962144c04c896b12de1e2c1bf88091106488c0718a9b0b0206941c5817728f603841b6854d05da001ca1840e3811e2ec40af856d12de25ac94c93351789023e46e808f11062022047c5130aae02648e684bb078a023c5d3813510de058c03080e317220fd420e84ef0a4a2f0419f880915ee220417991a52f120294977812b1536034499740e38aae144c25d83c502be02644b5896f0a1210145cd92e90ade10b444080e308ae469405280bf017655140108a9b096e56aa09ac57d0aae144c25d83c502be02644b5896f029e2a6c0728135172214245cd856f085a11ec23c80e308ae11542fa84f1017e02ec3438789248a153209ac099029e2a6c07284e3029643840bb869b03460e1409a8399178904d66638808811f0264047814b029e5e1a047c08f178a04d45c891cd17ba155c28984bb0b920f1438284ad0ae6026407b896d12d221bc0b18061005205345e087070eaa540c19f84e510fe0fc41f991fb00e21f94351859a829b0cdc925833915ed023e8e68bdd0e0a155c28984bb078a202444091a510fe21840af8785079611842e484ad08922e6c24183cd011e0534232949f02be5ce43bd44658aae057c232972b2e722a6a0a6c573276a51d4272408f890622048d2887f10c213840a68151276a11a404785908893057c3c2896b12de15bc3da87b90d0e19d41b99267095e4e0454d43cb82be14c42138429173615bc22b80a528a643e209ac5570a26473425d83c517ba1c140af850909122e6c9748881234a04d4298818102fe0dcc05293c506ea2d1209ac48925d222048d2887f10c20fbc2ab8513239a12ec1e58bdd0b9212b42b9815f0f2e4d24a7488c7011e16440b7814d026a14d422484e50dee1f0c32287550bce1e0c39e408f8116023c87c45918d36057c4b689690d561a9c983870717824f042c848c7809205440b1415f9786057c5d8871902be2ec428688c7264a2ee2463c0990356231c5e08aeb02be2ec490d92ab15352bae5e1815f176249cc8e688d310d647ec3878563178a57145759199066e0cfc6e88af6918f231c988510990d621849e750eb8e824de286fc1ab2211238e0d5919482bf057c8ca88c78356026242ec85d0f49057e5e18bb902be238c5e188c7177143761578fc69a5306941dd4a2585da06941d848e38ad62e6c29f85132cc622048ec91a510fe47ec430856301320de40be9213095e1e9454d843f071646f45e2979d034a067a0afcbb91786057c463c40b17811dee4718a9a8817158caf6415f97722f0c2899663110246940af96831535057e28f8bb91786144cb31888123b2469443f91fb10c2057c5cd84b10ac602642c081770716102c2a6877b0f222f141bc817d0f461e94382843f242a4844bce8041219a0502205c51f0a8e05dc2899663110247648d28b9b0ac602641bc817d242602d43d18b450e0a534490a92110082050400b813708161954072838b0345102e1be836e82bf2ee42898bc30ac625b44b4815f084e10b45d38379101221fc440888310c246948ec8853112205f4909816f02e224c45e0851f0f461e9438287170e16463c9088b91078a12241f79349271e102c3208065004a178c983489da8a612ba438c1770a9916f617694b882bf057c5e145918d5a2f120afc3791772144c2b19663110246948ec817d2426445204cc15f1186483c4048bb90132)) (q (ReplayFast.packedGroup 6 0x2e2e1c6878e81f703ec66c48db91b60efca0e4b87acc6135498e48db8a3e236a3ebc7d706092e16907880896ff07fc7db4b6f8476507c1224b6782ee1e2c91f838b06fe067c1da836b06da3404a5c4b5b85ee18bc37a47fd893e1ff23dfc7bf07292d669328b5a8f7f15a43df405380a6234403f48c1828a3a3a245c3ef09161a74a6f9356882301ac30284a524622304461910d230210425a4c55d15011efe3df8592951b07b480d4a1990ce5e524aad19528ed254e3a2862f068a1dda1cac39516fe3c645c58b49178a2a341c3839516fe3c5c5c3833d16922f145468f19171614649a5880125290e561ca8a8d252e160c7998b87237a0e1c5c54395872a2e1c5a488731012220c43c88810aae144c4aa8953034a03cc50c84b928d60cf40a8936f15121c14035806716b2463c5b3849d28350e565a48ae501a20e5443981590b02202444587fb0e8a06940798a191de212b45c28b6f26793bc650c806900d63bc41974b6f894e126c24784a114322d9c5b7921d16b13efe3a4830106613ebe05790bf1e7343bc0be4f3585fe2882799cb7f2d522a32230c4a508c1063e15c818e9e3349e45a44f17a6221efe97a80f28eff1b7c3bf87810f7d1036243840c9e1f215c2234f07a492165277cc16d26ed3bd62ae8517239e12ea0d3c1a726213bc65a4859116b13b6e29192650c5a46dc2b2877109fa3b6a776c51724993bae1cd95f89dd302bc6a74ee3a9e24e8276ec1b9036e08f276dc41b2f0a176ca2243ffa2820ffa3fec16d01aa1ff2255c4ab06e13b5e112955e9d831d0c30b87769c671bd4a0c86f28f6b481c0b140418ada12c4a0e8723099a1dc48c983bf0ba20104b5684f90e861cfc09c85b70f121ed2718c787229e5162712cf0b24c63c52711c2f9034a0ee2710c03326fd37d601995fe9be70dfcbb74df1a40e21ba6f7c02926993746179962e8ffb0b7405787fc9b03005400f815d2b3911b628f8776822301ac1f780d9091a0444951846c9af33efc1018fae9ae71db43ae4d71a59e18e2699c32518f934260b6850d07f1340e2b5940a91b75074391856d1a1a236a680d2e52eb133fe2b18379116917e60f08c7d0bf21f520d0c1a1033e14042a5947899fb5424a9787b699d71574a854bc5835221ca5e0d52f0a6a072a5dcc51300d20b6424880d902221fcc3fb8861110a54025d8c55d11692e9e2b093f0917305b40a788b896a705147384b4d969a122495e4b4d96a6120c5a6446b8d5a11aa3dad1390f6922560b283a5232916e6024840700e25294309434f869a0d3c8ae444b8c8e1b9c3494229807a112a099c5d127310326369875708120844309408397723b5404185df1e59020e2dc826704b62ee41298ba70106032476a81331aea37cc7804133844e5ddc14a8d7c81932ee476a80830b72099c12980c91afa3c5c01d93a11e6a38c4099830b1e1d03262dc82670cb2094c04897770d5502461298df281072e9c2dc826704b62ee412980910802101c2018229112a3b146b78cfd019200e406293df010637bc15e8cfe912b3bfc01f8b7319b203249a980c4845302442038ba70b72096c5dc8e1f19de2dcc71240c982423422048cba70b72099c12d8bb90122032476282951ae903260488ba70b7235cc133829501920e7c6bc40c985760b0c1608d711b0232cc6a740918b72099c5dc82530122008c01480c919fe08a46b78cfd02424f7c15e8dee8453032467f826704b608a415e8bc48193099c12d8ec51a06085c67582bd1db102462dc826704b62ee412980c90bca02447628d751db200ec10a93a11df63c1c1858e2502663be2048c0c90bca16e413382530122089c1098edd1ae200ec9d08ee30616388476d813382760502048cbb90b72096c13380c9112a179467f8049012217140d98d6f02665d147664133877a211c3ec813322b2387a44ac8951daa179412982131ae22ec46f848958bca094c7628d751bea3b640db803b0126015c10a93a11df63c1c18594251c4a3be42d1813b004103260f485c50b72099c12d8bb904a634cc44a80c91d8a35d46758ed900762f1410a93a11df63c1c3ab86111c663892064cd33112a07a42e285b904ce094c6b982131a0235c46f886110076024c08c8897019221245e04d7397723b52699c1e90b8a16e4133825b1772094c15e8d33112e226c42487eb07a210e46b98cff009201c407b8dd10426032c6b74dd1819635c26b9c5b904b63c22699c1e90b8a094c3088d331d8a35d476c803b042a4e8477d87571e0d34ce76a8d01844e084c76e8d710eae00ec9d08ee299ff340467f821319f9340610e82291d8133ae1298ec51aea37d401a8d32912b07a42dc826704b62ee415e8895178a3c241148ed4978b094c67e8d0319b233ac5d8c03b114d22565e28bb111292f162e2860f0cce4d345d88846974f16e41328f268bbf094c97845b997723b0c12985b925e23bb22dcc65917723b0c5e285df1ba207a4113822b1de216ec1098ed70bca340420383c51dd2094c5d38ef51c461d5c01f85b90c2235cc719c897109238ca6e8cbb91d86094cb4c8e2291bb15ac29a45df97723b0c32c82530e0e1aac01d81cb04a62ee476186590e0e1aac01d8ee727423bd42e18bc51a0207a471190bb0ba6177c7788eed080e1b54719884d1136374446e86129c6700a420383d3269a12e421c8147002e) (q (ReplayFast.packedGroup 6 0x124470c461d8e66071430e891f12b30e2c0bb85b3003e006c00a878b06fe0dac9bf8304923f4e3c4bd48218c6601fa30ec75907e65d749c7895b12fa12442aa92e72f4621fa269c0ad1ad90fce3ac88f30aa6120c1f988fd237a243c269817707164b9c43f88810c2a1874bd1890c8c3b0efc2d9801f283a1e2c1bf861d06d60c142848b5511d9134e4798759090646f448788e70323036c356838709a606421f9c75911e60fcc48689590aa632621f9c6c50eb223cc241924d24b2243a0e2c733123e261c1df8821121a507430e81c511ce1d6406d91bd23ee243c95e83f29043261c0e288e70eb220844acd1bd121d07164c383c3096656ac48685132cc6220430a81c51c5e187248fc733134a261c00a891f00364dfc7178987001a007c0a18015010225640358cfa934b1ccc48f852528aa479c04785130eb212443998583123e14948f392070b0e21fc8de897d0d3a5e5a48fc9870b061d64006801f0036005407692071c5e06b40a18cef0a4a515478189a518ca1d0448f8d809e07035c6fe4cef8a2612442c3887f223e003400f81430b0606b400a808119de053c0b6940899df246c0358cee8f331e649094edf870a4fe24c3c759276a261a4d9d3c110fd269649787590b5e16ac35c89a5124d261e4c389b31dbe38bc289885512413b7e4978759077e00342d7801f0b5624b4a0e81490d72249c0a3934c9c5f0efc006801f028237e62b5958693671e444c38759077e16bc00d85ab002a49e49df81e70d7a03d487e8df90dce116409189b301b637f24d9c01b0b5e094448a8083136537e62d585af0f224efc35e89870eb20524a2a8791277e1a6c8758385002a16ac93c81e7252e24b4906891a930f1d642d785ab034a5d7436188732f3e25f2431c69d214d1cce4318733125206944c349b39de63b7c15e82a71bf204647814987a65a1cce9e2814f0e660efc00683c3003e05b49d489c5246a159c8ca92e10a0a115c4d98143130e029445090f91c5e2044202944aa78b218c3ac81ab138a4ed62ab93b527494f0688f93a4a753155c9d493b5a23e21fca5f53a9a74a1d62399c7591332218c39989c509064ba443f911f27524e9499653a993321d644318733138a120c974887f223e069449493a5829e05b4a1f4733933206ac9d59195130e12041df800d003e26cc0a18732a65b24a44398972a55b02bcb274863802a006c0778759120a4cb49d28a4f1252053c0b6818d103e218c95689d7275221944f0899925be57544c3869b08914ab64829263255a26649fb8986a7531f0448287590b5e16ac4eb86b909261a7470b53a581a2035c5278928a65b006c00a80ef265a24a45728972a65b24144e287590922035c0a7816d265a4ba29c7c01b002a4dfe0778ae4a6c30cfc877535f8eb216bc2d586b913c64d3634e8ebca69758f475a8ebd0c0a1a744c553498e1e26aa99ec0db1c35339647d800d002a02044c2806b19c93ba6006801b0872031c47d8759002a06b40768ee912494c7e1df83c325ef15ac22b52f38a3a4bbe2b683bf001a007c0a084ca881b27b44c1806b08194b1e38789889fb33fcc7ec82691eb54af6248848f11f94a8e38792a2a55b0efc00683c1002a148494c92aca5775a7c4d54e1d81ae3872957cffb205a096c84550fd818243f2956c07f08394aa68e093b12b494a8e3d191d9258d4a661df83c10a425b52931c3bf001a0f0c00d856721ae4b7c28d93c908aa1a14062493b80d601a449d44218a4a0d1ca07404f8a4a0efc00683c1236e18b41a3804f0841497e0358988a4b31d642d785ab0d8a1a7435c90a69cef0e4c7114e41ab3e39dc18583111c814936a7793c0a4975654a9352499efa4924bbc8f78a4933df418a8f78a48b0efc006801f00360054490941d2aad3f8e7bb900d04aa3f8a903c5570ac615744d151a3841607e47db4ee981ae3ba271ac3c71d5113660a784d8978b06ac4794b9bab3256224d4c0691a81269e1df89bb283a278a4d1c3bf1345269634e8e3493472734a0e89aa931b1d144c648f58f1623d24d0c51f0e8a567247ac58102ee510a3acc8f5134a1d644d389a90ad215b44d18949134126a647a89a50eb2269c06789a912be268c39b83bf001a007c0a0855716924dc497989a092bf0dfc3c583bf001a16cc00f85a30f7205048e0872e8eb31d644d188f50816269248fd4ef2cb11d6647a89a512be2f14937891f0eb226a247ac95f173623d448f92711352468c4d091cf8aba0e1c8dc498d8af6148cace49818b0606b247ad2451736257c3a28343234626841e184b3239e06a49038525134623d44c084a324be0f1cad5898ca48b2e6c4af9231868637ca90ec2312e292e6e4af91a31342269c2d185b30e62520ca4d89a297232e445cd5207834a16ac00a874502b20e3c19983b905e6078a5b3c1a516cd479e3a291cea347147c4af8745239e247c1df941d134e468c8f0c3bf001a007c0a091c0a39f16040ac959ca347268c2aa91bd1352327e1c38c9ea2f305b49d493f88a8315142a085028a6f14dc29c85ec9b3b362c6ce82611b89347629f8d1ca2cb1e2ca9f4529a33a14a28afc519067a22e28a7d68b02f945061bf837d0d29445605a80ad1485443633f95caa213173c7c750ef8aae4aec80dc4e3116d3cce1bc93db10113c662ee97089de30ecc1dd811b033258e2680c27d15ed) (ReplayFast.packedGroup 6 0x1cce0b38733035213bc2ca4733a682059a30ec01b002a4dfc4b3448b82ce013c00d801502ee0e2c39981a511ce03bc572861d11ce122c4b248e789121ccc0d2838b009e1d4c00d801501de4cc4277852c90cb59040a084d08e670e2c00d8015296603bc9208873009e1d4c399886516ce548c8e9838b0eb216bc2d593811c461b0c42290b290cb16cc2d18b670e511cce91f84ef091214b230ec5b3003e0c148e9878b06fe0daa2b9c491090623ca296c3bf001a007c0a09641099d122e0278511264912262b688f4834f4b1c4c141678916013c0b389250a221d64006801f003600540d3892d0aaa12242c3887f23f6245c2969279125d14b6356935889130efc1e1849109061224473891d12364bf487e880912222454440833f06f649ac490918f258a1c1432c95b2834f24940d38483029224720d3c00d003e006c00a81a7001a007c296891b25e6050c756452daaa62492245c167124a013c3ac8927091e1874296891b25d221fc43091fb0916033c497452d8c3a1d6449385af001a007c2d58573125e1ae434e92f30a5918763ac8167124a249c247804f0a22003400f801b002a24b42aa858710fe47ec9b681a7834e24ba2b9c00d003e006c00a81a7a4f2245a0b3c16723c224820b3c167079a15cc0d3892c8ae7059c1e689270972013c3a98759001a16bc00f85ab019e050c96f86b926950f362b392e324c5069e0278927034e15dc49741a7801a007c00d801524de245a0b3c4b9009e1d4c3ac800d0b5e16cc00d85a3123a059c2b9891b0102249cad188e7018e02bc0d3892d0d1e261c394870f1bc1069e48e804f0ea61d640b3857312360204ad188e7015e003400d80c7097216bc00f85ab019e050c35c8d68831b02bc6f240818a420efc00683c1002a02020b3c69b2baa1872040d3ab253210740d5807e809f013c040873302ce1d642d785ab034e063435c892f034e249c34e800d003e0e5e8f0852c834f0efc006801f21ee515448e891b25ea24840a18e34810302040b387330eb246f40b683cd10ca069c87b9455133e0e5c4c583ef2b620fcc4874865a37a1e5c8ef8569237e269c0d587050f9f520448741a781021ccc8de8167034e0f360a5898d12f9069e39991bd0102059c0278759001a007c00d8015034e437c076890f23c2035c0a18dec834f278c4ed83bf0b5e168c2b28567133e1a3c3318865121e06ac9d592391e5502060b3804f0e661d642d7801b0b5600543e081a70ace0e5c3e780ed079a020435c86ad01b6385a1e6c5650ad216cc2d187312905020639981a7079a1f3c006801502ce02042b38759072e16ac0f393ff1a92238449d806f11d9238649d88e890c70c1493a482181b637ea3e7c1670e660fce0d59310879b059c1e681ab27550f360b387330a460efc00683c1002a0f321cbc523077e00341e08015262206ac1cb83cd8836208420e4397872e2f14246897e872f121c24088ec834f1ccc9438166831b1ccc2d785ab0e821af43e7416782ce06344e881a7072e259a0d3c1670e66063487589d0831b059c0278925034e1d6406d814f02da06340e2d2eb1035069e0b3804f0e66268c492920723720e1c492404f834e013c00d801501de293a027c1a702ce1ccc006801f002a23ec1c5804f06fa07144ac82ef076627340a0834706f224f403f806919ed07160b38733237a27440d388fb0eb200342d7801f0b5626f435c869d07e6071405783cd13210fce006801f0036031c1e6ce2f0a5907160b388fb0eb226f42498dda809f059c39991bd13a20e2c0d388fb0eb200342d7801b0b56253c06280ad038a4cc402789bd0d7251c2027c50102ce23ec3998759009e26142468ce4838b0f340d3c1670e66069c0bb81a52392259a0c9c87312cd059e3998759077e003400f81c502ce064c1f9848310c62384a2a975d12ae479c28f814124723a8a4abd75d12f923861f9975d0eb2276c24186a12d36262c29291e712f9218e0e2816703260fcc3ac84830aa61ab443195f1070a2384068891fad825bda470c1a52965218e241855309aa137c2c393b925d90fce0d2887312b5064e0e2873303260fcc43187591326123c0c894ef133e59644ad48638e6607140c9886311c253bcb2c808e91c31d6424183f310c606444ed48638eb2120c2a983f32d1a4b9a296c1431d790fce48e85af0b56249c3ac8483237a1ae4431892e83270714399875928aa562c0c983f30a5a5d6c30ec6ad125d14b63ac8733038a5154ac581932eb6515430e850f0a5a53ec43f886112ad14b60c8899e87e714b4470850f2d3606441f948e1a8aa5d6c30ec191131514b6a2a891d2d36246a1f9c99f0e821e44a7f41938b5e16ac8de86c28317144cb5795e282cf0714399875907e6187448f89a501b2059c34d87590922062c3a09379070a4ecc48e892d293e4ee4987418b8d361d642488193123a24b4497877d11c1059e2488167125a5d6c0c889e282cf29340b3975b125d059e2aa84912eb6267c296897d16aa262c287816703165952526c49103221df4248891d0d5a23862a9842911c229343e2887f09aa161a4d2c91f002a006c07683f30eb20efc2489455134a035c70a83bf283a46f40c89238934b1e5c1df800d00362474922891b078e031c6ea4987923a198c496491f802a006c076875907e612448de891f01ae249c92c892e923f)))) (q (q (ReplayFast.packedGroup 6 0x26ce1a1872e806f00dcb5249b18b8207c42f2860e896b17ac25a49ab8ba210722c6c53909ce16324d3c7190e222dd225ac4b509661734a0b49a58c8e1af24c1c7af130512de25884b72a0d268e27395f68953040421d84a89337101421e89fd0c6228b24c9c2571b952646129825b217635624c7c98f1322366c1328da8932309ec1338fd6931f36c47ee8263204d2636b3f8da704b23faa4c5d67f203926264c4826b04e609647af4989930e363c12a8da0930f096c1368d8485d744c4a06921084830bacb138240930b0c5c82c464582da1df432249838baa49824bfc59d0b3e1aea447d0c3111e2f3a4bec4a3094e2f4a4afc015003603aa4add707218525664ac849f093628c24acca2d094e2f424abc53b08ed249e4938dd9213210fc84d493d880a2a6a238c57d09e211c42a6493ba0e2421c18a90a8924f249c852843d1bc5249e21d84411bb9248604e80ea92375aec48d8e43062e3a6a48ec91d1ef23df248ed04b2491246eb5d8313062a391a2f4c5e919e90d861b1836090d300940838070895323b4202912910d212a248bc74922ad162e2c5855521d924560bb941092230354b68490f835a0eda47ec5550a224e149ac48fba3fa4d621cbc2e3072d23e620383d291eb070459343278a020c9a0d7c55d2371024e0499728805f00bc0d741a18726068225dc50d097523ce28d962291db1714ba248e9850a4512473c1152c7512f628684bc8ec71be43b148218aae5c8a3e7c3c310411e4e3c987ce88ff11fc02748d5ab42013a14cc2992a7919560518654919715ac46548c7a872013a450d13b0b4e458a42fd6f52c3107769d181dc8c170dfcb0f43df8ad60f7a28ac5150c15211628c92808aff05ec2bf4821acce013a3f8c51325291f3e3a496928eb315948874751807e0502399c59d0b521d0c30f846d88da1cc2381c49d2e351a9e2b086a70a6214bcb4292b08d4f15840578447270e216c29988d50f49172e0b694e68b0f00c49ef45758f261c0a2b9d52f0d4d06be2e593fd035d15662e390b6805700ac3f88a50805700ac21f80fd016d136e13682731add0f862b583e08917122c26d8f6d03ee3e5a26dc1f103d640ca245cfcb1f66080c7a5446f891611bc7c181f303f63dba245c48b1af207fc1038fb489173d147a1820d1e9911be0f581f1151910363269176878f167c46341a7aa3639220c9c483148d06466af8d6b061635720c5c5c72a85059e6ee90a504f23e6a08ecf3d1e621b2479d40d78aae3272040c38b01ca52ca027c759009e059c06b8081031604743a9852d0a3a457c4e689e32aa626220c5d2790eb2013c0b380810326259a0a4d349139904768e992ab135626e407ac5571e6502062d980d70b46013c3a9808125ea1ca2076c14f15c502061df95a501ae03d404080ed11ce49bc4bd40ed8eb2013c0b380d701ea047400a818900361d4c04095a301da168c38781492baa4b7ca458e1d11fa488447941498292013c0b380f503121d4c290857b0b6616ac3a88d808293013c3ac816701ea047438787530102568c93787cf0e1e52042bb88fc823b1d4c04095a3077e56940b689b113da124c4b2926f137611bcafd40f582ce035c0278759077e5694006801f028603d40d38983290238dc0d588ec81eb0efcad280f523a600341df95a5003e050c3a9811d03160f34b1e814913b21814759418b801a0efcad2801f028652045e28e36829300341df95a5003e050c3a9963d029e4be475384071d6504761df95a50ea6263c1e689b12c7a181485740f5877e569407a811d22be26e208ec00d077e569400f8143078e3a9a07ac439001a007c0a183bf01ea1c3c1e388e9035638b207ac481081a06ac79840d7823a122c07a85af0b56035c06782f90292253c34186c30de105263ac804f02ce03d406781490316120c47c899e8317155c28880cf029205b42c3887f01b606449e193b7133e136c2ba40d782ce05b407a804f0eb2033c8fb80d70a22155c2b9858710fe062cb2a9701070e267a0c5d1f70ae6033c0c8890e81af003400d80f523ee031c067801502ce0624076848b0eb216bc2d5899111f6274406b80af0d861ab46a8411d891603d40b38189009e1d64129818b173604747748990823b04740b685110aae15ccb588586831705242ac89910aae0be4a81887f1102220c88f91a52446062a2acc253077e00342d180b50ab24bf497981cf001a007c0a182532b320dfc17c861d9ac2356c1348d568ab3156424184811309156605a82532b3205b40a482f90c3a15b42ac88210e6626ac95d88a08e6702d42b0842929f622048d288592cf21ccc2234821816a26144c18f9f245a1cce1388db68c3b0dfc05a856108521e2c3dd8659088e217c40b8a52823b02b485040f5819e04742d785ab0d72059c0c487590036005407a88451041122e02785690ea6257a08ec04f02ce04742888759136656da1cbc0ad021d04762d785ab019e1ae41bf878b02ce0e5c08e89d10ad206ac3dc91e1121e1c14a4089ba872f26f42b481ab0f72478447e8705290226c208ec759001a007c34e83970eb21a741df909d06fe42340b381890036005499e80ed023a045c8238de5214e10f413789912f36253a0c9c14f01b65c7a0b3c7330916059c0c981a50c3923a648689b91336262492f848707de0f1c77a48e7801a007c0a1935f13b1) (q (ReplayFast.packedGroup 6 0x4f4c340878723865c92675cd99209a06ac1bf927105f233ac7b48337074a0d0c8fb94e11be203cc341829d0f6e3fe437a86f1049e5b7c18091c32dc53da617c8a0e99d7366482681a503560be46758b6d159133ae55e9271159a0dfc19e873719d617fc50786f506821a0c53980f305a607041ba8f689be337c45fa8c23016a0dd47e54df19a1237c405a8387180937c60b6814f1be13fde1c38c269be337c487c4da1803255d23c4c61b0f11366617c8da10d060dfc3db8ff71ff1339e6cc81f703ea339a6ccccdd041e36626d7ccdf1b2e07f46d74ff9871245927fbca0f2e9e0d0c2b691189b47487437a4da186fe0be467e8341141d36566ca8d9f84b2095c6e74d959b3e09bc6d182b31b29367e7fc82b31f51264e6ad8e5504c6399a4c7c98f1b3e368412c89929b43367c7fb826f1b41367e138827304b6367a71ec01700120332641cc831c7946e601880cca03f095480f504d871241328dac4b12f31413617c9252a01b0cbc7848ee51faa07dc9238f369fab5a847844127852a072c01a81269eef3f84136900899233d8c6c38f74970f32445c34f67a01a3ddc136904c970f3f547b344db970e136c768826b1afd2e1e762969d1ae926264c48b86a30700d4ab293a10ee145ae2b684d0a2d3398c739830b1cc943f672a82731ab126364c6825904ce39ba4c6cd5b04b6359a4c5c98d13153d56a9792470ee1391677192109b371d1456d83329b0f095412d8fa0998309541358da4997343f47ba4cad8c8e1b948b54b87970e32b413c9680995b361c1308d9a992356447aa825b1f09320e71d825b1c89315e6418c9118ad32aeb9b8e48992332441368cb906123302648ccad061232aa641d56922d232441398c82a2d30c2413c8cb8a2af0e1c45a514f84da3aea8a5c0ad065d17b68c585ed08dd451671e8e650612398a895c0170012031288dc14f2a19443e3829482a1fb3f8412f8db6a1bf411485bc2791b6d42ce04b9184a15f364c7ba82591ec542a60198140a143185c8d5509d84e63e1284ccebf20b33a3c18b8e48a0af4e74923504b8bba5092813d0131fde095412d82591f1241e497d8dc8a03b0864923501195b628827f3c2611cdd3f56ac78fd49c77397c72a826d1c750fa601e83e89f970cf428c914e9e4b0b44a8c826d04d6378a78dcd790272515a788cf3b075a4112786c38d076d1f568de838d0c6e44f43a587d49e170c7c1b34ed386ae4572764c4a701ad29b60358a6c9d8f0e2c1da4e25894e50f48604d19894e5c64860404d809a552407748fd82ee0db218acd1907120e7c47e82e9061e0c5476991c516010c56187977523fe1684b198ec8861f0c3c7128f0d1c4e0c4c18a8ec7281a3c42712c30906160c1c7928ecb281a38aa187cf151e1638941878e29281a3c6a769cb012bca3b4a7dac5a922953ece1b3948506d93b4e7158e290626387a764d2371da60c6418a8ec89da73c6c1898ed29f3f1e2c7cbc56f2db13e0e46b8f7d902a05f27bcca79070e2ce27b7ca73070e2cb27a6cf4d140a126c4fe4f4d894e12745884d1991fa0df41da48fd91fa4c4447e91952c3a0ba4a9192791a321cb47a68b251ede2ce27a6c72d070e3d347b7887314e13dbe38c8f3e9e9b21cc53c4d199a320ea41d188fd232a15a43dc87bb05021a2439786fd06cd346647e82e905de58748ca952324f20cdc29e854b221647243c58d1916422c949ad8b229a33346453b8f4b870e2cda68ccd191e0729ec8af8b389a330e1c39b8a790c7e4b4247ed61d07520bb417782e905a23d3419b8f6d2ab20d0c47e8b33165a3d2c50549e58a3a4b6247ec38714ea279453b8a730d3e25242538d1911fa3c0c538865914f21c142b690d49edb49e48de83489e9b0bb417782e910e6023c4fc8af51e97129c7984f458ad6147c9084f2b829e202499793e3110603e4a2548318b8620c23c7c7910f1d217624f866310b901b6056806c9e071cdc2889291126b14ac49a4db18aaa0dda5c3c9891ee23f7412f8db0909747ec9078b868cdb1714016884b0cd93bd66e08f7f04be3f9a779c30906163e92383c251285a05ec2a646ab8e0e1aaa015c27900553ba66ce826704f23d5226bc4f309ad221e44381a29d673acc774901106123dca774c31706163d92759d01f1ece0c4480647a7868e1e9c3b84ea78ac64c6a751d5a5225645a2284d0f30a113a6e1d58f08922b0e6448a402d8b8a00b41e84e8d813a03ba71ac5c1041242da716c7e910d1388e2ce9182887b3cc4796843d1b05387608c92249c2f020c6bf8ef304be3b4270ac56b24fd37ee2b592d6852f176414b90ba9bdb155cb90817c90bb14c4299885d088d378628691b49383457c4e04ddb9cce0adc74c4dd5835a0ee26d4d7651f2a0c2482b49ab935618f26d3d02d1c260ac47e34d8f83c63616002937c978b50345e24d8183b60cca6bcc00726a535ae03595349ad30b7473a86e1075e4b726aec2bb1dc9355ea7895e492a314344a84d518daa4082677c33d0e2a3a3264cc343193246a22e7c5d10b9e4842672c33d25fd327604784a7145114a629492a49933173c3bb4c658e221c645d94bd3ad5a5cca5e8c72522352f1644985dd26d12e6e2ec94c096eb17642ea891a95375a2434a4a8d862a472a529c7af2675293611e846f065d276e1928c4e937b085cab149bbad96183a4dcc11b2bfd) (ReplayFast.packedGroup 6 0xedc3798d331f463b9c12e8e0a83370be40f882091f46558409fcd2f04ba348209bc2f9065e04dc09f903f03e208247db87891a6904fe17c8203040207ac6a587891f9d04de17c8f9d1eea083c0fb8d150f123d3a098c619057e04c40b286b500ee0be49e992192e6638f4182413185f2264a03bc2bf025a186417c813127d204fc4b286b51c0642e45268bd31af22ddc39384c125de01dc3d494cb0a821bbc09b85f702bb518411f4077826204b417c93e9027e186415f89650d6a42e45268d1316ee130497787271af22f4c2b684b127a61eec33790d1258210dc78d854d000a002403b823f231605740d2819b076d15063d494cb0dde17d42f98540949b186415f8131025a0be49f48a4d12ca380c1a44a4d85f229344c984cd98fa1bca09fc12d05f204c49f482bf0c32259435a84cd027e264ca158fde932708f4122878980a2264a09fc3a52e660c1409f96ec899b04c409682f927d2186415f93d30f1225945e986b50ada1334337867b07760edc1a49733266e0c141ae80170012007c3c5931321a210dc4d1496581e60eec0b28964899b04b417c813127d20afc26680f32e0a25961978ed51e6e080c7844789825a0be409893e9057e18643db86ef0f121c8c07983bb076e5c1469989648f1337840799523077504c63c485dd03a600d417c813105f20afc3c485dd03a600d467e80050c3244d40968367074a264c1214789a5e21edcb1687889b2b1e2c1b749b38c3640b4b1a8db68b7300a42dc478999fa1edc15f916b02ca1e244d980052bd526ce30c82f913274c34379478985f21edc67e82bf048601dcaf545ef8786390a15fc2f9057e17bc8e1812d03a64074a12803f131e1b946ca89928c37367c7fd826f1b4917be17c82bf0bde06940db91c30f2e1efc079856d0d6a26cc1d983852aee07343c4861b25821eea4d9c22f19f917beab283bb136604c215fc12d0c320be415f93e91be20cbc2f78df11b3204b417c8619074a3682701cbd311b5368662e8da09be3366409682f9057e088c11c8131074a36866d08fe11f6e0aec8174da19b423f241548fac9b430a9c1578ffc9b3304b417c82bf27d21e5c3df861907760ecc0d280f3070a55dc2b686b516fe0cbc6cc811b191e36846f88f631c060af47a74df19be23f8470682bd1f6d37c66f882ab06263fea6f8c3131c2536867f78e0f057a3f0a5bfcdf11b42323c5bf902103d63f0a5bfc1ed16fd37c67c48f75041607cc68a8c8f1e9d0afe09682f9057e0eecacc811f191203cc2b686b51b320cbc6d1cda11f123dd41058d149b43368469e81ff1a69368610294049b33470c30d823b03724b04a6142bf85f204b415f8c89abba3224b26902c9913467c12b8f74857f3224372866f0d02186417c8d99065e0afc35a80f30bdf3f54647965e857f0be464486810f2e1efc33786e51b3236841978477238604b42db85ef0be23f5408b847d057d366623b91c302ca186c35a8da10b6d11de1e083c308ee013a644c6190f6e1da41a48de102c9314e7ab8c531912095c1388f5e99133dc41328f5098a73d5ca0082772b5926ce11795728f1306dc3c481cc917b2ebc4358a988f270f041e18b4f009d04b61bf8c530ada26cc3c982f90de24d448c6812b025a368c45e49b38f26314c2b689b301e619ec17c90f51912074c7274c898cde1e4c8f44c538f161eec4d987930cde186412880a1002e001c3dd867b0f7235e40e9916106d60e946554b6b812e46e25aec3470ee12d3e23b9351285a11e25a6d1e9039d26ce17c87930cde43d4128809d0259259626d900c917b363407947938376186417c868307061edca5c9753019e5d3c127856d0f261edc38288bd176e21ac55048bd8f6e1c1445e91cb152d22f63db870510d60e1c4b28c89117a2eca435c14f24ee12f419b886b0766447c76f48bda1421bd23c9c619177e2a64382814f2f1e206c30a84bd175d1e1e28c96948c330be430c8a0e8e3f1bc42f586f48d6b15b43c3871f0f7118664d996ff1b3241340d5837f05f20e941a08df10d061a0433d866f0f1653843c98c5306da0d9c2a1854906460c8418f88bd0236045c9f4832f0eba1b9415f95d90d6a18ea15fc04f0c322d3480190a7057e3f3245ece430b6e22f470286e50bea45547ac875d0916047c9f48b4d969a2dac5ae8495169d3d661978f691e823e9c7ac8f929f4f38047a882c11ed53d6612b82af1eb13d067a08f4304ae3d1a7d1cfa31f5209547d84fa384d209747d34f69aa26467c70982b5205938167b491d51f4609741978ff9212a38147db4ff984ba0cbc15f81eb208d3e8e7fe8e051fc13da67d18f63058a380a45ece43117a11ea629c9b30ada41341bf83a50f1637c43378683068212c46cc82f918a60942721c3c108f2013a629c17b012e0dac383831f18b6314a71fcd79002e001c2b694cf22d614749fd4df1936637862b68ceb86fe56325e9c1bd17a526ce6cc904d06fe0be467580f30d06500c3db96b52386283c7fc8301136533ae17c8b6d209a06ac6758d99034a0dfc17c8df11bc21c140a2891b1c7e0e9418f83751cce3a441578e4c9bc337849388e43066e283a721c5571ed2390c1ba91569c87051472193711581390e1ba8e8125aa390c1a081c114ed3da67b48ad7156a2b141ba80b5230d3da60b68375253a0dd46188bfd016a3f2a6f8c2f923ea))) (q (ReplayFast.packedGroup 6 0x367639b96c69a430bbc1c183b699ef19c4ba64c9f84c24112618c3811f3d303634f8abe96f3393c5afd0f519112c960438d3c964734846184b21add62242544c6ad091e5b02294cc9f16be01b46ce8145151214a493c8c31081630ca294c873034a27b4572815907121d141a18a21066646f461980d10aae2c846168f3305ba1c142948e2517c601a48b38b2496430d0c8de874501a246dc6f88be306fa14a416a8b78951321cc0d28ae502b227b41c48c0d101222048d28e0716422c8c7018a889647202443f91fb066e05941d7901b16461df43e2869f26b630a2590c8091102469443f91fb0e5a38145448da116420bd40ed8379123605f473389bd020a33da590c37926b63a0419c8b209b431df41998735263a1f1416482b71c960bbc6d08fc695132a246174e05901221fc8fd833702ca0ebc591877d20364c743e2869b05860adc7028fe111425d1c705c6850ddd38163be931d0f8a0b2415b8fb696472c8c6ffc2d91ce930364f680d10712144c3a2834314420ccc6ff8c0d2cc622048d28e051c0f0dcc1be846101e5381606889ed071228841a18745066637fc6068e0386f23a726edcddb1d2138061bd8dce981b30ac16e90c10d3e129c712852910fe5b04030806917c230349938b229bff0d0c3a280d10a2646dc6f8837306fa03cc0568dff1e72598a6ffcbe105aa14a26f8c34307120ecca20913b22de36d62ce935d0ee136c6aa381ac9b430dec0794d9d96be327c6ce8809110246946cf92791b31367e2ab933515865e0c7994d9d901222048d28389237a0d0c1bb8d9998665a0c5624377828a36641b9837d101222048ec91a50aae4cd49098ac3150a1e8c1bb8705172e2afa6ccc1450b0634ec5fd8809110247642ab8d9d1b324cd4561877d06f23ccc3d28db11d221c14542891b1b3e0ba47334d9f855e1b5474a8e4c9b3b543419c814f1d020de45614d9994e22fe45914d3ba8520ed264fcc9f00d93486b548ac4993f05141bf949917fb5e6c0798e3897f74cd455f4bf98aae327a5fbc0bb25652fd6a73853314212f3e1c2838d252e2b125afc14516be155c4048881234a47645da840b11220de47998bb30a661c145cb808f06ee2d041be8e9c972f38e474e83ab06fa1dc482b909896ff13d49984b5f80da033c5db8b0d06fe0e2c3c5817706d653dcad5842f06da15bcbcd91bf22c2458c8664b0da66a2a5a556c37d2e2d24ee93f86bc88c302b40be406d80da2ab42308bf51a4224ec5fc8511161a27b4adb887f09ba2ff2586c93b17f211845fa851100da56dc43f91fb155a24ec5fc8d2117fa11845fa8b0d199e2fea586cd2117fa24ec5fc873700ee5b3c5fb493b80da2ab449d89ed08c22fd42898f2a927701b449d8aad96fe2ab249dc93b08c220245fa493b80da34845fe887f172e0e241a195e917ee223e1c3975480db01b444789ed075a0df40658b5f015a0b546db406d80da5dcc5fd488f88c22fd4690888f17f901b62308bf51a422ff403689ed111f069499a8aac80db2e5c2308bf50aae01b45fb888f06fe0e2425383b3161a24ec843907106263e6ca068eac961b2fdc2308bf5094e03dc1748b5f019602b46ee4a89867a3a3a447cd2117fa11845fa833702ca0d0c586965b17f101b65cb837f071211845fa855700ee51044f68b0d00da2fe4288888f066e01a4544488f972e0e241bf807713da5da45af80cb015a0dd46e7406d80ee27b42308bf50aae0d0c5aa9769179e223c5af84a311161fec03644d78f22135a230c461155a2f4e0d48f0688c32f4c4f681ab08c24c445fc446188c2457c5fd4bd388c22fec0e2c16d01aa0714999446197a64c2c556846117ee4afc5e780cf17fa1cdc0a792cb161a059417a8a0f172d11862b4846125c627b2230d30b155a033c5fe92bf179e01ac23044d782ee16041cc938109ae436a690d279172d344e28b83f897a74a245fc4b7f90e62e5a58fcac5149b129406a96c5132744849994871854a0a6cb47960e88e353c49c942eba9e20bacaf296a6813f0164278854d08e2027a380c581060a53dc3808870930b35047c98209211125968d587b68c33099c69d45f396fe11ba266c513151110de7748feb1b3a097c7c242bf834a02020cdc19b057e09a41358dcc857f36d4815419b9f223dcc1378d90826304c405e826d130904c6184830b2a3904b609890511efe0c5c82e40bd9b123d941398f7a80ef01dc17c812d07061a0c15080bd0f6e34749cd878b2e9e0dbc2b6911916b6579209fce7f060e3a7203bc37f00ed04c67798f89062241f203bc077026200ec09bd5eb27421eda098c2f9033604fc15f80770262186409b812d1ea21bcc21b81171c020af463e8f40886f0be4762419b833604b403b813f086e0ac46ff81171d8510de15f82f9025a18640988137027e13347a0419b85f204b415f8619026204dc09f82a71e820be4266413f825a0be430c82bf00ee04c409b8c530cf62c7c9e9813f04d209540cd840127323fc42018fd88337186415f8077026204dc09f825504d20be40968b1f0d8a1bcc4b282030b8203dc1588e07022a34940138540827f0be40968619057e01dc0988137086e04fc0138b1f03361704629867b27a61b1407b86f30be615044b2cc7d1f451e26002800f019917ce2008409080e4e64818454180961794a534437825a0be408f81150776) (q (ReplayFast.packedGroup 6 0x2e3493290a51bba0a2ca66410d822627b403583e900da1264057843d021a22cc5268ac29167044c4f683e900da02bc24c806b087a22cc086cabf185a137406a87f3021922ce0358499163e293460682dd23a222cca9a443d8226000c8de926f176a10f455f915f185110f64f68a4d152d044e21e800307d206ac9d58be102262e341be82ed12c30e241db48b9986622e4562443d80060fa420081ab00da10f46c193d11e5a4c4479884030876583221ec401035601b40528f31087a10fcb3d49138f7e22e454248bd871a0ee40b28f6c8feb021c66c470393da01b45f1849900d637742228d488cbb01b44f680af00d6360c2228d0a89af1cb45d996611e7d044e089806c888f032c70080f286ef0fa403689ed015e1a5406580f314020dec6e541138d2a280479d410f87161e2c1bf817706da2b940ac83430e8a5da46d040d38672244a053c2dd010302bc381400381020dfc3c583e900da0ddc0bb838b06d60db4001807713da02bc053810f028a034c6b6410f87d201b403b89ed015e0dfc1c5878b02ee0dac57280d1028a1c0c1688a0f063e394c1578ea0814f029c5d740d38196025c14593f3018d029e0408377000601dc1f4806d13da02bc1bf838b0f1605dc1b69441028a2c7416c8d6d1cea09fc065400381020ddc06783e900da043c0018b6713da127405383e900da27b424e80af10122214456888b0ff6220442c887f23f6144c2b08bb71676258c4b085310a6605bc0b882dd0d3e48ec2238d1902261f142dd865d01a6019c39c873b260d000e404888b0ff6220442c85130ac221cc57281a501a227b4057849d0e060434033806b00c60b744d689af0005043e5d783e900da3084040837716ce27b424f80af019e309c1bf838b0f1605dc1b6824715ca056406882dd0d3e043c3f987f5106e47ec8d282cf15be075429993570f8a308c39a834306650dde040837f07d201b41bb807713da06b40578d830196348434182ef07121edc38288bd161a2f3a1bbc3d306ee02040678d9f06ee0fa40368081019e26ac24d837f0712051426b8343141e36c46f980b50246377226bc9ab1646135c24d88091106488cb5f833d21de29c40b28e8693572fec61644d7a66a2b021bbcc2106ee0f4e0d6947686ef2af40b68081019e309c1bf83e900da15847fb9305116a13541ba9695175e2dc419b83892ab502061e98bb507a60ddc1f4806d010227b45d788091102392c5a0848586fa16f2040c3e90ae20ddc04084d7028a01b42b080af184a309c1bc935b02fa308c40b8b9711b25b92040c3d306ee0fa40368baf101221fc4308081184a27b2040c38b034a52cc04080d1011e12145d143d387d20ddc0368873034a27b40578ae501a215844d5849d217e144c440888b10b21fec086806700d6018c69d89b5136e000e59d93a70a6205bc0b884470006171442783d29a7721cc0d289ed00da30961bc8fae93570fa41bb814500da21cc0d289ed015e1584612837902fa205c46c89ab184e1df49ad91990f4a308c3828663172e30821bbc3771be234ec6cfcb0d176d36662a3854906d50dde1c48df11a76202444091a51b32367c1a183769b630ecc6d883b49c9747648d2976d0a66057a6f8cd3b24f2202443f911f176a37c4aea86b71c0f2a5c9d28ba29be30fa469d927900da202444288ad0a262a5c0479297029e37c49974d3b975e2af40a7816d184a0fa403683891c0e308c8de8343184e1df4b438b7106fa34ec5718c209c0f053c0b68c2524f23a526f8c49b0cc62f7a617c53b0a8e1ee25efc2b5059a1b7a433c7710e7e1cc2294d415247d0fa629494690a5206a470390f723ee435c27691bb1c0a14a42b38e0725be435c27691bb07d203cc8fb90f7035627b44338c2f17be158c1bd816d015a053c0c1881124463bb2433c5291c0e435c27691bb23ee06ac4f68e4b10cd0fa634282ef0e3e1bc41f4842d1be1219e0b68bb710ce2ed2725c5291c0e435c27691bb25be47dc87b81ab0ace3b7c07984ed2376392c5f1935b17c13b7e1c4837d0d0a0bbca20871f0de21bd41f49583085a1b0a725c9ed00d60e240568e4b2882021c1ba8d409c970dcc7e54e079c0e5e6c1bf80f3028a5262703ce4b0a52381c87b8c289c0f392c29481a90ace381c9438ac09c0f392c2948e070ace4a1c5d94ec3871a1e443e884ed21ad381e29481ab13da381c96f8a4d17c1381e0d589ed0c8a49bc0d589ed25be381a725c5291c9606a454b915f1769392e294926f0ea606a4702816d22be30ac9bb8c3297fb05b49824867af2a219cb244a198e0a1d823d1ca19260514a6a3b8ec3034a27b421c852917fa47dc61285631c96309c3be8edf184605141bc8b971d3a1c141be87a316e2235c0568f7c9dbf47dc9ad8c249d8710e42948bfd23ee3b0a74acc270e6e1df474a4ec3957a05b461285631356309c3be8ec3184605141bc8891172e205c382904e9d8705b4613877d029e1cdc74acff7219d393619e82dd1cc92ff621c85291842392c6138e4d087214a40a28e9d06ea0de45fe8c249c9b0dfc1be83ad184a05145b8877d142239d446b82e3102a27b444881a502da2af2725c4390a5226ae93c8bae884726ac211445bab6a4e0a1f4c6f508aa0fa422d4e43a05a0e9c83f4e07949a2f8a702cac515864d6c5604e038fa244ecb9e4df1885e1b0a6d0c8a10665) (ReplayFast.packedGroup 6 0x360249dd0fb1276221a5fdc75107bd221e2c088868cdf07243374be383920a92072c04f01ca17ba3fcc0ad0ff12f86065856b2a212f563be8a10979f1474a68406d8aba1584036484190820db25dbc56524c90c6e18d942291e7388447947598a361594a6280c71af21d6233fc1ef19e90bde17b867e89b31e2c26c4bb587523a6a254c0290951261e13989869767045c9ef48f98e8a3262045c5bf11f100ae045802a8ae75a642b9432789ea0c9a5d7c1fd28650e663c88398974f0a1c8594587804e38d2016c4410059103608a858685130a2420648eda1ee3b6a25dc55d09751ace01488ec8d5f1acc35786b7009e16da256c74509591c361de870c90bf1e6442f4ba38f325bd25cbc09d1de12e363b49742897f177425f4b8b9c621eda4b4c5d512d1172e0308d4682d7158c2e540fb82d65e0407f80fa96e3159428d82a5053a025cb384b41a34a539a59dcd7913da33240774b239c260ac48164b1fa5e24aa2358c0d501b22ae21fbc6ad07ed0dde358824f06ed2c762be874f2519247e24886ad123d120e3568482961b0aac7fd4af3a52e2b5256fd29715392b16298889095871c9c86a4ac1a20212ac2db4abda2a626b2551c07d21e11dbe28f87250c461dba54bc6572e1a14ec91492149343013c2be89a094e30d9ca43836c945f15acb8686731dc5280638280f480a712c402949edae5a43324dbcea7100526d67258a1e935f462c4d6c4b1119615ac8809760935715840478a2310ba2ef24a5c743243e440499c44838906252ca504993a4fe1e54880921f25190f761ee84ce90bb02bc42e95ae92974ee49734913857a3fea488d1390d2122f61ca80ad14c522e629f922e91670d2c1a8833091631d0c39f910c90ab526c56c4509815e14223fcc0b514751fd613c8d768a1314240be4345868a4e723f9c53315bd1e8e281918b2ebd1e6e0568f8314211e660dc81b7047511be31c846e8e07143442a46a78d3e023a345cead1d7a1b4473a43818702518a33fc6310de919e638c8c3a8ce71a2c33c466f8b3a189cae0465d9b5636cc1648d968a4312e43cb87192ba10e6e775815907361d3429085f71c05162e86683048a431d341cd958487330e640bb837089b33474abc44d7930a0cba235c29d2c860a8222dd1db2cc51126a4d8a9e887b0364a574433897251da214c7990b1510961398eba87ef036422443ed870e1e8a1f4d64726ea4e921bbc4330cad0a4e1be95cc829b53d414e41138cce0e52086c3832c1500de16d903e8007000c5e98003021a0fa403680370f2e4afcba980770f7e032c05a811305ea10f2089c37f2ea61e5c3df80b500ee27b495f811302ca54dc507838505264a243c585690f7619bc3dc97530f2e1efc95f857b029a4b0c27384eb0e0e4fa488c8d950a9211e4ada95ea829b27b43cd814d0fe6447c703429380d62a8c0a79178822727b4517808705aa337a01bc10d00060fa403680372756044c4f680af05260bd417783768527044c001803727560fa414983890cba2e32149c3e900da27b4057800327560ee41f683b68227000c01b811307120fcc26b41138006043401b85950a0a0be445e83f307d201b42b083b9076e0cdc1b9837d1c0a22e4489816d016a060c406911f070e519201bc003021a0fa40d5829307120e941d380370226148493285e707ea14ec23c95b5030e2914aff863115ba4eec11e4113800606ac14983a707120fa4089806d13da02bc1fb89ed088a116c33f441b838a2dba1fbcd4909322e32089c9ed00d62e3201bc29307420e9c1d28389071a000c0d589ed021a0fa4036846b0852044c2908af3296e18c421286f5006e19cc20d83f70d85109631893eb084a090a089c293074e0fa4036838d000606ac4f6811301e202bc3cd84d900d63524222867e89b315845ea8be115461df40b684d888d7044c16c846b17450a4e149837d000606ac08683e90d4e1c0c290926507ea14eca668479049a56d4b1c8a448e070434001953707d201b44f680af145e021c2bc89ed00da1c0c6a18d4909320e1c55146a786fa538417781ab00da013c35387f524ca14f4a66844721ea093c5c586f10e3e1b0a3fac1ab01e20df4a9b82ef145e021c6768d35056a350a3cdc48709322f52353c0f105de27b4057867f9b6e354c0818ddc888f19fc31286f4887b28bc4a54429800606ac07883e9019601b44f680af1aa6111c4888ac28527000c0d5829287db0df40b28377819628bc3fa4293828a27b41f4806d015e032c6b641c5800a0fb2089c56118662b14607816d090e13645d3879b022504360018bd3021904d61c387fc822702bc2b084292d723c3a086c3e900da000c086813513da033c0898abf185a053c1c3917882270fa40368003021a04d44f6878b0ad20dfc3dd8659019e127c0898ac5181a0b7436f88b124ca1fe46b58aa282270fa40368003021a04d44c9410d822627b408681c5185504361f4806d022627b4057849f021a22cc561410d87d201b408989ed093e043433182dd256a3cbc1498efe821b0fa4036811313da02bc0868c2b1586127c459410d822627b408681c5838a2afa086c10d022627b41f4806d0ac2000c24f86630d4e0dcc1bb843d13262b14606877d05ba474445488ab23f647649ab879f1582443c54b499393da258e24f80af116703544c99488887b0e34937849f015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d3c8df870506360bf41b3828115922b1c5398607159a0b6c34f90292ed640921ffc06307de0ffc215837f2ee23a74b7f8d8516fa0cf4834834116ce0cbc23a8a128857018c3c5837f071605dc1b597711d3a1ad485c43ff87065dc421583fe88eb01a49428d4088575bfc2b684b1071e05641c185810f1605dc4398ae509ca0dac0d2809f085611d419185031d3a13048df44758b0215341c784c90a1211d2264c38f02b2160419c833d165230d4606869f1276423223ac1a520d63a0480a8b3b08e60adc832442b987a30e452d833d05ba142481643ff870630b41c1842b07fe0514a918e8088e30aac709442b867a2eea1ffc3831d3a1ad485c878b29690fbe3cb87bf07064bd4bb840e380825dc205cd101108102260d2887280c713240318089072a2b2c05c8343177902e65de837d071e573461b8a2514b21d140ac8331187e27244e6817701720ce459582e9181a0b7434f902912fe4404b0240b98a12038a044c0630992022454380b906862a6205cca99017227bc1768cec87b747fca6840b981ee06b405c834714e601a41be8e2b1a0e361494240b981ee06b454c837d07120fba044c0b901120f6c50981a510e62d0a1edc94d129e1df44a880030a3e16042b1838b02ee2d0c0ac874506862b943a4833301862d8442e84ad16f5022605c877d12a2000c044851f096216041be838b02ee53841ff81590e8a0d0c8f38ae50e920ccc1988a252b9a309c06182ff14aa28ec1ed95d90d3e1afc221908487ff0e2c1be83ff076e0bb451143ff834a288a044c08901710fbe21583b081c73a0409d80e281b30eb478e408981ee1df44a880030a3e12c41be838b01b202240ac87450686479c572874906660cc417f8c2707b6576459d86bf1bb50f6e2c087a300ae140ca70817707fe11d40738021038e376c8548039174656a415240e39d0240540a090a9007234dc0828dc281130e2c1be877d12a2000c28f84b10b021a14044834706fa41fc816962521b902261be8685071605dc06c94e101ee1df44a880030a3e12c42c080e3090a259c4d5808f1732232c2b5894b07b62e3c0448ae90c660f5c6bc847115ba27b401043db92ce0fbc5d2927f13265ba40a58705136e3bb2071d4e102ee03dc28f84b10b02417c74090151b0a4e5c12780e30d323884854801f02a604ec4f692751b3257641ed874323d91a6680a8d3716de04141418dc281c75894071468585d21214284d06909c30ebc793448586722bd2215c31506723c5206cc37d05de573474e907f205a0d0c1a38d8503be437205ccb810172121452d40b98ac602e461c885d01b230121e7d34f1dd9036638180030ad6232c28f84b113a2273c2c0838b02ee252c5df815906860ccc3a480c3896226ba05cc0f706fa0e2cae68e9d068e361494289a91659018e264806300cf2b2c566935b1591018e0318067072a121452c406780c6019c9ad8b7d090a295a033c5631702273c4e88c3d14b6146419e871105da06941be838b10e6019c1a48a2480cf06941be838b247e21cc73580e102ae493c05c81c72bc21a62031c0c300c60e5461d89c7139630fc61b8519067a1cdc233841101b2208460180af093e05f4408881310f2488c91e885b284629a40b086010c061c245958bbd00ce0ba41a08d51085503665f4846700060cf428c83950872463c1eb8705177a508c45d88c3234a20fc8c0817d063a29a40b08b2b005e041417483412031018e07b856319322df461e89bf138630d43be885d12a2300400180d90802463c1eb8ae90e0a36141be838b18523a9c84088d710062054448817d02de05c405583cf108e1f640318d4102c200cc03f83372a75036664c80f7158a2f9a061c0c3072a30ec61f82ef067a1cdc23380030a122fa428e8685180602bc0be880d10222184911923d19ca05842ff84e100c2477460a80d92ca51a168c783d70d0a5b34382845926de0294a8745098e6e0cf428c806b02c2200440187e323f64694462921302fa1d7c3e280af0bfe1a6c7058c02818703dc2b18c9916fa30f4177877d12a2000c28480c3180202bc0be880d1022205c8fd922311b21e9432c86f10dea1a6c31887c51652138c26a90e8818715ac1eb8ae90d0a1b0422c838b13da030c0a0450999322f9c0358b7d01ee2aaa264c4c923ae237c28483f313e5142656c852301ee1d64568850925be2acc057849f02fa203434e8abb07ea439c5ec8ddc8d3b218424f869d2bdd142687b85088eb343dc28491e324ca23b42b283ab2ee1142655980af01ee2aa4284806b000623cc3ac8ce891bf13248eb8cdf11bd33b61be946699bf1df44a88c2091bf2a3c46f8cc986fa5dc246fc8e311bd2b160358aab86fa332246fc9f50aca43dc9328ab5155623cc3ac92ac89932f4c46f8ad515b20cf4233800321b22a7c93288e313e6146c554806b099229e41a090d711e634f246fcbd311be051439697831d7d237e5e985651932499447189f1154e01ac47189f10a36435c55888f30eb24ae2233c73716910fbe1f784a50d3a237c2718eed1002200c43091a5158a119a46fc77d272a1f1429892eb11bd332674e8e211a811d263a48301254d32663888ea71176200ca494c33870630b6b5b977098571c6438a8c469853158c8cc4c2785d233343d14c25a342308697a800287ef2e4c1fb8ba8981f48746a04c0d8e9e) (ReplayFast.packedGroup 6 0x2cac33282cc82bf070c03180d91d3a20fc0af902d02d60fbc61d8c37067a0b84b0a906887df3a741298c990efa30d424286651f2658b4845415f884a018c06c8e9d107e35e412982f306d205040e5813b07de3e4c0af905487df05040d28e6a86d3094c01c803f07de373a0e1c42501ee018c06c8e9d028a094c36282f9205a10cc7c98e4f038609b490c908b087215ac228844d210e3c9c8408f5d06d23502219cd7904a658b485e8251255d05ae212806301b23a7441f8253187a30fc42e8711034a423c0b593b10072393a212c06301b23a7441f8d79028a094c9b28dcf015a1fe452d8521119642ec1f7cf9304f2097c84583db82d23fea171c6650cd22ffa0b5ce6b028103661bf80d907562554031825302d603641d5887306821f8c71c82ff2d323c4c76a815f862207041ed40d980c605ac17180d9028a3a3c19e83390006094c1c487031c722cac61d83ad0b2239d45f4843325e2460c7548cfb080e3ad42e9901d065a4d746cd40d98962018c0b582e304a60e249d180d90672057c3a2851f0ee61ddc47c870507de0f6c4a98425075a08ac10f8e3918f60cb445e84c506a60d444888e16884b147c3a287730962094c1c493a3084a22f446f84c512761a5452987950c9a10bcab38cb9215e1534184826b06a637021edcb2b14e62cb40b683da884b147c3a2877304a639d421992f10ae6412c6fc89531ada1a54212443399561f6472443ef8a3e1d143b9871d11f21ddc25883892746094c2c0887302b2479c0bb8089254e0eb4199929b06aa030c80e85b717c21fe46b6893b098a44e20afc06302d612c406c82e302be10ca06cc0d907dd10ce19e843287df094c74790211af2163c7c48751217a0bfc128902682bf018c0b582e307124e8c57281770112034434683ef067a14844e28c3b015a1df40be879b1026205c61a87f711b230a40af87051802463c6818be708d2304a45ecd790712486401c8e2f0282056c79a443390ba2b2434e8c3a85c7094c97a8003028a3a3c19e88bd0e5a3afc38c843303560eb417148bd8712148c3a294830eee23e49ae8cab203a0cb2171ce7504a61cb445e8a63213235b4171942525f631042e986f49277094c4c48f2510b70d4480947d984aa0d447304181ad1e24420b5c37f0302000c286806302d62efc9bd8bbc88cf1df44a8418186fe018c0b5825310b6147c0c08467066e2efc5de8a990efa05b41ed96870e0a2e642b588cb242e534485d812c88cf216c28f806304a612c40b587d9068e15cc1d584671da91f661298e8f11be3e242c787d891bf5bcc9d887708b1f3314129826d04d6095483c8dc91fde48641ac8ed2890b158c136826b1f061e920c0c85b00c605ac1c5858f066e12145df8bbd03020694462c2f3077106063be8a23118a02b4047817d273a205c0c048c58f36288a2c7c06302d6216c2c78e6b0fc63c7245dc1f51e9d163e12981a507560eb42c78e8f20421fe413588cb21763e2245ad35b1595217661e8acd22be30fa42dc06302d62efc5dd935b17791f8e71c8bb50ea2050476a803904d6360a346c06304a60fbc29080ad0b1e0eac7358e3922b2360a2c7ce8f1b9235e49b2452194b24d6c52b43ef987a326461f416b82d61a3497a8003028a0fbc29081ab1c71148671c83ab075a1c0c7478e7506722a7c5148afb23660b8c382939d011d0fbe0d48e3887b70fbc448431d87b63a3a0b5c16b00060dfc2869523028a1cb4677852126f62f1a0b5c37f04a62c7c471851b0aca2f4ca69858f067a1f8c5e38a27153a05ac382831c908327cc9ad89f08b1f159428d94d704a62c7c471857b0b1e3e241d69021204e09ac1ac8be11b9114863f18521188d20fe97a8144902309ac84e475998961e8a3aac5a10ea9119e0e08af487e3390c793416b87de05aa166c9112115038e9d88f9280c7018c07182cd07e2119c5be869d072a1a361bf8c2c88cf4d6c2339603072a1586541800287e31a743df431d96ee535c09642cd829e05b45c087bf0e06224400188110aca238c9118a1b1dda2d620c0c8d90e0a30a2071c0e300c606048e7800283030b3403180e303020c746198bbd06860df41c495cd0eb230da18ec2cd00c6038c0c0831d0ada1e2c27283f08a57465c99943f18a561d6461a431d8a5630ea166c0630d3a038a0c0d2f51991038e03180e3030230cc61f818100c6038c0b68cff11220e14406911f26662efc1a1837d2b9a035415a82c1058e0b3452d908d05da3f5cadd8fb0837f5344a6781551441060603180e3029e05b461e833d19324aac7e58ce5187e000c0528803070615b48d2883f0a1206042b08c050d1a0a940df83f10639038e071884129061c148d98c2090834bd400191b318560e0cbb847d981b24082071c14f02da1f644208003273e2044911886f066e1f8c5e5838301c521063ec88412d6e2f2a420c7d911c62f2c5158bc92f363f2c0578ba08fc70cf45e447d982da1c0c4488003101a238c88f933301aa28aa295c33d070e053c0b688b52d2a14ac95b4759829e0e1c571852b11691a761c38cfe8d330b7416c8b268d0b41a4aed907e8993528c1224475a2a6008488095e6885706acacd43ff86fa0e241d8434d869a0d4c19843efa4f630a218dc645011d018e03183ef07fe2a1c1c18a992ee215b4b7f8ac90a320cf41c1906906822b2456683892ea2)) (q (ReplayFast.packedGroup 6 0x3e4c2e38fc7009619fc0eb85e1211218dc2e8c5d10fe9041e17c908b05e2373c0fc81fb1f262c0c0218ac509c200d483495e52ef5010e3628dcf1f8e422c6a08025008642242dd82ef065e449c05697310a81010e6e78aab210e010c083908108b2266a581ca0705de452a555c5d305de073a0fdc27905de0cba0fccfc703f62aac27081f91a820b444d4827d15ff3fec7938add8576390a50dc2ef17b907ee56e8fc703f2350455581fb0ba626c450d4add95563f1c0fc8d41158a07ee84481fb0a112b1637485d3143734048ea41f983f214224d4caf72aca17743b84503a5ca140a3f1d42d0d7e46249a88a1a8ab307340e5859f23d112a629e938c85e30bc4254897d1f8e42342ac827f05f512a62548fc71ff604643f144a985e23f1c7fd82fb051e1fdc4d442f185e225f47e3908d0952156608c87e4895325f4846908b012e09fc062803d006242046a0908709522534709440387460d0ca4b42f185e20a3c01d88a70ab23f1a178d1d50dd2422c7e38ffb1f264224843826103e20004201832f057a420417894f91c252aae270977c80b7016c7c74a83a4f231f2536c5d3227d19464be95d48c9f19442fb8cb318fa078c1c8874d00ba1f442a3864f2a6119462f586bf0d7625fc3289347227d286e2fa847888cb11948b64959894a25623ded1490f7927be4f78a1b20c207b47c64a4593fa01ac57f4a3d800a086a50dca1b13dd273e4e79082944b28947c68d1104223e02512ca25040a081c69f4a25a0c2082469b4a1b83f607c47c04a1383be07840078c9a93df3f147a382071f75273e7f982611f150bae28d82ea8b1f03542c749c3801e001c04249bfa26237ec89749bb8e3a464a2e7c56b0b9d26de2d492269363174c89e47338e661dc2232c58108c9253e93c887c922717ac2e9863a913f00d4668478d804a01c2236c771277e1d043c6846c841b083469f820b20c10836107820d1a6d100e201802e909f171c892818a905b042c41347ed822e0eea3f0c0ff104d161e1c783b28ab3244c709440d9ff6011e160907e800300047c9803b051e253c0008f93051e25f47fd80471a8255547e382bd0819011e0008f93051e00ec21c80471f8e25f47fd82bd114e384a023c0610bee084c65981e3224e384c02390812e6237bc014884f0fda1a84038400192fa3fec321843904c2161c6a095551f8e07c4aaa8fc712fa3fec13086430b76421c369866b113e228c41788290ab200040eb45878b7610e42c3882d0fc21f6433549af88021fa4434908693573c9c1d389a9857641fa4bec65311bd259e216953885970b2c709953323a925562f18d410872114484390812e621b342df89bb1bdd25462049086929f07a40e5494d8232025c9b28e9c90873504421908091bf09fca2448d98062441a452d16f0a2d1f961658e128237046c793440d881a384a2cbc28323190f46085843908a20a6484081e9005210141e890890db237bc2df8541109a3f1c44d82150c2641a4bbd93b11d390f4601481e904323f1c02580710fca1f9c41788490b2e0f42421d7311bde5b2c0f74779854e3fea20bc4171ff5176e3bc8e9c88e30ac4709443b80ae3a32064c0cb051e094c0649086884b11c465984252059105e1538fc6805f10ec017432991b20c9e24e897c843716740f14193832628f20f7c6c72a9d03267c98d41199633344529081007a03240f4898503de08140998417082a3f1c8348a450be20c9c8aa83292c49032601e85c71a82009c0c5882b105a1fac3f0884311be25342ce85d10bb6422484784090da62ebc06480711f8e41a4023821b03c5253601e8d4127320fac200851d00e2011c024804b1c263f1c8b791dd1c39237e07b849d094e4f2c46f866a914b3e4c2e38d4119963334202843b0d6600bc42681e9130a07bc10288a51f8e41a462685f1211a0c9c3748c5d03c60c7c02e910916ed252eb3794a50c1d24ee0f889b129762942488c5d905222bda47ac27d26a1237e3218ffa91b3236424d95bc91b328f42508a2c917b175c9cc48758572423242ec5cd0d2d20fe90e82a4902f0b14846479b814a422c15284410f35204e1618ffa8ff310fc84347f787460e9cbbe83148feb420435990868fc70af470947d98da6421a3cdd13121011b8e08f8e4e8d430404843452180d21482346c0312bfd125e165908c846b4cac5eb849717e108ce24b8a3a843707a411a8233044e086c8448d411f263f1c2e09543297626c2305c69f0d42305a2c7c06914d9157e0fb81eb03ea42246078f928a4301ac5814517858a384a242c25f1b9d11a616886e30c0e0c52219c55f2dcd0b8e8348f932efa0814aaa8d4082270b8c61b811318051096156908c85c70b8c5bd866316c10fbe05680b514810f6e2d085ad0d210f3e39b877d254506166418e3b04aa3f9a071c55d24e621d48e6881711a60614299964a81b301ac28b885324460f3a031c15f01b2018c74e81451af215b40718039028204e409d860a81c7094c6e783db04a6422c3db827901c50f6eb168f9304be0f6a1b4c1410272584a166c26b1d95070e79187f51d9505ae6e18f8104f2418a0afc0d91996333403182531d3a051441f84250386057c0b5902d08663e4c727826d243200e4845856b119604e4488416b9af205146658ccd04a60bcc1b481410272072c09d8f9316ee070447a8725098a) (q (ReplayFast.packedGroup 6 0x40e240519f26142401640479ff600b4028908d19660b8c0238e1280a33fec8458043005a1b1c452908880873fec845802d008607a40288213042e085481692af1a820eec1d986b31c26062c6e7808d020a009417388390fde1fe405b418b822e0662028c04321163fec321802d1f260984064902d055a423410d818b00a208841d9821d87124c3210dcffb03d2422c13085c7205a190c111822507760ecc6a080270d66213c4138e13015e03dc0cc8dce831709143598341030e384a07cc1e9044a062c6a040c983d2087417482f305ea350450a884f0872480a021c0431ff600b4212902c808703247fd908b199a332c0168043043617dcaaa8cb303c6350428b8e13000a42242e281cb05da0a3c6e780f9140a135c16097628b8b094c1338dcf00021e2210dc02d21163fec0648043211a086c3ed84e109af3334665906909ae0bb428b90890422227c6a045178ba6016c62e44d7a0d2501c84482111a822bdc4d485dd2ef62e0a10dd08d21163fec12982671b9e00ec45385168087190c17782f9224e501c10d8043210242246a08dcf2e2617141338441228503268458ffb005a3e4c13080c9205a0a7419782010406350476b908881933fec8458f9304c200b43f2908d2aaa32cc26b80c90c9e2612064cffb21163e4c13087e5211a00b4aaa84d71a82190c1978b27109e0a8c17680c889af1ba417784d68fcb422c130802d0a121f6e168832f0fb30c5437cc2c31c8514262848205040e4224aaf8d40808f34cc02340c98872032233fc6f9222d19862f8952c8bd72a0caea419980ae0664b15420d841a409480a82111a5d17a6659812a8ba30e2443e455f833259ca02ed279030d016e2f8955d00ba016a20cc5f715064622202c5f727a90b262ce859f2ad6078a10dc21315ee1674ab1404380863294007821a8463087c8b786e90c9d07e652386ad14c1042610f82f92aba00be0028bc2805b00bc0f4908b1f8e042481682c903f2373c01690890b761b541588e130832157c2e8402da11640b46e7827303d20ac47098419046208bc6a083b30566041484685eb0ca60e348c486c30d8a18c41739087137e20ec8409129080a00b220cd02d054a19820fcd02d1f8e07e41588e130cfe40b47e38419047d07e6816908b0c6e07e220bc25304a107e681681e90562384c20b8f9303f2350411c8b96882f06c411787ec8593042420b902c82133f1c845802f0bd242243bd8ffb0fb207a417482f30f36373c17a82d10fb63e4c08488f5211a0b241f841099c260b1c084907e8fb709e449d8b7b142a128c843479b8b7646340659107211a10e401e803110851dee4d58fc68bd300bc1748fc7211607a411582371f2635042e389ab1ff61dec6e782790056384c9a885e921191dee8c6908d129a1f922e8c5d11a811de621c879a8d672c34816467f850619869a885988c6f1b5c84341f98b8e07e22afc22d172d0bc61eb911c83f700ec8958bfa8363025c141946e8237101c3bd8dee82130e240474043851e51ba017c0431f8e06c4017908905e218dc0fd902d03ee373c84586d5210e04241588a050236384a0fdd02d211207dc19782f103f6157a31bc0431f8e00bc84482f1205a422c2af803504a64abc13981cf1d0a373a2afd02d03ee422c7c9826d065e0a9420cc2af056241fc709838b11cd0bc681681f721161b542dd8d4105e210642af8dcf0ba3041401289510a81157e0fb8636883340b48458253255e09cc6e78e8519490bc66a0908b0b7640b436a8f9303f309b40c5c027105a421a017c0431f8e062c6a0921d03163504845902d03f2157c1978f93054a421c0fc82f1080210640179080831706c4816908b03161744843463783f60cba2e8c04b0abe07e436b810b164e0acc173908d107629b44d784719e7220220c5d08b205a07e42af8f9308e2062c200882b109a0acc84685d1227d1666159908c88e3012c816908b1f26009c0c5882b0fd601c40ebc10b210d06c60eb86f5205a422c31681f90abe0cbc0d88d41107e40b4178c66108e106c6316855f03f21b14843810b05ce20ec41c88290fb644a443d818b0d663e4c8409131087216640d841d78dea40b484581d705e2350437882b11c26422c81681f9210e17ac7709081243a0cbc8458f93054a00bc200866085e307e419786c500960acc846908702160b9c41d882903163e4c48989af1b9e07ee141877883f3094c139826d1b9e55cc7c941d78abe40b2083c0352bc9010e178908b1b9e07e4021810703ae3e4c176832f224e33f405a81fb0cca116458a41fb9b9e0bb419780b508b22c420ebc27905da0cba015c02b210d041e02181f905e2373c7e3908b0c6e010c08381f905e2373c7e3908b19963e4c13c832f05461fdc18a907f075e41a4164908d058e194c18b83092ee2384c0d690eb211e3a7482a851f032e1aec35f8b1d23fd010e17c81f905e2373c84581fb1f26286c021410783f20bc408381d70fea19fa412c7d921111fd66e7908b05da0cbc13385591ff519fe6e78fc7211618de168863704fa3fec56e83148c6f0cbc89380ad016a28144fe86650952206450441d783f20bc46e7908b1f2609e419782ed03ad1786025878c83af3f1c0fc82f11b9e422c7c98279065e2944412882f1056213408381d71a821fdc18a907f058e384c843843f13724dac7a68b0e83af) (ReplayFast.packedGroup 6 0x27ec87089fe808f009c168804b199a332c000804700e23fec0248cb322de0e448468f93130a02343ec82fa811b04641768dcf04be0cba024c001199633340258027008e01c40248ffa80e3193414082c927ae1a442b780f88093384c40b804700960004323841904361032023c02705a2012c00080472a663fec024908d0df23c9a024c001030e08c415c9282808f350470986a11c26012c013821f21120ba41798047211a0b147fd942d2baa421c23d86cd03f1011e70980270096087c17482f30002191c2fb82310d7a253c7fd842512ce0b04bb381e6804f3504000902d008e009c107820b21121b9484682b70d09009e03880470096009c7098cb32e8e1bca013c071008e40b40258d4110ea03fc02486c500021b9484390890812009c3f5883d05ce0ad4155825320fe17447fd4071a05a35040eb808d211a01c40f480470d8a40b46a0800103ca07bc844408d80e207a402386c5205a012c6a080010dca061c843908906825104085840920d209141dd823503163fec6e7861b004a0234173883b1072226489487ef0c262bac05b977b210210e42ed4071808e40b40258d411c2621d4709902d01fe01c484481e90d8a0004843840902523fec87a8dcf2cde1fac41e82e7056a094c2e8907e8253384c155902c80e300043728128808f40b40258d41008e422410781f500e203446598325211a1b3c593823f03ae281211fc1a514ea088e0a78513265d07d68168d41008e4224107804b000201c40fa908d0d9e421c20482ad1ff6588411a90f504a63e4ca5e8dce83df0ab47fd9621046a094c0f78f9283eb061c1a082b9076501c68168e1310ea40b4709804b0002191c2fb82b508961aea023c04b0be201c4023913b03cb012c10c822305c5011e84680471c2504a6023908c80e33334665800100e2088c1d9838d195901c62e6805b03c9012e0008fc700e2012c37382bc80973f1c81685991f8e3504038902d025242240fa86c500960004843810b08120ac4709829905ce0a9c41d8ffb0fd243d4159412980021b942cc40719f8e08fc0948070857b0b2c846412985a20004094953315fd04a616880011c260af41638ffb1c8643d4140812905f501c67e3902d0b323f1c11f8b231a8240b40fa804b000201c48448299210e042c36c840905ce32fc013429984a64d4464492fb0c3501c600085cd0faa32b2013c00110d201c46e7802705323e4a1e8c955019508fe200823f000254cc3bd8ffa856721a46e7423f880207a46a08fc7009600048168b9b210e042c159908d07a21204844823f0db2102497d82e71b9e38b441d4481a05a000465682af08970e3483f43d1a05a00041299351275e32241e8861a88033f1c7098da705d2100416382bd20fe3fec1c687e2884b421c6a080010896032c2eb8dcf2102107c49e4401892e384a1c8c21306570a44a8443258776276c1db42e3a8ce454215cc6470bee1aec1c88186846b0a14b1042318c8e45d2110c59d044108960c98a5483cb325c00a85f122fa173431c85250372191c25a954d243e0792110c5a70d2d086e2fb914d18f907fe0ff8ce2811700a4045421786562f945ff84811821080e5e68234840353542a641ff9a4a097c68841ef8b82009c41340f98c9a03e20ccc00f106904263178d0e81f31e2c38340c98c5e0d1c11e405d8e362e2a028c5fd235500b62ea974a805725b46bb4001805a422c000802b225a40b402881e90432085c10a90891a821b5406485971b9e09cc08282e7107620e43f487ef00ba384c07c85d10765017602e86f52b7503e6012902d020a422c139966f233610043bc40c9a11600ac0168051043242242dd8001225a40b436a82171a8208540f4908d07760ecc15c8e130316157c6e780f704e60b9c843883b081222640f74051805a0004015912d00a217dc6598c7d137a165c2f4838915ca243a028c02d00560004896902d211a01447098c4f056e0e2483f4051a25a011e15c902c80570004016802b008e03242fb805123120e343c89279237653ac0088d85259a5cca028c0511f250326023802b205a0004016908d01922d4415b82b920fe384c1ad805703160eecb1b8347068237840f393ed16ed0326015802d000240b484682b7057241fc709838911110146845902d04da171c36280f90de9011e7c9908b005640b413685c7000200b4023908d00a20cbc15282b7057241fc7098c4f03160c941dd4051a1163e4c2e3902d04da011c0ff8201040641a46a09089191e17c41a1831f0de245ec5bb40478bee32cc20c8e132ac61b146a08201004e1f82015cf93000200b401580470bee0ba417a894f2311011e016821f211207a4000908b211a190436380c905d20bcc023402b805a0004015840505de1062015c02d00023e4c845908d0c8217ac028802b21121b1c0848b330d5a2c640cc8dcf04f252b419780af05da28120ccc27f114250b423d410985de0be419780478f36010a015c02d0002422c6668ccb22de3174709804700b6167c46f802b1b9d011e1778109065e010e13c8dce8003422c6668ccb005a010c3628001008e40b436a90890432145a023c00100861b148458ccd199600b4109851710490006021908b000218dc81640018086422c0168001043e2092000c2d11ff6422c7c98261005a011c197831505460bb47218813211a17dc11881e32112)))) (q (q (ReplayFast.packedGroup 6 0x2fb43e691911886340c60e4171871606844cf8ba1133a05bc5b440d9849a3eca055c025071605dc4048883110247648d2887f23f621842ab877d057e0de420580f50e06224423096e71f5e05f438287170e16000c0b8843f0d8a092c0558b9d12e625c48c78d0307ed02ae36280ab014a196438288091102469423088830aae056457280d1123e12b435486a50cd6228c89483d501b2128c4cb89951061128e2b5918f25ae2f6a06cc4a301b112b64048883244621fc8fd88370a261f1439a84e3116e058c19b810506660754167424b8c8620cc125443fa446144c2c1843f09c61f1434f86a90d4a274c4ea8830887f1c140b18eed00c200041be8b57231e2d9215fc38b10122214456888123b2469443f91fb01ba0de407a870308c23ebc0be87050006068421f8173057e4a3c577837d05b21384ae6443f8a3e10fc047928f094e1a7c16e837d0abd10fe28f838b0b0205644d083430e8a0ccc9d18775056205bc2ff863316c60ca491d42bf868e0bd49ce83b30e0a0dcc6144173871616040ac817315c905be1be851f09620e2c0bb858102b20d0c3a283330e920ac48c585c480cb129c34f8d68804b0e2c404888123b2469406e85810aae00941bc840b01ea1c0c51592130f4a2994382800302b22b940d084ad1486198c530402582ee20244419223110247648d2887f23f6218428980dd0aae1df41bc840b01ea1c0c44896e702fa1c1438b870b000614c40b8816f057e289c0ac8ae501a200942a98a3f0f0a594432f80b3087e285c524837d05de019491987c5056e408a032c8ff12061cd4271873b2bb2058c98380651469154e48289011a06463c52494e9146900962058809110246941bc817d014a47642ab96e70cb222440b781710a621c0c00180f50efa297492d80251bf6292215fc703000603d4382837910120e2c44080dd0b06068428f85c723520afc2a945c78e06000c28f80dd071603d438281a1101222048d2837902fa47642ab96e7112205bc0b88531004a46a404740258e161c5c3be8883244622048ec887f23f6144c34f80710cb6496c9b98a1f11de23c451c873509c61cec0ac95d902c621dc516802500ca1f720b9c3430e8a12b4199800300ae05cc8e545c597a202e22afd23b26e6138498a446186ea11821ccc399155a24520b9c70502e5135e2588e14881f27b43eb4397911a2214456888b0ff621fc8fd84a705ba0e5c0408156868b072405c42bf86fa57341a3855e8343147c2b581a1003a533a0d0c51f096205dc2b588cb1c5e533c0a984d713d9067e28f850d1d8226b20b9c3452aba1dc20aec2b10665055e91d869f05ba180c300877f26ad03760ab839321d603740cf973907260694404887f1102431415f94b310c246940a580d128d6023c5e38b21175103761c990eb034a05ccb9c8791118e0be473b9391260251e40d0840f0692548c3a380dd24d2533ca7691170ec605720cfcae702af055c0d2838b247e052c45b83372bd1055e5b381a502ee0e2c04482bf247e067c0a5815701a220244419223110247648d2887f10c2144c04788b72a1a058c19b80610b8a2f2c5908bac8b8b013c0d28a89175625745788bd501c20bcc5b781c7167d113e060844e8b770ebc30e45a7875e393a2cccddf1b921d5c6f34597aef641a22aed0bf233a15722c5c0ad06f605f22b1c6ad1771157e00095611f8e41fc15784e08abb1274a9a44e189c240b22a9c9b5141904a619e8128886310c4b6444818c3e1cca10bc2730901080e10182168aa303dc4ac42eb8aca0baa1bbc79506ed150629296bc8a57075cae4451783ae582a08ac1150d19143639f89ba8827075c209450b88a222f2284c5a7145d135e2be89928483090412144b984a6409a25ac59f152d04c616881308907154c24144ab83fa150224bc795095512064c8898688cf1d0c94d409f89ee027a231cce71b5d1106220866c88b70d0c808444f8ce60a92225d1f10005109637086df0bfe1964122957f0549108e62781df02ae4cc220cc6330f7910368e5800282231ab40884229889e08a2200cd1f1a2a07b469e43dd83da3e521e8c1e10be50f3ea8c8f25216e3c421c8cf2521be5462192ccb9198242ba173c6f10de6185c67b42e3919a212c46b42cb8f962232162cb89046a299215ecfbd1e92081468d42b98aa2199487690c28567155422d406f80de12843049250856312c428f87a2855b147c9218f44846b158c11a42ab8ac659ac5a08880854f14741ee4299875a3cfa041c0831e7508fe8228d87201108d68608881234a47645fa42319b924084139907883af075c8de837f25ea075c90d837300061e449808235255608c211aca9d0ea6087a118d47f2365087e25c872d028a548c677421b89fa13b4211420b82da14aa0fccae50b1507d6038808e83df1cdc54041e5a2be2ad207fc16d029e03fa0ebc58303170dcc031418788ce2afa0c0c467150904a628c873715021c5449a410b8a1a1ed40be41018a1a058a07fc50d0f6a4e7a05bc4b1030102360a7816d0aba482443740718cc610ca025cce10c32348a024c06900de28d2023c06b1615009e28583ce80033504000804b004e011c17c86e705ea1bac177908d210e42242048071065e0124a9983911ff63e4c12f83d11b9d01268468e130202118c0244071804e000402386eb05de0bd4a8489848093) (q (ReplayFast.packedGroup 6 0x103c48a4047a4f2008e011837f0716011c06e88091102220c8d28879244601748fb81510196030cb5b856d02c2039a02ec8091106488c44288ad10f221fc430838b02ee008c1bf878b06da0dac02380dd011e0174053810f0ada054c0ab8161a4ba524a0abc4a702ee16043c591b5084e15b41b58bc90d3e0b7421e86df1752196426b90d5173a458404080d12199054e9118879144e0cf4a49923d0c0a1c145e78a1c821f0dfc00181452a46472c4a48705144e30c448d82dd173a09f4141929e814f0dfcb5b979b014e5dc400181452192472c18c8e4880bb011c4048883244621e444091a50046037402e80e712921584a4940e7968e1184513405d86fe5adc02e977106ea2832061c1452a6e38e467e8e9d1ada03cc13a8e48814f0dfcb5b80a680bb0e2c1bf81770f160dacb5b805d028a47bc18280f32256134a055ca8d1d1d029e22587b6808f008c023838f06fe510408781770f160db4572809d0b0205440614047871e008c1bf81770f160dac1808ae501a20db4a708159101202ac44091a50c2a039c0a9824f008e0d0460680e9000605148e5928b0e0a30c448d81c90172275c0538998808f0e3c0bb802306fe1e2c1b680ab101222048d2861501ce220c91180d302a6093c44587fb06d60c0457280d129c205643cb80dd0b02155c0ab80030ada03a404f874f22aa058419e84cd00d62c140238939126e0e5a0b0cb2f0f9a2c1a0abc8091106488c06988810c2a472c9458705165e30c416e80811625054e1c7837f02ee1e2c1b68ae5013a21cc06e858102a5039e40488810c2a469401180ab071e0dfc0bb878b06d60c041b68ae5013a5384439815901ba16040738341181a054c12780e9000605148e5928b0e0a24141a2891a82a71e2c1bf8169285a09448da9437000603cc86a928b06ea15bc3c2817c81cf008c05580dd01ce054c0ab8a6082a70e3c0bb837f0f160db4127880910fe02ac123836b06022b9406894e102b203742c0855702c2000c2b691b501d2027c3a7915502a6297450288051465054e31e874f106e03440a984d708e60ca42fe81d5063e1a7c167906f05b60cf450341619012221445688810c2a21fc41b855723964a2c3828a5d140e30c434f833905b628fc26682cf093607f437040e7804602ac1c7837f02ee1e2c1b68ae5013a039a0abca6526c2282a0a9ca89149236744ff415187025d44382856d081903a6244856d218e2b0c2db40e78b02030ea16816904a246d4a1b87b6815705641c783430e8a5bfc199800306fe472c2c38705289a1edc3b891a9005a14944fb405780ae44ecaae8db481334e7431782f52b8217740e99183000a079c9ff4065839216da012c06905ca3892011c8091106488c44091a5004a008c032846101a62f2c1ca8b3906fa0262032c023004a0e2c4048883244621e444091a50a2603742ab806508c2034c1ca80c301562f1c19e821f0e6e51ac3af81610006052c2ff80612ba64cc4a7280d1123e2eaa055c80911024694230839505de0df41c581771106488c43c80dd0aae056457280d1123e03a41a08c0d0e92054405580e702a614b44ee851d067a497c0b04153a9c202e48868d030c4e072426482a48157538402780ab183505461be94e10006051439691cb12364c8c1a240e981a6144c59a8b1b289e0cf439b80030ebe05842ff806100d6539458440c386fa0e2c0b995cd068e2bea055c33d0172058431381c9267d01960118025101222144568883244622048d2887f23f60374230839501a60194055808f178e32744ba89790d3e4d5c3f9815681570df457280d101322cc459a893f12820e5a032c8091106488c011802501a622048d28461072a0df41c58885115a222c3fd80dd00ca147c055808f193a25ec57d869f05ba0d1c1748425038e030c074933101a21f340408e25172a2e7c03088c881d353840bb815301b24c82061c6bf13da050473840ab8a3e0e2c1be94e123ce05ba032c8091106488c0698881234a11841ca837d110a22b42ab8003028a472c3828065011e2bec16e834705d2399c5468e6480cb0e2c1be94e102b221cc572834314421d14068891b05fe0ccc48f805700ca276460c8b3101ce51f204cc34105d2161a011c025071605dc4048883244621e4440851301ba155c5338909121a28a40ac8ae501a2008c0b98a63289e0cf439b949300061d7c0b087050bfe01842ba80991482120c52594e5146e201424a840714124d9c17a8341181a09141f7839506fa0d1204cc90d1212463c6818a370132292a011c0dd120e242c4048883244621e444091a510fe47ec289855714be1a7c0118a63067a367439b946b29264d5c3af81612456054438987090a661e04300817f0ffe1f9c3c6402381ba20245148ae510fe034452f8a891496039c074869f02b22434484838b02ee22144568581068628843a2874905fe0ccc01080230a3e05bcaec80c3072a0ca452082d72085008e01181d5101228a41a1869f01a2241c44288ad110218548d2887f23f620dc0018145239612ec382817122ce28dc9e680ab072a0df40e3891a82e3282465983391d1502ae34f837505ae05f490982cf0f8a099c124873b0dbe1284386402582ee202444587fb1102469443f886101ba00940558379081603d4381889108c23ebc38280030a6205c44ef8bc913c23024572918f01a2) (ReplayFast.packedGroup 6 0x46f41be94e124ca51543168565299a47e422386f3049e22c44a289b70d8512b62518d1503d6347a251cd352e6a3dd224ac0df26220f4a245cd0913d1120e6988e3681b305ec06c40eb812603aa06cc01701b1110616c82db14a90f565648037158d00460f081df0b52004418241fd870e27a206fc48307aa07f424180df07aa019c1e9808910e62b941d780630882122459582d900d234d46fa8e7489130de4031446f88de018a241c02301bd112e47d888c81bf0f5406f848303fb0d0c1fb40df87aa019c1be80df068607f4aac929714f6122453c41fd81be0d0c1ea837d03fa122c1b4d335153d07f6244911b1541037e1ea806706d2155c03783d506fa0cdc06f82ed0896122c99a8ad510123674402888315a22aa4266923d0a3a01840fe448ba2362b62225c44b0913202443f91fb0efa0cdc45b837909c6138490086848897446c22541fd8bfe083c0fe86f50de647748898fb689070cdc0af846f090622d4564448386f2112461d4473870e5a52237c379187d0da619b843f111a47f41b442b7a3f60adc9b9444b95ae103456c442786f229e21b4c42722be1f1c59c40df81be112c1b4446186f2057a225c3370aae446c4f880690999037e19b80df02be112c45a8acc88970de461f8449870e1e1a06fc88d1106488c88d840d01be27ca220c37914b10da60af837918750cd60118b2880f300cc1b4407580f201d40ad802105fe0cd221fcb29293a29da21ec203091506fe0378b28801f006c0078007002e06fa1ead27907a9109e53c840b14e510962068b2a881f3cdc1d7903e87ab46f41e9c067069102ae176837d076d019e0b292f507a602ac1a0806707270e2c54c406780ce02ac0b2856d0f1613941e984b105d20d041be8a9902ee0dac1c9979b23fe4b94443868b011d019e1e980ab068e0f541c5838d112a019a1eac37d07a602ac174834102ca0d1c19b840f29a60d9c12783d502be0de41db81a915aa508454f81a9247e39ac0a5949129b10f5628d852d0aca0df4a7082e90f220ddc9bc867f07aa499a207c0ab06820fdc1e980ab06fa1e441a08347066e103c5648c3b02ee419c1bc84e121ba1a12207cbbd081b0de464c43d382ca4bd41e980cf01560d041a3833707261c145dd924f101d0fde031837917790f562b288e321ae5a3c5b843d3815605941a0834725ea2eec1e2d15f177902ae0558341068e0cdca5483998a26008c2ab8589110621e445b84e3238e211454f40ab86820d1c05583930e0a0e5e011855726e22a721c9ca7f02c90ddea689147299d02ae0b2856d0f1613940678341068e144cadb887f2d5202aa1a2d67110e10c66449940d2bca132c004916124e90b3e4af847e858b0df41d942bf8602504a15cd5f50dfa217a154c583004619da125d4e105420a94126824f038e16dc0ad8c0c843f09f4b88415d8e8a0572108cbf9179107561628c42837f5384a8f41a18a26053c40594be830f0a6c152824f0d1d06065fc8b4a82e718fc19d907482e3147c0df416f98961d642f6846e82c336ec2c441538e0a1e7436d877482a313745e540df94d22b52037c06f0046160c1e940ab82a22f22037c06f0006569c546949c80df000c01180ab00de01dc06f406f800602ac037802323961c5454e406f8156000c0118153019e01bc4a48ad680df000c055815306fe1e2c011816102ca472c38a8acf14ee0cdc28385570b12220c911886f09c6214c8e5806f1102185425d8885115a469443f91fb0e2a1c143cb80230d3e0b6c3e284e10a661e041ba90f908822a2c36f8f9709362ac20b0c003015605140a9837f0f160e24011816123961c1438a8f97159e2ac424d8e93151a3a1a0b0c003028a058417991cb0e0a33f448d41618006008c1d880f323960dd438a8e6705ae2b3a0a9c0030046037ebc191ca8157000c055807702a602ac17c80030a0e155c1c48745068657a41d9814506e60df42c480f31102472c8d28e750e0a05f412c8adb11663982055c14502c2037c1bf80032ee20dd405583470046023c53e8a6b05da0b6c73a416181be0dfc2c18343141e37ccaa3812502af0dd400040df8006037c0a9c0230891037e8de800301be008c42a40df82ae000c8de814506860e248e587052936246c06f82ed12d5037e0118ad10d3e05148e58705123624b49d1874502c22a3418583391d323a440a98e671cf229e435f82b505fe071c06f8de882c322dc7418e651d16052c15483332b76395a0abc0030a0e155c8de858911024764011837306fa054c5698ad92df22a3a0a9c5070aae162444288ad1106488c4408615234a21fc8fd80230976484c0be83c5014a054c568839505ae02d434f8ab30f8a1164271865902c6543436f86dd00c2102453c90f11551054e0c382b903010546447808e806f181c01b4065a21a0ddc032414d829a0a92087c585094218246dd40e7976a138206ed5151e25030eadc977e814f4becb2187b681031b1c81b405d99d237241088dde808f0bd41dc402381ba008c3c880a702ee0e4c8759739101222048d28047011e030c230805d178e0e54a35894906fa052c0018915081e4cc426b82dd01a202045cf405d901222048d280dd00465ce41c990eb008e030c2308791014e05dc07a8379081631947d78b47173a0df426b805c818728a42058a26814f0e4ca3c87d30d6e27b4966839880bb))) (q (ReplayFast.packedGroup 6 0x5034829863d022a18fc75a40fb81b20df4055838929c2004c03b80cf05da0edc46a96290cb203ec3c5800f06860224008870500ce0cdc02681070a262024441888510f222b408a8129159e508c56941298ec22ac456b849b0d3e0b6c36f41158aae0cdc11181a101a201840954107823e0a2c785875c809b5384330804d0c79029e001806f24ee029a07dd79b01b102ae00887050026036419b83d3015606ac8ef40abad6e000c5b3806f24ee2a62008c0d900220e948df80758ada51da008c37d01b21e2c00794e11f2e004c03b82ed019e019c19b80ab034a06ac46a91bf0f6e14e42b69275299a0a1400883430aea58a4190831f218e01d402c843e80eb0d0c0d5804d0c7a149c58e843c809b01d4077401181b202ac8df856d002606ac0d280cf00ce0cdc008804c81d711e423d83fb23110046033837d01b246fc93a8013002215b40a287b7299a0a141768e751c9207ac72940ab8156004a053cacd158e04a456440518aae1332009c05105de036400983af07120114bcd831505a20df43c5806728ee12c42b687272e9e4f5c148836706da0c7c2a18b8d01273b9420781f11da901b634482810e5e0c041b34059800601bc9558a7280a30364009834300a201642b4974f0d124bd41c4837d014d016602c801307120df41db80d92f3601443c58343035a53541b586fd00da1a0c272856d0e5e470c37a406d802603643c5837d07120dac18f83230dfa0db4127806706860cd40ac8ae50b025384067806d096215b404980e880db000c011806d03de2cb202cc05925ea03aa077c4ad09465cd445d40eb81b20df4009838900b215a4ba7868900a20d0c053c1450e5e0c041b382852e650166009838906fa0edc06c979b00a253841a1878b00ce06b4a6a858115ca05641b6836b049e1bf4191831f00b212c42b680e909ca024e443809f171a17f202cc6fd22321cbc8e186890eba0454152405180260d0c1c480d9019e019c1be8381076e46fc2b4856d035a000c028833500462cb40948b2680a3051473a802308810136001806f14e63dbc684401381b2004c1d1804506fa1e2cbc68281075e01141be916523fe38e2022c37d237e3ee43db401381b21e2c033837d002647dc34184e507020134004916124ea0e2c1be806701b2004c8fb868307020134006846b049e1364022871f12c901161be806701b2004c8fb868307020134ada8044809b57940a6404581b21e2c00984e506fa47dc34183810ada011493a83a500ce11ac126804d2ea601bc02880fb1445014605390b503390136a518107280501168b0911900120532009c0d90f16019c1be8013032e024c1e9979b009a05dc1c5930b06da55e412780450782016407783fb00a20a2c4b24045809a03641e9837d07161e2c0bb836b0b02004c03380eb0ed61d9402240eb86fa0e2c3c5817706da4c2cbcd80ea832f004c06c878b00ce0df402681770716293c998836d06d65e6c97280eb8f6e0a2c028c02314062c9c58786991b59013606c801300ce0d24b5b804d074a477c0378af4809b03641be8494808b53dc281401381b21e2c033837d03be313c009858102ee0e2c1a4836d06d65adca7b83b7028a065c026805100120c148b085a10b521bfc3db828505161d74882804480a3019c0ef801307160d2406c878b06fa05dc1b583b7032e0134a7b979b2af20db40498c4f018e01440758689050a1d743b4876d0ece46fc29b8d7081d71edcaf282a480a353dc2c08c4f009e27b4746830500b2168437f81d11ae61192026d4f7010e26e40268525259e00244b7401386fa019c0ef8093189e036406795b501d60b3c00980f100b25e6c0639205049e0d24b5b8145251206b41db84c900a20df461793ee80a31da43b2805083bf03643c580cf00ce0df40ef81770716293c21190cd06da0dacbcd830522c23ed43db828b0046288c220865d015e2e620efc06709760e9423f81e12ac2077c2ce800503a2597a23fc3d301b212ec1d296b7028a5e6c067847f00ce0df473e86bf1f6a25fc26484e1036e029c0e882a10012431c18285f52bae3652270c29b053a071465692d30eb913264bf95510f1606ec127835b2312487c2fa819d050a07443db87bb000a00243b58539277912ee06c837d07a612561db92890359037e18a83b681b303645e980de87f3012468540d981be03640d5931106fa037c06c82ed035625841fc41298d3e04a21fcc0df01b2238c001837d05da06ac786833707f22f2c24a8a9e87f30fe424a945f153912561c38d0887f32a840a791f31791036606f8067066e0364937834307f2125453b8a7b26b629e224ac48b166a3de43c3448ba2be3d2c67f43f981b20d0c06f83f90916125456a80d310061854612449581b2037c93785830911122e9c480d2888f146486943f981b20d0c06f926f07f221044fa43f98686037c937833702da111c5338a63070e14641fc44478686037c937869d084f457c5324345800605149fa40d981be019c1be8337092a0e941e991bd01b2556497a8003028a34242138e9081b3019c06f849507a646f41d783a5066e0364223808725ea000c0a2848b00d233ea18cc1fd1a11036603380df092a0f4c291837d074a46f41d783370976036400181451bfe122a06cc0d90aca0d144498319242112ee06f90f707a5122e24581fd83fa28aa223d0f70a46) (q (ReplayFast.packedGroup 6 0x43dc33783e7021e47044798d8503ce0902063c01325ea003c00882e90026075c07d8481022a148c09481012b8e06a416780c701fa051400187191d7e3c6409fc13f1d1d03f6ae08629030d031e240844501fa07143cc81c9038e0a0c8a99101018e0dbc00b8f19060a1cfc3b94115802643dc07d410f90ce1dda080c01301f6003c008848105d218cc21095c10ee21cfc0e48bb70e6103ee00992f501f503f6222841a81f7004c0eb8344817344048a9802106d60c0c05c40d5a8ba2a82055c0d51d91016e5f1824a804b0eec01281ac80af003c1748032806f53840e481c708e9004e009800f05d20096008837d1679004e00782e9035a02aa007c025001e004c01b8a0900b606a453c805716622934584926f167204d496f8b1480b7003c01b80251656008c0d6405780220e241494037802600dc009801103de0e3c0ac80570e8a0ccc3a281590b020ac4381800280af07bc011800f084a0cd2009c00f15f6015c00780250026075c0d48101070a33fc535401380ae003c0098af515fa008c53595591961015e0078afb00b6009402b81a9001e27e40a88a6a80b7009402b800f002206a40eb95c72baa0b4434d89f914d6023c06a8a4d26662bb440f92df115a47445774057801e00940d6802315e9014e1c68011058900ce0088cec80270df40ef400f86fa004c00780330af600441c4810100d2015c29194830e8a1ddc47c83b3043e0afc39892610aca014c02d840080af03ec00980690066003c1c4810124de00940d48011021e015c56a8ad10d3e0cfc07e40578066004c0348056821f01a456c81a1188d040e2068ad682030044ae640fb8066003c01bc58324de1182009c00f004a00cc0d4857b0b06004493783890026148ca4187452b9a0ecc47c821f0eee0afc0af80fb24c21cc408a805b0aca014c1c382bd07ba41aa009c033004a06a400989f1081a27ca009c033001e49bc01281a900260bbc01b8a5f14ce3be45314037806e1df40a6401383ee003e0128033035200440078523237a004c177810f05de023c03483a7035215ec008805715421a7c07e810118a2350c08196251a3d040e0f682bb1a2a09f46964101810e5524b1c92df21ce528c54986bf031903f60d48d3d20f6021caa4963921ce1afa02bc14f01aa4ccc40e922302023082009c52300ae43dc4768ec1010e07841e882eb2776000c07e80690026040c0f98d1e81fb287c6a28a1c80af043c16c80138af6408465a96250be6468c69a80872a9258e401a92df1c1a031c81c80fd1b6d003e01280330352004410882ef001e043c04781d100261df402b85771841003e0128011006608441d382ef05a206a400795d50d36023c102821b178e2a7406a8a4d26662e4c40f92df115a47445ce421b811e17e419f821a840b023c2fc8205144e086e8358fc30c0e0b1c8dd8e0f20ea58e431e821b0fa908460d495c704220b6411141039a7a5524b1c8e0f020641c2111c0690352408469a833f2a9258e49f38a9c842315ec4f4820519860c64001851b0aca435cb12926505d617ca102c33f144d004e5e38013153d015e8e38ae3153900ce008803303de015c0f78023177a07bc01991bd044500ce0f78023006630ec008802317760e6c2444033842207bc01180250022081452c8069067e0b6469e8bbd049a0bbc57289b900663992126cc3f186e181c34f90752ed641ea111c023091108460f78023002208141cd8bbc840b004419e837920d1035e06a84a701ad07de1c480110765063e80b911f070e063cb4841f1953a08445e341ef835a009202bc38f02b21d14199858102ba288402b8ae483d73e7483a82051a95077e00896d2829b053c0b6838701da433c39b8a5c804b009406cc38906fa0532068c38f07690096008802503ae034406c415186362bf2068c0d10022009428b808f05b60544034931103be293c91f84ef029607bc0f8833f178e1a7c0fb810103d507de40388ad23a248d45ce41f19a0a57fc0198e2883df2f2c5e4833f23e607ae8ca800283bf074478e833f178e191454e41d180d22a845e481a182da035419f844682a3075c763810f945228ac3be808f01da27a2068c0110a560096012831501550096008802506fa582a012c1d1004a2ef40c58a23011e2efc00886451d8e2a62012c01100460df4b05808f05b60684034855d0aae008c404887f004a51740a84025804a03445508a930ac61a7c54a810f21ca2a420d0c1a1145107468de801106fa3b1c1be8011076a3c741c2833f15be2eea0d0c9e928ba288a0cec315032d035e1c380d6832f00441dd414d80220ed2094c1d7077504561bc89f2820f0de456c40fb86f2299a06cc3150775003e1be838d0f22003a055c0112e39029e0378aca811b40b40008fc703d607dc7c9921d2111019e7818b36809b02344fa40138026023a01bc42713e9004e39b8c8480230cdc03380ab0686004c044837d01b20bb41c4804d006e033c21f80110e0a029c7b7878714e5029e446888310f21a8a026c1ab076d00de1be806701b2033c00982ed00ee0044055808907120d0c19b8705014e538446a856d2e9e58a43c5800f01f601341ea8037020d01362b6863d009a14746ab41079872580461a4037806e30f45fe838709aa5a5207dc06701b2033c00982ed00ee0044055808906860cdc38280a70ada5d3c07d96432bca) (ReplayFast.packedGroup 6 0x4d409ecb39266a29e209ac16f021b052ca8640fd970a235a063c0ab237a003c06c81ab07ee003c1768011018e202443f911f07660e14a328a9e818f02ac8de800f05da004406a877d101221fc8fd83b3070a031a074c3d70a81029e001800f01b206ac05591bd00de11bc23091cf014d036600782ed032d034694b8ad8818f1a9c3e440ab801e0bb400883b3070a0eec0d580ab00a6031c5798c3a818f003c176801107661184a2e8389153902ae00782ed00220ecc1dd81ab018e0e2405540c78712027a029c00f05da014a061c9dd138a517449440afad5229e2055c40d078a2b2a04fc33d2d520e62036c0fd065228c41198a5480af187c1214045a5ea104a012c06f13a1003e02b800f2512015c007802516da0e24022872100220ba415f82ef0e8a1e2c8de80ab07060344a6a815915ca0db4199843b049e0a04add95050bf6255c6754025801e1e2c02b91bd2d6e02ac1c18011004a15ec2b4852303525d4c0a28ceb237e0b3c38d80c318de04fc0de813d08ce431a012c00f0f16015cbcd96b701560e0c0d68025071652d4022978d0e4209fc140806d00462e62036d16100120fac4934057801e0e0c00880af00ae15a41c48ceb141e011497a806c80af034402b80d3015e003c1c7838300221e2c0bb836d013e0ba414083352e9e0ce42b688c0813f008c3c5838f070605dc1b6824f296a0bfc00887492ed230d416e9271187a1a7c9d18159013e2ca460680e923122d4a04fc069067234f48548e6480af02bc06880d9013e00441c793a3001e5da40ac927107061e2c0bb874906da093c02b8c390e6e0cf45a4800301d2031c60685211649015e007878b015e03441c7838302ee0db412780110e92036404f93a302b2015c1748c0d01d205147264057801e1e2c05780d1071e0e0c0bb836d049e00443a480d9013e4e8cbb4833d00ae2304063c1590b02031a04fc00f24e2296c008838f2ed2295434f8737274605642c083830f162b940bb874906da093c19e9363000615b4074809f0e9e303419991552e8e17dc7fa907281b3008c06840c78962279407440af8156031c06c81a9153a02ac0d489e9001e15a406797532f365d3c550808f1526196416e869f015e127c36f88a9115647ec42c93d926ad036606380d9153a008c5dd40d981a2003cb9c80d901be008c39b838300221e2c1c594b52ed2023c19e8b490822000c5c7856d0a3a0c7206fc023144503660118bbe81a7008c52b40c7818e003c06780d31776289c5e497532f36023c09a8b9c81a7003c06780d32ea65e6c04780d901be1cdc0a840df92c62e8206cca2b25b62ff2069c18901a306b405540c78312260405540c380220ecc1408a708157003c06192310022003c1c180c323be0ed406380ab0725031e00780d70187031c06c80c301a221cc5dd40d1818e003c1c180de818f003c1c180d900220344069800f0706036400880d1001e0e0c06380d9021a067439b86070a320cfc3af88c3230248fc0a59292821b003c1c180d92e72030c0638011021a2efc2b4919522160674b1b80870c7a181c0348d4a81bf15a48ca910b033a58dc04383f881b3036400780111be503660558011001e04341c1878b01b215a48ca910b0f760eec0ce9637010e18f431f829103d5036606180ab1531034e008800f021a023a061c02301560044007810d070603640618acf0a221cdc037888d0ada220c43c878b011e0e2406f833b0a2a1d6c55287050a3a0dda061c00f018e0e0c06190c11106488c1c480d301bd030e06c80c701562a7439b84a7001e0e0c34f970310fe22148fd88ad2606279c06140d981560044007810d01b22b4c938808e81b3031c055800f094e03649388ad700de4304441888510f222b42b6838300220e241ff818d01bd0366055800f01b2033c56b40d981560044007810d07062a841dd819d05d2181c8d88f36818f003c1c18011076a02ac06c838b13d102ae0c3800f02a602acb5b81a1018e00441c191df076a0e14086979b2462023c3fe8b9883430e0c00883b52d6e0e148ef810d034230e43fe979b1809068600183b5070a0eec16883f1151a3c720c3c00f0156477c0c392311445061e00780ab01af5adc03740ab81b202aa061c38501bd02ae008800f021a0e0c0558569232a442c1dd819d2c6e18f4043974f052207ac047860707f102ae008800f021a023c061800f0706035c06f8385030e02ac5dd418781ae030c0a9816d038a003c1c180df070a02aa06bc0c302a6003c0c38bc901ae2eea0c3c011021a05b40c381a1038b493c1f68bbe83430e0c253806f111a15b4441888510f222b40c6c4690cb2286486a41878c0e0b940f48efb1e02317431e8ed903da3b144d88eff1e0a129c24f860b2d862e62061c011001e04341c181870ad2465488583bb033a58dc31e80872e9e0a440f580c3011d061e008800f021a023c0a98a2714460b2c5154153819e003a07ec32701f905469aa853307d9053628f8952822b054c3cf40fd8aa22f9424c8bfe80af1d4c31e80870a420cf47fa8d388027595c33c8c22801f004c00782e9002200cc07e8057153e003c174801303ae00441d98385035e3082087d6070571040619e844881fb075c0d4838b0761031e4ad8002804b00441be802480af015c06340fb8c3e5bea063c01301f6004400782e90a46120408080c70c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x5344a6785b7220205e4326837080fb00441bd807d01ce0dec3cb8555001e3c9c05585050a3a598c31e88811e6e469431f816d030609ccab680a91e7502ae63d800f0ae63b54135826d04aa360c79d8ef72282114c1ab80b680fb49e403e40a786a21014196407d871200dc008800f076a0ee478e80a709da13bc28e88b300fa020c054d5091da9029e2b987971e3a3b5403e80a9231e599405340a98d2a020c029809711be48640669607054d029e63d84b10ad60f6405b854d285a020a03ec63d1e6e18fc103848a80c3003c17d402b92da54ac0154037a4f2004401b8041801e51745458ccf151d00de0088583035a003c1bd83891e4e00dc28e807d06823c741dc80411daa4bc41098b732eee52c4030407d8f2e160c0d6837b1e4e003c2b98ed500823c74073826d04d6095479d8d831dee45041ed94db08a65d2404b936480830c5c02040378b0606b4007803700fa0d0478e831706163b5471c8f13011b04ec3a8407d8c7a3cdca2e863e80cb0c5c79f404186f63a9c440888d03aa5b7446b8815095e162c4f84037806e14cc3be81d5008259aa030d2570665015e1e783b280a73b5479d82791b05014618b8ed48083220415591d92cea298201bc37b056646bc2878beb046a28d2019c389077100463a283431402464a007c00f05da00cc01b801100ae003c02080771779004601b800f008201dc176801106fa571c230403780a6003c020807705da004403e80370c5e120404680331dba01bc286897b221900de007804100ee0df4054801105da571c05380ab125a24ac56a8809067a1cdca35809f00a2220c91e814b071200dc03085ff1f7e3034554824500ca49b455d40ab86fa004400782ed2b8e02a499a80a7801e010403b8c472d522b6203ec37d0152004400782ed0082571c029807700fa18bc9ce848105263b743828385011a1964053806f28ba1434497910c814f15543be82e30f3d02360208b5b001d01f62aa837d0152004400782ed0082571c029805700ee0de4a2e8103014e0e2466780c301ea202438288810aea46948ec817d2dce029409f403780220e249d1837d0082003c17692fd2c8a18c403e8dd1077e44dc12281c70392076c05c8017006d014e00782ed00660234007804100ae01dc5de8053091202360468041001e01dc176803315f60234020800f05da01dc019801105260e14011851306725a5454f408d801e0104008945d01560bb4019806f0a3e3b040f0837d0046015c1bc808d14d502ae02b800f008201dc0558053015e30ec61f833d0a3202cc2398089159502ce007804100ee015c1e2837d01522b2a057c053091202ae007804100ee0bb4008802306fa571c055838907fe02cc0578c4715e60e1c56a40af911a220c911887910fe1444007804100ee0df400882ed2b8e008c057833b01821cdc28a875f0bfe031c554805100c20824107841f11265bba063c16d031d030601187f115b102ce00782ed00220df4ae3802328ba103453b8ad706f2202419c88b70d0a405443f84e3056d02ae007804100ee0df400882ed2b8e008c04f81f0814f003c020807706fa004417695c7004607c4007801128ba0df417695c70a22008c19e88cf1541015e020800f002206ac28b4041801e004402b82ed141e015c059800f00220104001959b034a02ac0538a99001e0bb402b838300220ecc1c281ae8167015c00782ed0022283c02b80ab014e2eec053805701560e0c0548a99014e015c06780ab249e023c5fe8bbe8157003c008842a815316f400740a780ae01bc2b68383001e0bb400896b7076646fc50783850e0a4a5c1cb4071a99e53440aa833080b74474267405786fa003c17680111a52016c00780d9035601c405591bd187e30dc02b8c03159620840af814f02da272c4e38387111e2ff407683e928ca2004406885709aa1cec39c852f0f02305440d816302fe5a5405980a906720c1c59587df26522fa41e4965c80e302ac02d91bd08c1016e038805b014e2a7a02dd335015646f403880571816311424d800f00de202443f911f15b24ccc068838513c622144568881234a0bb4008911b026a551459c8bdf014a196402d871d0ae901c6404888123b2469443f80ab237a004400780d928ba01bc28f80570356208417688d501820e24063877d00e22abc1bc80f52ca210cc382817d156e19642ba80a50afa016cb93810d02b901c63be874510122214456888123b201c4404888123b2469443f91fb0d3e0de407a93732dce1c140be84e30cb215d4052950d00b629ba063c80911024694289945d01ea2ad456981070936198c21440c1901222048ec945d01aa2a4c1bc81f480e3198c34f849b022a01c2053c00f05da00ca02bc0c7001e0bb406c81ab00ae11840198bbc80af031c053800f05da0304b0d80ab002201bc717856b0a262024441922301d204d41c481710e3a016c3398c0d03b6052c98b8056826b0da45e540e98156003c063806f0ad6029c0748135071228040b8413f8cb2016a09ac0d500225174404888310a621fc8fd851300de023c34f8a9126e603d4250873509be1c1415640e987ae2a8a063d1bd0155029e05591bd014e232c2b5800f01b238bc28f84b105da0304b0d81ab0022031c3a28389057e05c43828bc5089e03a409a846f08c22b2c5958be902da0e1c19c8d12826b003c176801101ea) (ReplayFast.packedGroup 6 0x11e008802b0112003c1ca838900ba0ecc1b980e900de0194a9781cb2d3215cc5e082a70a0a153c9f2804680cb0e241d983b92746003c02d8da30152047c27684ef11660c9202ec00f1eaa0e24008802b01120ecc1b980650772003c1ca833900b9019644e8a78808f18f453c817315a900ae93c83890022003c2c1806f004612c403281ad00560e541bf878b0ada1eec6f983b718f65104375950901f20b444a18367063e024a015c0230b0606b4032806f09620e24007804706fe1e2c8fb856d0f76032c63d94412a1203e401540478046160c0d694730046160c0d6806500220dcc02382d107520bd478e973f06723de2023c0230b0606b41c4804706820ee2023c0230022011c1a18bb501d20b7c88d89f281d3008c53c96a91669031e011911b151501960328389001e031c1a082fb0046160c48740cd9aea35dc1348d6e818f0e2415480658022003c1b9837f072a01941a08bb5018e0332032c00f00220dfc1ca80230b0606b40378389008e3c7417d80e909da13bc28f845f1f7e22cc10980831daa536c03240e986fe0e2400780e92eee4e2c06140e998f63c741bf800f1daa38e418483171af23c4c14c936506a6131405b8052808f008c02340cd94122cc405684a71bd9031e16f82e114bd01ce1698f6b1ea20aec7a14041815a35ba008c01100dd00ce00780f310e5004600892790066008c0204057976a342c1078f36808f0e242c18dd4806f07ec0654033804600dc01982f5071249e40088797001e160c1bd8047035a015ca2080c701b2030c28296631102469472580730199036697884590dea189ca1240c7a5e2155432c95eb25f658b401a80d912d2031c26788810a0a162206cc56b08ae04ac216957c80e7333c2578ab080af160c02381ad071200cc1a093a3006e0bd493c80110f2e003c039944101b2015c17b81172d6a17bc378871f0c4e463488080e9243204cc07684ef1f7e1cac84c40ed899e132c395853f06020dc2074c0bf17ee454c17f837081b3160c0d685550cb202ec95080c786f6031a05dc0d9263e0c941ab8351065a076c05d40d980e64e8c08f8117017e091411d85ef22a617c405d40d5896215ac05f966880f74bc41ab835906a201ecb0484cf1af242f412840c7a3b2392cb7380cc81774e8c258856b0cfa19c467b9101018d02e688a8dcc80cf03441924047871200cc1a08047006d00ce1c49279002200cc007858306f6039c1688067035a0eac05c406786f6039c2588555001e019c2b981cb2a5e141401d85352cc615ac44091d91c960334b7380af84e6360a033c37b01ce0b4400783b718f63b5412a826d04d63bdc79d80671b060d5c1ac965f22ba2daa02ed0211b463e2408f826b1b9100ce01b803305f20e2493c80110aaa003c1bd80af25e215cc5ee81cb2a12491c28296090076598c22c888123b2392c06696e7017608341a8805d04e603061338fe08177102c58940af806600dc17c8389015e0eca033c5550f2e019c07e96e6815f00cc01b82f90712004400780bb015e1e5c4b480c1064a486484c40bb806600dc17c838924f200443cb800f00fa016c37880670d36112ca2e8a7680fb12c405d84e909da13bcb04834d11660d5403e40bb8ce219f42b593a30a5a035405d80bf08a2585c0ad92111f7e0cc49f687631c650356338867d0ad64e8c1928351014e0cb437988a10be2245c095863b066223445748155028103461a8812c806749e4008800f0b0600cc06581ad1b064454667878481830d44326832d05921a5a019c583035a00ca038cd8d22fe314a019c56b00220e243cb800f006613bc280857300e2581c15f917129b635e49b282511c2d00ce01b879700220dec1c483b500660b441c48fbf0ad612c4b9f8c7b0182582419691712316363a060c35106a60d5477b808309ae0b0416186e701e2386a01bc023006d01f6a84915d0649016e1dc8057023e368a01bc01100b6202444091a5006e01f4007838906820bcc1d983730181031e1808fbf06e213ec38340c1895e484c4988a8a80b700dc03e83410f2e0e2400880c100b61414b04966305fe22048ec8e4b018e57d400792f106f61d4493c84d10ad603345ea96dd0e22301a066c1e51811031e1a083890f2e016cb0482ff09de13b417983b306820e2489b93a305e61e5c00788b324f20c9446a811f17ee4864063405b8712003c02d80c3a5e202ac29e853f00f6133c6bc8751217a04ecb36407bac0e57d49d091e906e1016e93c800f07120d049d180a90a5a0bcc0398057023e045c122823b0be2030c90c8e3d00b618ac880807b099e15d4a6782a7082a188429d80cd012e11e435f865680f712c4b03876305722b84198841d00f613ec26196aa818f42640878caa80b708ec12285f12196016a061d3a30ad62fdc2e782f1242205547df872a818300dc03e838906822312055d2f11c8901f6008807d24f2010203ec037001e160c1bd807d01560eac1d780b980022f7437140a98d2a15ac05440ab80fa0dec1c480370aaa003c2c180b3076602ac27684ef0a0a117c4599663110246948ec80b9039628f40e640b986f60c94052811f0306368c299816d142229d2059c125075a0002055c00f0ae61e5c1c480ab0d2a02be02b921920b203d2055c00f0ae61e5c008838927460dec2b580a900ae029423840a98a5a0f6cb1f94db2d1e)) (q (ReplayFast.packedGroup 6 0x3c01981b70372002c00e80730192013e4bb85b50b4a1cac027897080e7003c01981bb036e06e449981c100e5007601193a306860eac00e404f837606dc3889049201609547d2401d83ae004443989c91382248a005c019001e00cc2d881bb036e007400585a50d2205040c24041837606dc4bb808f0cca08fa00cc00d0046003c01985b50b6206dc00e800b003216940de839f075207744bb80410d22023c332905b20f20c247d04041801a16c400e839f001600642d285b5075207741d6800f006606dc17c82f511d624cc0e080c50081008ea7081bb036e06f407183a3009e008c18983071efd038e0078033037606dc644404f801e00cc0dd81b7037a3e4c82a8c8906120e8c8344023801e00cc7c4906904ba3fba00fc011011d003600680230022246400696a9009d003600680cf0037003c019801586ea018a006c00f003600541df800d003e038caa0856b10c9038e00d83bf07864bdc007800d0b5e168c34b81d3001e03bc012c00f006600941d68052809f0054071804f1389038e00a801112e5013e97a801b8036003c01980e303ae00342d785a3009e4b8c0d585ef08ee159c45f93510d2e208a027c01b001e00cc07181d7009e00341e185af0782168c07283cd169e1a5cb9780ed24960bd40e740e58036003c07185af0b461a4496489470b6600542d1801b0e524c8c85840e3801e00cc00d806f139a0dec00a89c50292000c2d985a30e52003400f814703a646848e68e4701c6234c13c87a08037006c06787cf00ee235200dc00f003616bc1bf878b04a20e2c47e4025801e0f3c0194015802a16bc2d58477237a1aea00ac01507e600540728025001e00cc17c80770f2603cc717800300de24944e6838706f62ec2012c015118e003c17c80770f26009471780f3801e16bc2d195410d2e03ca07ec2771ee90056007800d0b46074c00a40998716533200ac0150b5e003c00d82510b4603f4348809881fb46f400a82cf0b5e003c00d8251078612cc2d180992b561a4a04cc00f001a006c0628033013203ca00ac7cf0b5e003c00d8251001a031401985a30716005407982f5039e0266077807f875a385a00ac0150dce11da00ac5af001e006c12891bd001a16ac2d181d3002a0d1c31780990b224eb200ac00d0b56005403f81e31a2e00542d581e3001a01fc23b9455195a1d7447040f3801e00cc00685a303a62622077c5af0036094407440ed931e0a8401940c381864abc7f08265208903a6151924b0065031e217913908a900ce07780e9006603b4b5b80c681df008c47b803300de5adc1ca91bd00220602063c0c701e648c2063c0c700de2d0a076c461072903a68de8032818f3c5c019c0e900660e542308033018e4bd41ca80f30e5a269c79f40c781d247aa019c0cf01d21e5c3df8b7d1702040407480ed0f2e1efc5a18b7d150e056401980c7247d03b6074839508c21e44076930114f903b6074921b23d503a6011801114fa5aa40088b46818f069406340d783ae3c32063c581096210341ca856d06fe0e2ca6a878b285d02261688089014d030e957825704e2402205dd6e101763e841328f628177097413b900881670a1ca2440a986b631fa040c081206640ec364903c8103020436986cd208102060409034814f427c36886d72155022636786d9214501f62e58d4880f73164ab84079aade325202ec05d04ee09d46bf405d9ade09ec768405b84ae356202cc26f04c6395202bc27504c63d8a015ced52e7e095477b4011a4f200ac023834100220dfca2d4047808e0e24008837f001e54bca8490d50ab25332023c00f00b20cbc023834300221e2c1bf838900b603cc2b6805680b73b547938e39061a01e4789831f2d2d01660238343005600441bf80890b06016c1d78e4f1912047c02e814500b25ccc18f80ee80bb15b487a8cea80b301640df405b86ea0cdc2c1805d01ce3b2c21f826b1e722232023c0110f1600ac1bf800f0b06011c6f98a0f016601bc2b6837500af1ee4382832f10a2031a023c0d7002300ac02382f30682004400783950712016c02b83b306e601f4037807b01861414b0482ff0aae1d442c48e61110239d48d2825902f901f61a08953273a147c78c960880b700ac02382f306820044044800f072a0e241d983b906e6015c037880911024694257817d014a02d41e780bb1565015e007804706820e2401582f300220e541d98373011201bc2ab8513101221fc44091fb234a12bc9098ad115b20b5c34f87c500ae1cdc56a40578e8a164428f87770bfe2aa42508160808f00440158047001e0e542c180572a1215641ba80b30105015e008802b0112011c1c48583001e0e541ba80b31e523b540e08f78808f004400783950b06011c02d834301d201f45ee81cb2a12491c01d8057131e1bbc000840508c609bc049c27b208901f6008805b068603a4023800f072a56fc1d58c891c9e019604b94c680bb0dd40e08eca80b7011c008800f072a0e241d9805b2a5e542492382950dde1dc405380e90672262a02dc38907660ee402380110056003c1ca805d01d201bc02d8da300fa047c19280a70c9a2174379405d808e00440158089027a2d541c483b9001e0e546d1811f1386531c19240478022003c1ca8583008e0d0c074805d17ba491c0ab80578756015a02ec583002200ac00783952b7e0eac727811f02ad) (q (ReplayFast.packedGroup 6 0xade2ef845c844b08943b8415d8e82002c3b7871d02e21abc0ae839d08d90ace2ec81b8821f125c13440a7821e39ba040c08101121b5405342b18b7e101c25542ad84424442129d0c30e3259da00fc01f0035067e129819e818b094c062419384a6064a06cc2530ea902ae12980d880e3094c055403384a601c2007c00f0065088612982208453094c11442ab84a658fa154c25324f90a9e1298558854b094c164403784a600da017c253005d03e612980f88547094c50942a184a610c214fc25324150a7612983da8537094c85d429984a65492149c25326c90a461298be0851f094c58f416984a605a2146c253169904de12981368517094c71e428784a61e22142c253169d049e12981268507094c711428184a65bca13fc253209509f6129946e84d3094c383426184a6460a12fc253225509461298a52849f094c5d9424d84a62a6a125c2532d31091e1299246848b094cb10424184a612fa11fc253168908f612993ae8477094c4b4423584a645da119c253114d089612997768447094ca97421f84a6509210dc2532859085e12983de8423094c9d0420f84a657aa106c2532c59081e1299458840b094cab941fb84a64d420fbc253224507d6129901283e7094c9ef41f184a654220f7c253298d07b612993b083d7094c90c41e584a6458a0efc25323090776129918c83b7094c89a41d584a642f20e9c25303a507461468032839f0a3c01941cd84a6073a0e5c2530395072612982fa838f094c34a41c584a61a5a0e1c2a50065070614f8032837b0a6c01941b984a61a420d7d79b006506860eb8723283a3434751419fa6ca12dc0ca856b01290676007805b0065031601780c502c6025c1b64197994e065c12b8255190d065e657825d1901064e090927c831f02d4522418d801e00cc1bf80a501ab0624727405b81aa016c13782711acd0626007837f19f9016602c8e671ac2096472c405b9cde09ec6ad405980b2016c6ad40cb801e039403b80ca81ab399c6b082731d2d0196007803301ca0be406a80e5004a0be4007806481ab262490c8184813f027c00d400d801a03520c3c00d033d060e00682e683030034a7e417f801a2b020bec00d17ed05d6006921e82e700343d34171801a1e3a0b7c00d2581058e006915281c300340704161801a05d20afc00d2355057600691ac82b700348804157801a22ba0aac00d0b6d0086006802080a30be41d48050813f1d4c008809e82a7003c019837511c606ac0eb81451c5504a60d5812882a3336c0f68cdc82970dec5f44149801e51220a3c00f1c9e00ca0a0c27704f6362a09fc5ad0b42003c35a8696826b389c71483091c3d031e2ea9708816f331464a83091979004e0eb801280cf019c6e383111b71019e18483171b7d011e0068051001e0f6c07280330016011c4c185d529b6294cb78851f0c8e1924326856b0a120c9422894c526d231e42288139018d011e07280b7008e019c096909906a60d541a884b719524572033c0b700a2003c033803282633254631826b196d011e07280b7001e00cc0288247064a1144229963f03ae04c401c84b7028a463c9088f45028213a4276863522560d3c8dd83b92a26069408f82451b46011a098c00f006639d412a8e48816f0144007803311d24bec14b8e751cc209646b64051875a014414b8e3880f335747944051801e0f6c02896f1028a4262028c00f07b603942b5813100a257cc09a869125e2193409e4051826203942b5800f00660a5c09f807909820eb478e8051053101e6b4780b70d22193403c413f852e04c41ab813d875a003c0118032826b15ac6fc94db09a104c697d80e508a215ac00783db0262536c26881338072050409d812c82630394228856b075a003cb1f83db2b0e31ec00680390016361455e412b89d213e43b9402b870a003c01580328227044c12e848482273e4c1318d928087010c7c98d9304f63e82021c1130086422a089c277022500ae01581159daa097477b411384ea378a02ec05d0385043e87e825b04ce356a081c98d042e3952080ce6504e6357a072c00f01ca075c019837f020502be00780331e3a0ea40578f0881cb03948a08f3a81cb03948a08373001e0eac1bf810120f23aec9d890bb21621684185905b217249e4008815e82030dfc00781d702260404019410d801e00cc133827310b63f82083c98d1cbd03ce75c8e7b06163a2205ec0bd201e09ac6de40e5a282075c007803306fe03cc072810382260406008810081cb003c0198fa10722411412a9009174e0392080c08f0cce19945cf40f3a282040c07983ad073e075c00780330202009408c94b32b7e003c01980470ca2020a081c39f05a2003c01990971b523e5413083511ff9011eaac80471edd04068a0800f01960092079c00f05e6032c8a0802480ff003c019807f131103be7a99593192103968a78e7481c7322c646854c81930eac26d4073875204b2027ceb302623d9c4088dc70622362a020c04f008201cc243849117fd01ce112804f8886013c24784931475013e2218a39094e2fc2020cc11032612745f940239dee3b5412f8d82803b3b5478983111e7d006614e8c530065002e011837f003a008c005839d003206dc0dc80410be624ca020c389001500760058389036e008c005839d003206e411e800f006616c42d2804f0c5e1a44020400b8032) (ReplayFast.packedGroup 6 0xbacafe828c804f08ec1d783a705ea06ac022800f03ae08d42cb80272e22063a11ac2f503560114007873d046a09040f88da504ca378a120c27b04c607c4804423583560114007873d03ae08d211dc3af05ea06ac022800f0e7a075c95f8189043a063c11ac05703ff044c6d2405780ae003a0c7c0870e7a28940ff818f1b9d08762b4800f0af633ac2c680f8804f0ebc0228753001e075c93280270aca036437595df0b2d009e0d5800f008a1cf40eb821d004e422a10ec00f01da013437886f50ca618c4312828c804f06ac00780450e7a075c1d782f5004e370c13382791fd20a9c7c0402785ea0e9c61092650aca153c0d5800f008a06a40eb94cd067e009c0fb86e9000e55249a2977a804f1bb486d85ff004e29e47bc8bb0804f19a40138b16843319340a74055aa4248fc02a8e8c8387070c644420b8536168485c41fd82d2001cb8741f58baa114415e4093a05a024c6db4115822a3c9a0f3c78b1bee52320e1c0c325f626ca0e0cf271e7609dc76a40e781ce3c72014c029056101fe03f80e8837b0a84007419985b60982028c37f00a105b64c481c082af08d4007414f882e003a085c3a9080503fe1f193bb27a20132035c9b3037901366c681c280931ac452480db13e10116035856721ee01140eb8199009a298c00792651842042c1bd92f513e22ec407f8385009254dc503404d809a4d6c0cc806b008a308408592ab13e501360358ec30ace43dc0a7804d25c629920a7c06b1d86159c02292e314cd0136007856725c6053c0358ec314163084085837b067e01320a7c06b1d86075c0cc8c2102160bd4387886b13e90446017815680d701ac085c1a928d101ae07b856700d610b496f800f21ae4bd427590e32b6a07cc9e4406b808a01acabd80f701e2042c7618567008a307c9328e19091a2fba085c10b00d6159c0228abb001e499416a81111551042e26e880d02da003c61080ad21f101ae87b81d725ea4b7c00781e70d62000c2ad806b154e0dec105406b8d6203dc078806b03ea2ae4056837b029e042a0fac48d06f638420f3c00f25ea000c38782b88333159c9714107801e06a4083414d820610b400790d709d60a12083c21b050a13ac2ca4103820615e40eb857b001e086c39e92f5050a13ac27f84fd09e20ff41fa85952586248423d865303ee001c0ca819907ca05341d382f5075e1e8c199810709a607f20cec73d0085053639e86f5038a046e2ec8e4e8207075c007821b0e7a4bd414283fd1242040c23d81f70dd206540ce41038af232b408140cd8236033413782cc8237033477e82751d89041e84990911a8624f46e9410388fa11ec2759450811f07b42ee8211044609fc2ef8035020603d411d92610432023cb0886fb0236041c67c8c4904820b7a08dc75303d239bc10e80d90d8a18bc21c82c8820f07b4081823b011e58442d68211000e09fc083825103e9041e11d808f2c2216b407a87530206088c0f485df04fe07b4362862f023610e406c8d67020e3a94757810503ca16e46f5411b81ea088c31786c50ea6040c0f485df03da0534752811b1d5d053607a82230c5e1b1411d808f2c221bec10c85dd24c21d4c0f485df04fe07b40a6811b18ce358c12c82411cb5053611d808f2c221bec10c85dd24c209fc0f682dd18d20902047c0f50bbe07b46fc80e501ea177c0f695870a7e053428f810303ce0cdc1088035000e09fc111862f0486254c047810684830d5c0a6854c8433088c108803501ea07b42ef8219043a18bc11d853b0482036421c86c50ea607a4003827f0de607dc16482dd05be046c72d82591ac50b7e678825919ad0b7672e82591ac90b267368cf3023639a210cc1ed020609fc16e408f843207dc37782c9011d08ee081827f03da1ebc11d82dd8436041a11dc7b10f561ebc081827f03da041c635835718da153207ac10303ce0cdc13f821103da1c141bf95f50e5a581c16e823b07c203d41c4960881eb0cf407a42dd800e07d620b8106820707d408140f583ae2f1c07a8bba8207196413f81ed0bba040a0fac35103ce09fc0f681f504e635b20fac33703e908866d2825b1bc5079e0f383ab04fe0884118cd831e7609cc78441e784fe0884118410182023a220a6c1ed0bbe08741088035000a088c0a681e684431ebc16f8221029a090437d85df0bba07b415e8211000e05a41d08370829b07b42ef821d0f5e088c0eb853d07420b7411d82890ae20dc40a681da85bb07b42ef821d0a7a1ebc1088007044615ac78c872d06e218bc0fb86f2844307b42ef821d042200d4002822303ce0b8210ec7af05ba071c14e8df92de1079e3d781e70ad61cb4317834727fe1bcc10e83b883cf1ebc11d80d904424ffcb78814d03cd0b863d782df03da084412086fb0bba177c15e800702d20b841b842df8bbe09fc29f854905be1ebc120845701b10b861ce84b885bf0d5c13f898b07561aaa16ec7af2c0e094216dc22d198d067e0cf873c821f0d5c08742d985f20392163c067058d0b4e78f8d7b04ea3b32167c16d0aae0dcc8d342cb98e231dc1848c7481bb037478e42c9859239bc73886c71cd90b2616486cb0daa3ac2164ceaf0d9e3ada163cd8906163642162d3191c6d0b0665d8c930622334a03cc0791ded0afe65e8c950622335215ec6fd26d1069e0d38e7e857731c4639826b18a90ae625e90f30b15)))) (q (q (ReplayFast.packedGroup 6 0x57c0168173075e063206bc059004e01d40d5800f01961e1432680d7043a01d40d581d70056003c0e285d50bae00b4ad283af0006066c38c83ee81af148c32681bb001e176408481c5257e05d40d0818902ca1dda065c059019615a4007857b0056015663080f8804f015401390c8819701640eb864d00ea00ac00781c50bb2175406585bb1235032e02c864d001e07142ea85d72b4a06540b440b5992632542a6407d8056051a02cc07500b206b2020d1890082377203bc5970b3209d47c48fa50eae3e7202cc64d00ea00ac00780cb0bb217342ea85d701ae01f405a837f019e01dc0a383af2a66049402c85970b3203ac20f827504063e6a05ac64d016a032a06bc64d0196176403a802b001e035c0e382f9017200b206bc5d9001e0dfc2d3802c8197003cba08077038901f605a8077019e01d41bf85d70baa17342ec802b001e01640a3953305e60494152841f01d646fc101856d00fa06fa05ac5d900ea00ac00781c705f202d405cc3ab1c9d02d617c85d50bb2003c051c0d11c9d01e648d813b123901d603c864d001e01d40e285d50bb2028c056c3510039028e03c864d001e01d40e285d90056033403c800f00ea071c0b482f50c9a071417c80a30bb200acaa4954b0001028e03c864d001e01d40e281c70056009c8ca80a305f205a49888007002e1e140a18d5481471764056407580ea01e4051800f0c9a5d042ea91be815b033400740a380f219340a780a3014202b41bf80b5000e19ec04c80cb01ae02e41b290fe81af01e4326814f032a38e2065c0790c9a053c05180a1015a0dfc05a80070cf6026400b802b001e1ea405c8e4f0f5a1ea41d1948d0dfa042cb5940b9837600ac007813f236a05bc27c84f718b61b9c37583a30bfa523418f82a2816b001c33d80990056003c17a816518b638fc3d491b4815b0dfc03c9597076a0d6c187409983a6003a03cc00f005623946c1402ba5f643d400780ad0132003c39e8123005643d400780790e7a0be497d80ad8132322203cc079001e4bec04c8b5e80f3003c141873d050e0e8c1d782f321ea078c03c402b80560ed204cd2fb001e07ac056809906a20a247204099815a003c0f592fb2132039400780cb01b21cf405681eb05f24bec0ab96070baa192432391e50a164da429f809906e20e8409a4099801e032c06c873d03d6175407282f90516055cb03864723ca142c9b4853f2de2057438292fb05fa02e404c40ad8756003c0f58e388133191c32483732baa02641ce8371015a0c1204cc00f06e6026405a8fe281730cdc1b981eb0516426465580b5a2c202b6008806281333fb480f8f86810f1e2c062405b80b6129c252814a80b7016c250837b14b101b610d81fd056d010602090e100d901ae7778f1f04ba3b3202ececf1afa09d4790405b86f628da02bc9cf00ae099413b8f5a80af400412e8f9880ab015c02d8055001e075c0358087075e0172043c14102d501ae007806b03ae538a035c00f004e071c2b4805b2c6246fa02dc00f03ae393c02bc00f02a61cf202ac00f066e015402b81290e79015e02a800f03ae393a02ac153004e1d4c00781d700aa0a0c02d81a900ae18d414f823f0bce1934078873d03fe1cf405680b5147227ac08980db1c11015e00780550e7a009c0eb806b2c62015a035d4e3001d015e007802700aa071c19b873d0ad2075c2bd85970b321ee42a2800f01f2015a02cc1c70c96016202dc00f00aa009c89981c680b330bc2ea974080ab003c0eb819c808b436c3e881f709e615fa013c02703ae01541dd82f9008a003c39e805900b61f0c375805c80b7016401381d700aa0eec02d86eb0f85016e01381d700aa0eec02c82f9008a003c39e93ab05ea1d4c3e195830ba60a344114059804e075c02a83bb05f20114007873d05ea4eac8ca875300b206240c7805b1045016601381d700aa0eec17c8045001e1cf48ca87532266016c021405582a60154013919500d64eac02281d700b20edc07f83850132035c043409980d64952043c00f0e7a000c19b8753010e59f41f78d311bad021e387837b079602e202cc027232a016400781d70746164ca668169032a01ac89980550ea64654241405983ae0114013800f0e7a208c013919502ca003c1538027008a003c39e81d700b90156013805901ee021c1d1805503ae02642944055820e0152043c1d729550166022800f01ee1cf4013919503ae021c081859300b214f429f83a306d9021e01393ab01ee46540b28045001e1cf407b80f1010e02b466c858f1a9d01ae0139195008a08d43a9800f03ae44ccafe805b00d6052402e406b801e03a400c82f90e79016e06c95de804f06ac022800f0e7a009c0a6806b03ae393c00781d701da05940c4824b00b619342ec81c481db0a3c007406b808a075c03580ed0bb208d402c856524ca3a8a02cc06b001e05941258058846b003c111828f02c90536013823503ae0ecc0d481ab008a003c11d814d0caa19340b480a12b8e0d8c12081c5055a173437942418ad2268c961423b83560114007873d03ae009c4d9423583560114007873d03ae06a4076814d0de21c7c32995c70d85009e01386eb03560114007873d03ae010c01382f5048e003a013c2f5001e009c153802704760ebc0d58045001e1cf40eb92f5008619340b481c5032a2dd20a0c1411b8a09d47c2418f8bba) (q (ReplayFast.packedGroup 6 0x36c04081fb00f902061bf800f0dde026c072801311ba085a03ec02907560ea4007807d024e020203ec0db00520eac1d4800f066e177c1a8834b02ca13442b58fdb015e01f2040c00f036208c2014c00f06fe0d441a58099077200a4074808105021bbc0078d7903ed03a605e81b081330d441d6809901b7036c00740df801e037c07483a9044903a606f8091001e0d44074877105020202074c0df001e0d1c1534091801e0a540488b5c81bf0d2c1a8845b001e0d641ab8073034e0afc1608391028a2e9c1148f4481b7075401f40d999565c2484c40d784ee3e6a06ac5d50089034e07d815e81970f1c20b40458c9a06e200dc0450b06006a049c027012502f697d80912d6902e68ac8df8816307cc0b040a7812e4d0a04cce291c6e0c2c713404186e6062c020825314cd0236340800480f7315c1a8807a8117048c041408989625b6a040c0f3032209cc8b4407180e2451201fcd79082d009e79280270442378c04082711bca373c0fd834b1aa60ad46e9402784e6009c01f8eba804f09cc137908b0bbe426c168808f2162096480481d30396174c1a890ad20b60c2c83c82db042a35340138fd081033c9416882211bc61b2c32082711b9e023c2ef8de71bb2170c1de808103d202240e985d306a2377c6e085e3036a0c2c37b8dc90c1a166c1168715108e022c6744089807e35b2040c24b1ad901c60408e48804b01c40148059075a0eac65580ef00b200a403883ab004a0d6407284b7028a02dc2b58068810309ac1368dc5061202f2038c02900b20eb41a8816d22b60612037c029075603441d5802900b20eb47b08b87062e3242014c059075a023c1d5806f011a01c4044802904e60d440794071875a0164037808d00e20eac04782810ee20202044c0a706a20404739830b1cc50206009810d216101c6037808d0bbe016407284a907420eac1d6808f0ad601c422e84d109da10b4217829b05021f442ce86b9003e04340448f1080df0e8407285df075a023c02c800b0532087c2ce859f0b42174c0b980990162004c2b580710d8213b49bc86b90101004e037801280e315ac03840b1803e45cc8dd856b09da01c204cc21f075a023c2e980590136077404c90b081375754693801e8133023c824825b201502361d68059011a08846db408d87560eb404783511bce37241858dc080fb39bc07982151d3e0abc7284077845e091a014c25904e600a202cc3ab008d00a68038e5f0bbe3ffc2e4824b0502401402c8029061602347f240598bbe3ffc16d8d2b03d208bc10a8227200a3eac7ee84070bca016416b860e80eb575408e801e80d30d2c1a8810e80c73b040aa404ba7c20dc2014c98b086e3fac6e2826320c62dcc025802920ee07b4744402984c6418c014906d0b7e018c1258e8880c7101c1de81b303d2084c7e085e500b2184438a87090116211c124859a80b3101c44b889b10921fac6f780b10bc101168dd874d0e8e003c0eb8791071a575402c8653082e011400b886280b3075c1c6879123761d343a38a708093194c323801880830104008804103ae037c16789e880831f040c5402b84fe073a014c5df03a1008604b8020804f041416b8028800b003c03a8041075a009c01583750092160c002927900c5001600280750056009c02083ad001e0dd402481ab2a51012600780011222538a020c0270056003c1928027000a003c1068e7504b23982004c1f1011e4e72002c0270056003c02c8069000a1b9c32381c506fe26ca002c041001e016402481d3001201d41d58005011e0dfc06c83a100ee0a5c0158191060a004400a4049801e00ac01389b3000b003c0158027008201a403a83ad075e0e9c17c82f500b206240e281cd000a001c03e864b0dd60d9cafa85992b5205dc04d93ef0092354a03ed711288d01a600780e5004e01d40158069074e26ca034c00f00b208f4013802b1b4a37941618dd28083009c03a802b001e01040344077a61206042d881c480d300ac0138067864a003a02cc5d9004e00ac0078325001e17640138075005601061d681fe804f01d4015800f0c9a009c0d481a500b201dc02081c7038a17642e6806700fa0ebc17a94470b320cd40b482a501a601a4aa4815119c1019e1d58351058e019c6c5407d8236003a020c37f004e0e2c02083b30056003c03e816501a901f603b8a7e808301d41bf80771172033c02c8027071606940d485810056003c1d79533034613d402080d700f90106a998283008101f600782f5031205a40ca891a80ef009c1c585810c9a003c2ea81c50f5a01dca998b7f01f101de326800f0baa07143d48289004e0e2c03a81a503520ecc03b818901320d0400494d52df901de144807c80b319340078059038a176403a802b00ee0ebc05c40778c9a003c02c81c50baa17342ec8075004e0694015802d0f0a01dc1d680a280b301d401381a50c9a00ac007837f00b21e1406590c92e8217342ea8147075e01da065c075004e069400780590f0a0dfc1c585810056032c1d7818d2a6e12c406bc56d01f1032e1bf838b034a06a42c0800f0766086c122878b05ea1bac998818909ea01dc3d6820080b30dfc1c581a5035216040dd800f00b2236ca9b818d075e54cca23821b0f5a535457281e680b319340dd80db001d009e32681bb00ea003c02c81ab004e032c3c280d7038e036e10382832e82) (ReplayFast.packedGroup 6 0xb433886eb011a002c0ba87770a3e5c240a28caa806f1cf4011400980f2001c00780630012008a014c023001d00361c4807c800f006c05f800f053200340d88029000e01da014d2fb0019001e0038389001e00340d8827d02f600a404a81db074e089c10580aa8053001c006800f005206c41d382f50f2a0acc0414029807602cc007400d803602fa003c00f001a0bd40568037000d003600d80bf001e003401d81b7015e021c3ca82b2801b06c4007802901820294007825f007606dc05785470126003403a87008183089c048801b0359004e3b886eb002502fe003800f10da02f61ba80628007000c4f7405d8006017205dc00305a502de00180cc810f000c04340578006015a05ac003103102ce00181368163000c0cb40af80060312054c003015100ce0018032815b000ca9b40ab80062c02026c0030099029e00194e0814b000ca66401980060062051c003199902760018cca8137000c1b6409980060daa04ac00306dd024e00183668123000c1da408f8006421a042c00320d10206001908e80fb000c1d9407986ea003a003c003001e01e410780070432070a025c26d009501ee00183ba80f3000c049800e80ef000c061800e80eb003c12781a502b20442039c27101f901c61d7806f80060452000c00300e2006c0d7856f0f16538c644844d00de0dd40008ccb012a064a038c003017606ba037c0030a86560405a406d824601ae00194e280d3000c5bc40658006538c1b280d516ed015600194e302d2028410d856f0f1602d413a8c6300a9018e001800080b3000c816405180063e4a027c5c10bc61b3410484091295012e001908a8093000c7274047898e13140534043800607b4727800303da2d7a020c0030c96193432480e30082328c89c40418006328201ac0031dde01ac12b822b1dfd00c60018c8880572ca40088af88053000c061402780060702009c0130ee1009600180ba8043000c5c840138006004c3178205123600e403c800b0c5a185c311812b15b6009428f91930a1a13f43a2817502b60a4401386e9046604840f084b500be0082013c0030032012404b818303bd0096001862f0026081448d80792a0d004e00980238006010a009c62f048d003607080b0801355241544003801e0dfc001800901ca0b640028065004e07ac05e8e388013000c004801325f60144011867d0ce2003403a802900c60512006c023002619f4004800300a24bec05f800d00e60e841d5802900da456c09c804a80470024009800300a24bec02c80728027003403d80030012003413f829505e602ac0378082801300340048077004d0026001800d00a20c94015808f041a07c446e804f008e39d4730800904b2004c6f340038062003400580350046003c1d683a107560dfc192802b004e023c023820d0bb21964002817111ba000c0128040809f001446e8164804700d4006800f06fe1e0c041802307520cac17a8046806b003c12f91591c72003c12f91590e7a0eb41d5837f005209fc97d80370122004c03e402980524264655845303e900c6038804f001a002c007803118c6372401a8d9300fe0c5c18480051bce3bd43d7835329ba031c0c38046806b00d4018c00f006201a413f8b7325f6066403e808104fa1cf46bc821706fe004a040c069001e4bec006811f010501f6006900b2162096c824406980d20034007807b805201de1d6808280d301c4034806d82664262034c005001e01c400585d513061ebc023867100d201b405b834f00ee067c149854b2cca061c0ca4077823e57a203ac3ab00e500a60068c9100523dda039c00d1dee3b5412a8f0880e30cdc0068373001e0eac16d8ef72b9e039a027c00f009e0294006813d064901b6a6e80632e1101a606c8cab00c6537201acb730069013e5b980a5006b00d4007802b841e009a014c00d1922361c64f4027801a009c82280c11b6d009673a8cfb020a35b2006c00f005200341d481fd00560d441bf8e41004a011a015c0291af205a2014c00d06a200ac014807280570094072837f001a0eb41d4835101ba0034015806d042215ac00380ca804b0d4400683a9075a0bd41118025082e35e409a402586fe167c93083c7001a0bd411183ad07520d641a882cb026a1314034400d801a43d40068075009e01c403b807b011e00940098ebe80f701c40278351195501de006804706a2002465540638016018a027c071001a0014326800b00ee011c027867d028a018e286851f00c501de00680758f661ebc8df404f801a01d41068131009d01d6006820d00e21cb40514071a92a05140069495041a0eac15d804f801a00142b584b106b219341344025801a001404788dd2e1d0036006804f011e0324027808f001a01d4005837f06a20d2c1ab807b00e20ee40a2802509621434262851f0e4a3b040bf400d869601d406f837f012e00341dc81ef00490036047809706b2002c1d58e3903be0a4c0a28d850436317c0064075809e03d41c8804f06fe581c059404f86a200a403b809d03f6013c03a811707560a4c72040758de201d203bc02906a201dc027c0c9009d01de014835100ee025c03e803903be0a4c6c28145231e02041d5812f04720212040c02901a101f6014835106fe01f404083ab004a013c04b96b50525020601480ac80fb00a41a880779c820eac162402981be003c01480770752))) (q (ReplayFast.packedGroup 5 0x48408c809b00be15240bc81631fa605f401e89a5083a080c02b4003800e0be4007800300fe026c05286470a920932001c00705f2003c0fb843522050006007800300160014000856f21ea0032005c00700120be400f800f0052048c010897d0239000e0038009001e002c00180270246008a001c0070012003c17c829d0006193487a81690026019400b80a10215002e003800f00da01ba001c007013e006c00482f9001e0aac179973b0056005400881e1069201e40014009801e01a40054007801200741d78007001e0124004801d075e001c007800b21ea006200ec02d005e009400c8009000e003c05b8053039205a414e80d50682005c182801c805b00bc003800f005a0bd405b402d8032003c0168169048a00bc00380b70dce1bac05d805d2a92360c76a8dfd1e7a013c685402d805a00be00c8007001e43d4013402d800e014c0074025801e00640128007005a00142b7800d801a0154051402d801e0064012800700a500963c590f5016a1cf200cc0070012003c03880308013001c0078009004a006c0048007001e008c04b82a90179002600d8008801b00b40004009801202440068007001e01ac1ad803280130034003800f00d6002400c802f29ba001c007864d007e4262017c00d005e0e9c003809300671934002800f195604b420b8047032900be0038049001d0066004800d000a001c00786870cea00042b791bf003206f4044802f00fa04c41b0402f8f1615bc000800f074e02642a18268803300142b78019237d00b607c8055013900660028675000e000400781e506b61bf40fc81ac801b006400390f5001e00b40068092805b006c0048005000e43d4000800f29ba0dd40428051062e020200cc00f000e43d4037400d874e00c2005c00b001a012c028400d80e60762005c05900e64112004c00d000a001c005800905ea003c019802d008a00bc00c84510ee2004c12f80b9078d00be019800d001e002400582f5005a0114003806b0016002411b8063001a001400782f50066004c0168045237a001c2298633003e016c02094d500690066035800e801b001c01b8019009a025c0078009005e0aa40068b6e806f002401c82f5006646f4003800f006e00940118097003e0aa420c805a8073001c0078063004a23640114037811e003c003816700ae025c14980d71d5500ce0048007001e1e2c01980b5006d00ce00780050cea00042b781bb237e034c27384e901f10026005800900c1004e01681b88013001c007800900fa004c054835b06ba0d7c058801900ce45740024013995604b4021804d007200ca005c07d071606b403d4009800e003c0098009000a) (q (ReplayFast.packedGroup 1 0x167c10f4003800e003c001808b00ee000e97d80018036001c007800905e60be4000838d0f22033c9bc90db24f217e405384ed0a0213f43a580030ca2) (ReplayFast.packedGroup 0 0x6c00080bf0002003c0018097082e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37051 : (runProg 6 (evenMask 217) (s37051,get4 s37051 0) p37051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h76 h78 h87 h90 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7619 u104 104),(R u1 Z3 1)⟩,⟨Z1001,Z4793,Z1001,Z1001⟩,⟨Z1837,Z5829,Z1837,Z1837⟩,⟨Z2633,Z7070,Z2633,Z2633⟩⟩,⟨⟨(R Z189 u76 76),Z3759,(R (R Z7781 u64 64) u128 128),(R Z189 u76 76)⟩,⟨Z1125,Z5214,Z1125,Z1125⟩,⟨Z2050,Z6302,Z2050,Z2050⟩,⟨Z2774,(R Z7248 u10 10),Z2774,Z2774⟩⟩,⟨⟨Z360,Z4038,Z360,Z360⟩,⟨(R u93 Z1293 93),Z5384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2240 107),(R Z6766 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),(R Z7338 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u16 16),Z4596,(R (R u14 (R Z694 u10 10) 14) u16 16),(R (R u14 (R Z694 u10 10) 14) u16 16)⟩,⟨(R u93 Z1554 93),Z5502,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6929 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3119 45),Z7444,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R (R Z7651 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1023,(R Z4843 u27 27),Z1023,Z1023⟩,⟨Z1887,Z5853,Z1887,Z1887⟩,⟨Z2664,(R (R Z7174 u10 10) u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R Z7834 u104 104),(R u65 Z237 65)⟩,⟨Z1145,(R Z5257 u27 27),Z1145,Z1145⟩,⟨Z2066,(R Z6426 u104 104),Z2066,Z2066⟩,⟨(R u23 Z2797 23),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z391,Z4232,Z391,Z391⟩,⟨Z1389,Z5405,Z1389,Z1389⟩,⟨(R u107 Z2273 107),Z6806,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R Z7365 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z775,Z4652,Z775,Z775⟩,⟨(R u96 Z1654 96),(R Z5686 u27 27),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2508 113),Z6967,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3180 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,Z7682,(R u65 Z70 65)⟩,⟨Z1039,Z4881,Z1039,Z1039⟩,⟨Z1962,Z5869,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7192 u10 10),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨(R u23 Z1162 23),Z5300,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2197,Z6556,Z2197,Z2197⟩,⟨(R Z2838 u87 87),(R Z7293 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4307,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1444 96),(R Z5448 u27 27),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2320 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),Z7398,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u26 Z894 26),Z4698,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5702 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3211,Z7527,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7736,Z141⟩,⟨Z1102,Z4900,Z1102,Z1102⟩,⟨Z1996,(R (R Z6098 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2746,(R (R (R Z7226 u10 10) u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨Z1214,Z5321,Z1214,Z1214⟩,⟨(R u43 Z2223 43),Z6721,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2865 u64 64),(R Z7317 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R Z4489 u27 27),(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R u93 Z1506 93),Z5483,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6908 u10 10),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3078 u64 64),Z7421,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4728,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1775,Z5805,Z1775,Z1775⟩,⟨Z2575,Z7032,Z2575,Z2575⟩,⟨Z3328,(R (R Z7577 u64 64) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R (R Z7629 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1005,Z4797,Z1005,Z1005⟩,⟨Z1856,Z5836,Z1856,Z1856⟩,⟨Z2647,(R (R Z7106 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z193 u76 76),Z3763,(R (R Z7790 u64 64) u128 128),(R Z193 u76 76)⟩,⟨Z1130,Z5218,Z1130,Z1130⟩,⟨Z2054,Z6316,Z2054,Z2054⟩,⟨Z2778,(R Z7253 u10 10),Z2778,Z2778⟩⟩,⟨⟨Z369,Z4042,Z369,Z369⟩,⟨(R u26 Z1309 26),Z5388,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2244 43),(R (R Z6773 u16 16) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2950 26),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R u96 (R u93 Z1599 93) 96),Z5507,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6935,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7452 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7657,(R u1 Z39 1)⟩,⟨Z1027,(R Z4847 u27 27),Z1027,Z1027⟩,⟨(R u45 Z1892 45),Z5857,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R (R Z7178 u10 10) u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u14 Z256 14),Z3826,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u14 Z256 14)⟩,⟨(R u23 Z1150 23),Z5283,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2072,(R (R Z6448 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u23 Z2805 23),(R (R (R Z7277 u10 10) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z401 u104 104),Z4244,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1395,Z5409,Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R Z6812 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u96 Z813 96),Z4672,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1662 96),(R Z5690 u27 27),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u113 Z2512 113),Z6973,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3189,Z7492,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z7687 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u23 Z1046 23),Z4886,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1969,(R Z5964 u10 10),Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R (R (R Z7201 u10 10) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,Z3867,Z296,Z296⟩,⟨(R u23 Z1166 23),Z5304,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2202,(R Z6580 u104 104),Z2202,Z2202⟩,⟨Z2843,(R Z7297 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4345,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5452 u27 27),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 Z2326 109),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3041 107),Z7403,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z922,Z4702,Z922,Z922⟩,⟨Z1743,(R Z5706 u27 27),Z1743,Z1743⟩,⟨(R u49 Z2530 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3235 u64 64),(R (R Z7545 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3691,(R (R Z7740 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1106,Z5193,Z1106,Z1106⟩,⟨Z2018,(R Z6216 u10 10),Z2018,Z2018⟩,⟨Z2754,(R Z7231 u10 10),Z2754,Z2754⟩⟩,⟨⟨Z344,Z3988,Z344,Z344⟩,⟨(R u96 Z1238 96),Z5325,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u107 Z2227 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2873,(R Z7322 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R Z4497 u27 27),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u93 Z1514 93),Z5487,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2358 109),(R Z6914 u10 10),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,Z7425,Z3093,Z3093⟩⟩,⟨⟨Z989,(R Z4772 u27 27),Z989,Z989⟩,⟨Z1781,Z5809,Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R Z7044 u10 10),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3353,Z7588,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z7641,(R u65 Z25 65)⟩,⟨Z1009,Z4807,Z1009,Z1009⟩,⟨Z1862,Z5843,Z1862,Z1862⟩,⟨Z2652,(R Z7139 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R (R Z7802 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1134,(R Z5249 u27 27),Z1134,Z1134⟩,⟨Z2058,Z6336,Z2058,Z2058⟩,⟨Z2782,(R Z7257 u10 10),Z2782,Z2782⟩⟩,⟨⟨(R Z378 u16 16),Z4192,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1316 26),Z5393,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2248 43),Z6784,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u26 Z2959 26),(R Z7351 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4632,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 Z1605 96),(R Z5676 u27 27),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2484 u128 128),Z6944,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7459,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R Z7667 u104 104),(R u65 Z62 65)⟩,⟨Z1031,Z4871,Z1031,Z1031⟩,⟨(R u109 Z1925 109),Z5861,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R (R Z7183 u10 10) u16 16),Z2673,Z2673⟩⟩,⟨⟨Z263,Z3831,(R (R Z7851 u64 64) u128 128),Z263⟩,⟨(R u23 Z1154 23),Z5289,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6460,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2816,(R Z7284 u10 10),Z2816,Z2816⟩⟩,⟨⟨(R Z405 u104 104),Z4254,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1409,Z5413,Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6821,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2997 u90 90),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1672 96),(R Z5694 u27 27),(R u96 Z1672 96),(R u96 Z1672 96)⟩,⟨(R u113 Z2517 113),Z6978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3203,Z7503,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R (R Z7696 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),Z4892,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1988,(R (R Z6026 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z7211 u10 10),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1201,Z5308,Z1201,Z1201⟩,⟨Z2206,(R (R Z6688 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2850,(R Z7303 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4356,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u93 Z1497 93),Z5475,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6898,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3047,Z7411,Z3047,Z3047⟩⟩,⟨⟨(R Z933 u90 90),Z4708,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,Z5791,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z7010 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3260 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3712,(R (R (R Z7758 u64 64) u104 104) u128 128),Z164⟩,⟨Z1110,Z5202,Z1110,Z1110⟩,⟨Z2035,(R Z6236 u16 16),Z2035,Z2035⟩,⟨Z2763,(R Z7235 u10 10),Z2763,Z2763⟩⟩,⟨⟨(R Z350 u87 87),Z4019,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1243,(R Z5356 u27 27),Z1243,Z1243⟩,⟨(R u107 Z2232 107),(R Z6751 u10 10),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7327 u16 16),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4502 u27 27),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u93 Z1518 93),Z5494,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2381 u78 78),(R Z6918 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3100 u128 128),Z7430,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z993,Z4781,Z993,Z993⟩,⟨(R u43 Z1801 43),Z5818,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),(R Z7054 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,Z7645,(R u65 Z29 65)⟩,⟨Z1019,Z4811,Z1019,Z1019⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,⟨Z2660,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z227 65)⟩,⟨Z1140,(R Z5253 u27 27),Z1140,Z1140⟩,⟨Z2062,Z6364,Z2062,Z2062⟩,⟨Z2786,(R Z7262 u10 10),Z2786,Z2786⟩⟩,⟨⟨Z382,(R Z4208 u27 27),Z382,Z382⟩,⟨(R u26 Z1325 26),Z5399,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6794,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u26 Z2965 26),(R Z7358 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z758,Z4640,Z758,Z758⟩,⟨(R u93 Z1614 93),(R Z5682 u27 27),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2495 49),Z6954,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3165,(R Z7475 u104 104),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u65 Z66 65)⟩,⟨Z1035,Z4876,Z1035,Z1035⟩,⟨Z1943,Z5865,Z1943,Z1943⟩,⟨Z2677,(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z276,Z3858,Z276,Z276⟩,⟨(R u23 Z1158 23),Z5295,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2155,Z6520,Z2155,Z2155⟩,⟨Z2834,(R Z7288 u10 10),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),Z4279,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5417,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 Z2314 109),Z6843,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R Z7393 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4688,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u96 Z1676 96) u128 128),(R Z5698 u27 27),(R (R u96 Z1676 96) u128 128),(R (R u96 Z1676 96) u128 128)⟩,⟨Z2522,Z6982,Z2522,Z2522⟩,⟨(R Z3207 u128 128),Z7517,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7728,(R u65 Z127 65)⟩,⟨Z1098,Z4896,Z1098,Z1098⟩,⟨(R Z1992 u104 104),Z6052,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2734,(R Z7218 u10 10),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z310 23),Z3879,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1207 23),Z5312,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2216 43),(R Z6715 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2859,(R Z7308 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z557 107),(R Z4480 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1501 93),Z5479,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2334 45),(R Z6904 u10 10),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3073 u64 64),Z7415,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z970,Z4716,Z970,Z970⟩,⟨Z1770,Z5798,Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R Z7572 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z180,Z3733,(R (R Z7765 u64 64) u128 128),Z180⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨(R Z2044 u104 104),(R Z6280 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2770,(R Z7239 u10 10),Z2770,Z2770⟩⟩,⟨⟨Z354,Z4028,Z354,Z354⟩,⟨(R u96 Z1247 96),(R Z5360 u27 27),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u107 Z2236 107),(R Z6760 u10 10),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R Z7332 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4507 u27 27),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u26 (R u14 Z1538 14) 26),Z5498,(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6924 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3104 u128 128),Z7435,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z997,(R Z4787 u27 27),Z997,Z997⟩,⟨(R u107 Z1819 107),Z5825,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7064 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3397,Z7602,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u1 Z18 1)⟩,⟨Z1002,Z4794,Z1002,Z1002⟩,⟨Z1849,Z5830,Z1849,Z1849⟩,⟨Z2639,(R (R Z7081 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z190,Z3760,(R Z7783 u104 104),Z190⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨Z2051,Z6304,Z2051,Z2051⟩,⟨Z2775,(R Z7249 u10 10),Z2775,Z2775⟩⟩,⟨⟨Z363,Z4039,Z363,Z363⟩,⟨(R u93 Z1299 93),Z5385,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2241 107),(R Z6767 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(R Z7339 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4600,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u96 Z1560 96),Z5503,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2435,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3127 u29 29),Z7448,(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7654 u104 104),Z35⟩,⟨Z1024,(R Z4844 u27 27),Z1024,Z1024⟩,⟨(R Z1888 u104 104),Z5854,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2665,(R (R Z7175 u10 10) u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R Z7837 u104 104),(R u65 Z239 65)⟩,⟨Z1146,Z5279,Z1146,Z1146⟩,⟨Z2067,(R Z6428 u104 104),Z2067,Z2067⟩,⟨Z2801,(R (R Z7272 u10 10) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z393,Z4234,Z393,Z393⟩,⟨Z1390,Z5406,Z1390,Z1390⟩,⟨(R u107 Z2274 107),Z6808,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,(R Z7366 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R u96 Z1656 96),(R Z5687 u27 27),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2509 113),Z6968,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7683,(R u65 Z71 65)⟩,⟨Z1040,Z4882,Z1040,Z1040⟩,⟨Z1964,Z5870,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z7193 u10 10),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R u23 Z1163 23),Z5301,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2198,(R (R Z6566 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z2839 u87 87),(R Z7294 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4322 u27 27),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 Z1446 96),(R Z5449 u27 27),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2321 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),Z7399,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u26 Z901 26),Z4699,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5703 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z6992,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3222,(R (R Z7530 u64 64) u128 128),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3684,Z7737,(R u12 Z146 12)⟩,⟨Z1103,Z4901,Z1103,Z1103⟩,⟨Z2006,(R (R Z6100 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2748,(R Z7227 u10 10),Z2748,Z2748⟩⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,⟨Z1217,Z5322,Z1217,Z1217⟩,⟨(R u43 Z2224 43),Z6722,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2866 u64 64),(R Z7318 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z4491 u27 27),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u93 Z1507 93),Z5484,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6910 u10 10),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3080,(R (R Z7422 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z985 u87 87),Z4732,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,Z5806,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,Z7578,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R (R Z7632 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1006,Z4798,Z1006,Z1006⟩,⟨Z1858,Z5837,Z1858,Z1858⟩,⟨Z2648,Z7109,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R (R Z7793 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1131,Z5219,Z1131,Z1131⟩,⟨Z2055,(R Z6326 u104 104),Z2055,Z2055⟩,⟨Z2779,(R Z7254 u10 10),Z2779,Z2779⟩⟩,⟨⟨Z372,Z4043,Z372,Z372⟩,⟨(R u26 Z1311 26),Z5389,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2245 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2953 26),(R Z7343 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z736,Z4620,Z736,Z736⟩,⟨(R u96 (R u93 Z1601 93) 96),Z5508,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6936,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7455 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7658,(R u1 Z41 1)⟩,⟨Z1028,(R Z4848 u27 27),Z1028,Z1028⟩,⟨(R u45 Z1898 45),Z5858,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,(R (R Z7179 u10 10) u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u14 Z258 14),Z3827,Z7843,(R u14 Z258 14)⟩,⟨(R u23 Z1151 23),Z5284,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2075,Z6452,Z2075,Z2075⟩,⟨(R u23 Z2806 23),(R (R Z7279 u10 10) u104 104),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R Z402 u104 104),Z4246,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1398,Z5410,Z1398,Z1398⟩,⟨(R u45 Z2300 45),Z6814,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2994 u90 90),(R Z7379 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u96 Z823 96),Z4676,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1663 96),(R Z5691 u27 27),(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u113 Z2513 113),Z6974,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3191,Z7497,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7688,(R u1 Z91 1)⟩,⟨(R Z1067 u29 29),Z4887,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1976,Z5972,Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R Z7203 u10 10),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1167 23),Z5305,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2203,(R (R Z6598 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2844,(R Z7298 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z512,Z4347,Z512,Z512⟩,⟨(R u93 Z1494 93),(R Z5453 u27 27),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2327 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3042 107),(R Z7405 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z930 u90 90),Z4703,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1746,(R Z5707 u27 27),Z1746,Z1746⟩,⟨(R u49 Z2532 49),Z7005,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3236 u64 64),(R Z7552 u104 104),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3707,(R (R Z7747 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1107,(R Z5196 u27 27),Z1107,Z1107⟩,⟨Z2020,(R Z6218 u10 10),Z2020,Z2020⟩,⟨Z2757,(R (R Z7232 u10 10) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z347 u87 87),(R Z4002 u27 27),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1240,Z5326,Z1240,Z1240⟩,⟨(R u107 Z2228 107),(R Z6732 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,(R Z7323 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z618,(R Z4498 u27 27),Z618,Z618⟩,⟨(R u93 Z1515 93),Z5489,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2360 109),(R Z6915 u10 10),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3094,Z7426,Z3094,Z3094⟩⟩,⟨⟨Z990,Z4776,Z990,Z990⟩,⟨Z1782,Z5811,Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z7049 u10 10),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,Z7593,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R (R Z7642 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1016,Z4808,Z1016,Z1016⟩,⟨Z1863,Z5844,Z1863,Z1863⟩,⟨Z2653,(R (R Z7144 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z221 65)⟩,⟨Z1137,(R Z5250 u27 27),Z1137,Z1137⟩,⟨Z2059,(R (R Z6346 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2783,(R (R Z7259 u10 10) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z379 u16 16),Z4194,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1318 26),Z5394,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6788,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u26 Z2961 26),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z749 u16 16),Z4636,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 Z1608 96),(R Z5677 u27 27),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7460 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R Z7673 u104 104),(R u65 Z63 65)⟩,⟨Z1032,Z4872,Z1032,Z1032⟩,⟨(R u109 Z1930 109),Z5862,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R (R Z7184 u10 10) u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u14 Z265 14),Z3832,(R (R Z7852 u64 64) u128 128),(R u14 Z265 14)⟩,⟨(R u23 Z1155 23),Z5290,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6476,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2818,(R Z7285 u10 10),Z2818,Z2818⟩⟩,⟨⟨Z406,(R Z4266 u27 27),Z406,Z406⟩,⟨Z1411,Z5414,Z1411,Z1411⟩,⟨(R u45 Z2311 45),Z6824,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2998 u90 90),(R Z7388 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4684,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u96 Z1673 96) u128 128),(R Z5695 u27 27),(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u113 Z2518 113),Z6979,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3204,(R Z7506 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,Z7703,(R u65 Z118 65)⟩,⟨Z1095,Z4893,Z1095,Z1095⟩,⟨Z1989,(R (R Z6028 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R (R (R Z7214 u10 10) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3876,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1202 23),Z5309,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2212 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,(R Z7305 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z551 107),Z4361,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z7412,Z3052,Z3052⟩⟩,⟨⟨(R Z934 u90 90),Z4709,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,Z5792,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3261 u128 128),Z7567,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z173,Z3713,Z7760,Z173⟩,⟨Z1111,Z5203,Z1111,Z1111⟩,⟨Z2038,(R Z6248 u16 16),Z2038,Z2038⟩,⟨Z2764,(R Z7236 u10 10),Z2764,Z2764⟩⟩,⟨⟨(R Z351 u87 87),Z4020,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u96 Z1244 96),(R Z5357 u27 27),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u107 Z2233 107),(R Z6752 u10 10),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7328 u16 16),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4504 u27 27),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,Z5495,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3101 u128 128),Z7432,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z994,Z4782,Z994,Z994⟩,⟨(R u43 Z1802 43),Z5819,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),(R Z7055 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3392,(R Z7599 u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7647,(R u65 Z30 65)⟩,⟨Z1020,Z4812,Z1020,Z1020⟩,⟨(R Z1884 u104 104),Z5850,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2661,(R (R Z7171 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z231 65),Z3799,(R (R Z7829 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1142,(R Z5254 u27 27),Z1142,Z1142⟩,⟨Z2063,(R (R Z6400 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2787,(R Z7263 u10 10),Z2787,Z2787⟩⟩,⟨⟨Z384,Z4220,Z384,Z384⟩,⟨(R u26 (R Z1330 u10 10) 26),Z5401,(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u107 Z2269 107),Z6798,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R Z7360 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z762,Z4644,Z762,Z762⟩,⟨Z1617,(R Z5683 u27 27),Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6959,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3167,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,Z7678,(R u65 Z67 65)⟩,⟨Z1036,Z4878,Z1036,Z1036⟩,⟨Z1955,Z5866,Z1955,Z1955⟩,⟨Z2678,(R Z7189 u10 10),Z2678,Z2678⟩⟩,⟨⟨Z277,Z3859,Z277,Z277⟩,⟨(R u23 Z1159 23),Z5296,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2177 u10 10),(R (R Z6530 u64 64) u128 128),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R Z2835 u87 87),(R (R (R Z7289 u10 10) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4280,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1428 26),(R Z5445 u27 27),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2315 109),Z6844,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u96 Z1677 96) u128 128),(R Z5699 u27 27),(R (R u96 Z1677 96) u128 128),(R (R u96 Z1677 96) u128 128)⟩,⟨(R u49 Z2523 49),Z6987,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3208 u128 128),Z7522,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R (R Z7729 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1099,Z4897,Z1099,Z1099⟩,⟨(R Z1993 u104 104),Z6056,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2736,(R Z7220 u10 10),Z2736,Z2736⟩⟩,⟨⟨(R u23 Z320 23),Z3880,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1208 23),(R Z5315 u27 27),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2218 43),Z6716,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2861 u64 64),(R Z7309 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4484 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1503 93),Z5480,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2335 45),(R Z6905 u10 10),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3075 u64 64),(R Z7417 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z971,Z4720,Z971,Z971⟩,⟨Z1771,Z5799,Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R Z7024 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,Z7573,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z183,Z3735,(R (R Z7767 u64 64) u128 128),Z183⟩,⟨Z1115,Z5207,Z1115,Z1115⟩,⟨(R Z2046 u104 104),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2771,(R Z7244 u10 10),Z2771,Z2771⟩⟩,⟨⟨Z356,Z4032,Z356,Z356⟩,⟨(R Z1250 u87 87),(R Z5361 u27 27),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2237 107),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),(R Z7333 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4508 u27 27),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u14 Z1539 14),Z5499,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6926 u16 16) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3105,Z7440,Z3105,Z3105⟩⟩,⟨⟨Z998,Z4790,Z998,Z998⟩,⟨(R u107 Z1827 107),Z5826,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7065 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3399,(R (R Z7604 u64 64) u128 128),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7623,(R u65 Z19 65)⟩,⟨Z1003,Z4795,Z1003,Z1003⟩,⟨Z1850,Z5831,Z1850,Z1850⟩,⟨Z2645,Z7092,Z2645,Z2645⟩⟩,⟨⟨(R Z191 u76 76),Z3761,(R Z7784 u104 104),(R Z191 u76 76)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨Z2052,Z6312,Z2052,Z2052⟩,⟨Z2776,(R Z7250 u10 10),Z2776,Z2776⟩⟩,⟨⟨Z365,Z4040,Z365,Z365⟩,⟨(R Z1304 u90 90),Z5386,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2242,(R Z6769 u16 16),Z2242,Z2242⟩,⟨Z2946,(R Z7340 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u14 (R Z696 u10 10) 14),Z4604,(R u14 (R Z696 u10 10) 14),(R u14 (R Z696 u10 10) 14)⟩,⟨Z1572,Z5504,Z1572,Z1572⟩,⟨(R Z2456 u64 64),Z6933,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),Z7449,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7655,(R u1 Z36 1)⟩,⟨Z1025,(R Z4845 u27 27),Z1025,Z1025⟩,⟨(R Z1889 u104 104),Z5855,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2666,(R (R Z7176 u10 10) u16 16),Z2666,Z2666⟩⟩,⟨⟨Z247,Z3816,(R (R (R Z7839 u64 64) u104 104) u128 128),Z247⟩,⟨Z1147,Z5281,Z1147,Z1147⟩,⟨Z2068,Z6436,Z2068,Z2068⟩,⟨(R u23 Z2802 23),(R Z7274 u10 10),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z396,Z4236,Z396,Z396⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨(R u107 Z2276 107),Z6809,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,(R Z7368 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u96 Z811 96),Z4664,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u96 Z1657 96),(R Z5688 u27 27),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2510 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3182 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R Z7684 u64 64) u128 128),Z87⟩,⟨Z1041,Z4884,Z1041,Z1041⟩,⟨Z1965,Z5871,Z1965,Z1965⟩,⟨(R u49 Z2692 49),(R Z7198 u10 10),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3864,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1164 23),Z5302,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2200,(R (R Z6568 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2840,(R Z7295 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4324 u27 27),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1448,(R Z5450 u27 27),Z1448,Z1448⟩,⟨(R u109 Z2323 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3035 107),Z7401,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z906,Z4700,Z906,Z906⟩,⟨Z1731,(R Z5704 u27 27),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6997,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3232 u64 64),Z7534,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3688,Z7738,(R u12 Z150 12)⟩,⟨Z1104,Z4902,Z1104,Z1104⟩,⟨Z2015,(R (R Z6172 u10 10) u16 16),Z2015,Z2015⟩,⟨Z2749,(R Z7228 u10 10),Z2749,Z2749⟩⟩,⟨⟨Z335,Z3886,Z335,Z335⟩,⟨Z1220,Z5323,Z1220,Z1220⟩,⟨(R u43 Z2225 43),(R Z6725 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R Z4492 u27 27),(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨(R u93 Z1510 93),Z5485,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2356 109),(R Z6912 u10 10),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3082,Z7423,Z3082,Z3082⟩⟩,⟨⟨Z986,Z4768,Z986,Z986⟩,⟨Z1779,Z5807,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3351,Z7584,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z7633,(R u65 Z23 65)⟩,⟨Z1007,(R Z4801 u27 27),Z1007,Z1007⟩,⟨Z1859,Z5841,Z1859,Z1859⟩,⟨Z2650,(R (R Z7117 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R (R Z7795 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1132,Z5220,Z1132,Z1132⟩,⟨Z2056,(R Z6328 u104 104),Z2056,Z2056⟩,⟨Z2780,(R Z7255 u10 10),Z2780,Z2780⟩⟩,⟨⟨(R Z375 u16 16),Z4044,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1312 26),Z5391,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6779,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u26 Z2956 26),(R Z7344 u16 16),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z746 u16 16),Z4624,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z5674 u27 27),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6937,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u109 Z3143 109),Z7456,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R (R Z7659 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1029,Z4868,Z1029,Z1029⟩,⟨(R u109 Z1918 109),Z5859,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,(R (R Z7181 u10 10) u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u14 Z261 14),Z3829,(R (R Z7845 u64 64) u128 128),(R u14 Z261 14)⟩,⟨(R u23 Z1152 23),Z5286,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6456,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u23 Z2807 23),(R (R (R (R Z7282 u10 10) u64 64) u104 104) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z403 u104 104),Z4248,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1407,Z5411,Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2995 u90 90),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4677,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 Z1665 96),(R Z5692 u27 27),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2515 113),(R Z6976 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3201,(R (R Z7500 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7693,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4889,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1979,Z5984,Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R Z7206 u10 10),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1168 23),Z5306,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2204,(R (R Z6600 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2846,(R (R Z7301 u16 16) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4350,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u93 Z1495 93),Z5473,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3044 107),Z7406,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z931 u90 90),Z4704,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1749,Z5789,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z7007,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3237,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z7750,Z160⟩,⟨Z1108,Z5199,Z1108,Z1108⟩,⟨Z2021,(R Z6220 u10 10),Z2021,Z2021⟩,⟨Z2759,(R Z7233 u10 10),Z2759,Z2759⟩⟩,⟨⟨Z348,Z4016,Z348,Z348⟩,⟨(R u96 Z1241 96),(R Z5354 u27 27),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u107 Z2229 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7325 u16 16),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4499 u27 27),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1516 93),Z5490,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3098,(R Z7428 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z991,Z4778,Z991,Z991⟩,⟨Z1784,Z5815,Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,Z7595,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z7643,(R u65 Z27 65)⟩,⟨Z1017,Z4809,Z1017,Z1017⟩,⟨Z1866,Z5845,Z1866,Z1866⟩,⟨Z2654,(R Z7152 u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R (R Z7811 u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1138,(R Z5251 u27 27),Z1138,Z1138⟩,⟨Z2060,(R (R Z6348 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2784,(R Z7260 u10 10),Z2784,Z2784⟩⟩,⟨⟨Z380,Z4196,Z380,Z380⟩,⟨(R u26 Z1320 26),Z5395,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2250 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2962 26),(R Z7353 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z752,Z4637,Z752,Z752⟩,⟨(R u93 Z1610 93),(R Z5678 u27 27),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6946,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R Z7674 u104 104),(R u65 Z64 65)⟩,⟨Z1033,Z4873,Z1033,Z1033⟩,⟨(R u109 Z1931 109),Z5863,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,(R (R Z7185 u10 10) u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u14 Z267 14),Z3852,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u23 Z1156 23),Z5291,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,(R (R (R Z7286 u10 10) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z429 u10 10),(R Z4268 u27 27),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1412,Z5415,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R Z7390 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4685,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u96 Z1674 96) u128 128),(R Z5696 u27 27),(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,⟨(R u113 Z2519 113),Z6980,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3205 u128 128),Z7507,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R (R Z7704 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1096,Z4894,Z1096,Z1096⟩,⟨(R Z1990 u104 104),(R Z6040 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7215 u10 10),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3877,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1204 23),Z5310,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2213 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2853,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z554 107),Z4363,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),(R (R Z6901 u10 10) u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,Z7413,Z3056,Z3056⟩⟩,⟨⟨Z936,Z4711,Z936,Z936⟩,⟨Z1756,Z5796,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z7016 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3262 u128 128),Z7568,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z174,Z3715,(R (R Z7762 u64 64) u128 128),Z174⟩,⟨Z1112,Z5204,Z1112,Z1112⟩,⟨Z2041,(R Z6252 u16 16),Z2041,Z2041⟩,⟨Z2768,(R (R (R Z7237 u10 10) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z352 u87 87),Z4024,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u96 Z1245 96),(R Z5358 u27 27),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u107 Z2234 107),(R Z6754 u10 10),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7330 u16 16),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4505 u27 27),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 (R u14 Z1536 14) 26),Z5496,(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3102,(R (R Z7433 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z995,Z4783,Z995,Z995⟩,⟨(R u107 Z1815 107),Z5823,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z7056 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3393,Z7600,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,Z7648,(R u65 Z31 65)⟩,⟨Z1021,(R Z4840 u27 27),Z1021,Z1021⟩,⟨(R Z1885 u104 104),Z5851,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2662,(R (R Z7172 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R (R Z7831 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1143,(R Z5255 u27 27),Z1143,Z1143⟩,⟨Z2064,Z6404,Z2064,Z2064⟩,⟨Z2795,(R (R (R Z7264 u10 10) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z387,Z4224,Z387,Z387⟩,⟨(R u26 (R Z1333 u10 10) 26),Z5403,(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨(R u107 Z2270 107),Z6801,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z773,Z4646,Z773,Z773⟩,⟨(R u96 Z1652 96),(R Z5684 u27 27),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2506 113),Z6961,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3176,(R (R Z7482 u64 64) u128 128),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,Z7679,(R u65 Z68 65)⟩,⟨Z1037,Z4879,Z1037,Z1037⟩,⟨Z1956,Z5867,Z1956,Z1956⟩,⟨Z2679,(R Z7190 u10 10),Z2679,Z2679⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨(R u23 Z1160 23),Z5298,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2178 u10 10),(R (R Z6532 u64 64) u128 128),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R Z2836 u87 87),(R (R (R Z7291 u10 10) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4296,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z5446 u27 27),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u109 Z2316 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u27 27),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5700 u27 27),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),Z6988,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,Z7523,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R (R Z7732 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1100,Z4898,Z1100,Z1100⟩,⟨Z1994,Z6068,Z1994,Z1994⟩,⟨Z2737,(R Z7222 u10 10),Z2737,Z2737⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨(R u23 Z1211 23),Z5318,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2221 43),Z6717,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2862 u64 64),(R Z7310 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4486 u27 27),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1504 93),Z5481,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6906 u10 10),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3076,Z7418,Z3076,Z3076⟩⟩,⟨⟨Z982,Z4724,Z982,Z982⟩,⟨Z1772,Z5802,Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,Z7574,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z186,Z3756,(R (R Z7768 u64 64) u128 128),Z186⟩,⟨Z1122,(R Z5210 u27 27),Z1122,Z1122⟩,⟨(R Z2047 u104 104),Z6296,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2772,(R Z7246 u10 10),Z2772,Z2772⟩⟩,⟨⟨Z357,Z4036,Z357,Z357⟩,⟨Z1254,(R Z5362 u27 27),Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R Z6764 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),(R Z7334 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u16 16),(R Z4512 u27 27),(R (R u14 (R Z692 u10 10) 14) u16 16),(R (R u14 (R Z692 u10 10) 14) u16 16)⟩,⟨(R u96 (R u93 Z1547 93) 96),Z5500,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),Z7442,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z999,Z4791,Z999,Z999⟩,⟨(R u107 Z1828 107),Z5827,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2626,Z2626⟩,⟨Z3403,(R (R Z7611 u64 64) u128 128),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3436,Z7628,(R u65 Z20 65)⟩,⟨Z1004,Z4796,Z1004,Z1004⟩,⟨Z1853,Z5832,Z1853,Z1853⟩,⟨Z2646,Z7098,Z2646,Z2646⟩⟩,⟨⟨(R Z192 u76 76),Z3762,(R (R (R Z7786 u64 64) u104 104) u128 128),(R Z192 u76 76)⟩,⟨Z1129,Z5217,Z1129,Z1129⟩,⟨Z2053,Z6314,Z2053,Z2053⟩,⟨Z2777,(R (R Z7251 u10 10) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z366,Z4041,Z366,Z366⟩,⟨(R u26 Z1308 26),Z5387,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2243 43),(R Z6770 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,(R Z7341 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R (R u14 (R Z697 u10 10) 14) u16 16),Z4612,(R (R u14 (R Z697 u10 10) 14) u16 16),(R (R u14 (R Z697 u10 10) 14) u16 16)⟩,⟨(R u23 Z1592 23),Z5506,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2457 u16 16),Z6934,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),Z7451,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,Z7656,(R u1 Z38 1)⟩,⟨Z1026,(R Z4846 u27 27),Z1026,Z1026⟩,⟨Z1890,Z5856,Z1890,Z1890⟩,⟨Z2667,(R (R Z7177 u10 10) u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u14 Z249 14),Z3817,(R (R (R Z7841 u64 64) u104 104) u128 128),(R u14 Z249 14)⟩,⟨(R u23 Z1149 23),Z5282,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2069,(R (R Z6446 u64 64) u128 128),Z2069,Z2069⟩,⟨(R u23 Z2803 23),(R Z7276 u10 10),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z400,Z4240,Z400,Z400⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨(R Z2294 u76 76),Z6810,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2989,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z812,Z4668,Z812,Z812⟩,⟨(R u96 Z1659 96),(R Z5689 u27 27),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2511 113),Z6972,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3184 u64 64),Z7489,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7686 u64 64) u128 128),Z88⟩,⟨Z1042,Z4885,Z1042,Z1042⟩,⟨Z1967,Z5872,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z7200 u10 10),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1165 23),Z5303,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2201,(R Z6578 u104 104),Z2201,Z2201⟩,⟨Z2841,(R Z7296 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4340,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 Z1457 96),(R Z5451 u27 27),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u109 Z2325 109),(R Z6869 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3037 107),Z7402,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z921,Z4701,Z921,Z921⟩,⟨Z1742,(R Z5705 u27 27),Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z6999,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3234 u64 64),(R (R Z7538 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3690,Z7739,(R u12 Z152 12)⟩,⟨Z1105,Z4903,Z1105,Z1105⟩,⟨Z2017,(R Z6208 u10 10),Z2017,Z2017⟩,⟨Z2750,(R Z7229 u10 10),Z2750,Z2750⟩⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,⟨(R Z1227 u32 32),Z5324,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u107 Z2226 107),Z6726,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2870,(R Z7320 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4496 u27 27),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1513 93),Z5486,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2357 109),(R Z6913 u10 10),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3087,Z7424,Z3087,Z3087⟩⟩,⟨⟨(R Z988 u87 87),Z4769,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,Z5808,Z1780,Z1780⟩,⟨(R u49 Z2586 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3352,(R (R Z7587 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z7639,(R u65 Z24 65)⟩,⟨Z1008,Z4804,Z1008,Z1008⟩,⟨Z1861,Z5842,Z1861,Z1861⟩,⟨Z2651,(R (R Z7136 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z205 1),Z3767,(R (R Z7796 u64 64) u128 128),(R u1 Z205 1)⟩,⟨Z1133,Z5221,Z1133,Z1133⟩,⟨Z2057,Z6332,Z2057,Z2057⟩,⟨Z2781,(R (R (R Z7256 u10 10) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z377 u16 16),Z4048,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1314 26),Z5392,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2247 43),Z6781,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,(R Z7348 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),Z4628,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1604 96),(R Z5675 u27 27),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2483 u104 104),Z6942,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u109 Z3145 109),Z7457,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R (R Z7666 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1030,Z4870,Z1030,Z1030⟩,⟨(R u109 Z1924 109),Z5860,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,(R (R (R Z7182 u10 10) u16 16) u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u14 Z262 14),Z3830,(R (R Z7848 u64 64) u128 128),(R u14 Z262 14)⟩,⟨(R u23 Z1153 23),Z5288,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6458,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2815,(R Z7283 u10 10),Z2815,Z2815⟩⟩,⟨⟨(R Z404 u104 104),Z4252,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1408,Z5412,Z1408,Z1408⟩,⟨(R u45 Z2309 45),Z6820,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2996 u90 90),(R (R Z7384 u16 16) u104 104),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1668 96),(R Z5693 u27 27),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u113 Z2516 113),Z6977,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3202,Z7502,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7695,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4891,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z5992,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z7210 u10 10),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3874,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1171 23),Z5307,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2205,(R (R Z6628 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2847,(R Z7302 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4352,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u93 Z1496 93),Z5474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z6885 u16 16),Z2329,Z2329⟩,⟨(R u107 Z3045 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z932,Z4706,Z932,Z932⟩,⟨Z1753,Z5790,Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3710,(R Z7756 u104 104),(R u12 Z161 12)⟩,⟨Z1109,Z5200,Z1109,Z1109⟩,⟨Z2022,(R (R (R Z6230 u10 10) u64 64) u128 128),Z2022,Z2022⟩,⟨Z2762,(R Z7234 u10 10),Z2762,Z2762⟩⟩,⟨⟨(R Z349 u87 87),Z4017,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u96 Z1242 96),(R Z5355 u27 27),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u107 Z2230 107),(R (R Z6748 u10 10) u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2888 u128 128),(R (R Z7326 u16 16) u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4500 u27 27),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u93 Z1517 93),Z5492,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2363 109),(R Z6917 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3099 u128 128),Z7429,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z992,Z4779,Z992,Z992⟩,⟨(R u43 Z1789 43),Z5816,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z7053 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3373,(R (R Z7596 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z7644,(R u65 Z28 65)⟩,⟨Z1018,Z4810,Z1018,Z1018⟩,⟨Z1877,Z5846,Z1877,Z1877⟩,⟨Z2659,(R Z7160 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R (R Z7814 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1139,(R Z5252 u27 27),Z1139,Z1139⟩,⟨Z2061,Z6356,Z2061,Z2061⟩,⟨Z2785,(R Z7261 u10 10),Z2785,Z2785⟩⟩,⟨⟨Z381,(R Z4206 u27 27),Z381,Z381⟩,⟨(R u26 Z1322 26),Z5396,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6793,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u26 Z2964 26),(R Z7357 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z755,Z4639,Z755,Z755⟩,⟨(R u93 Z1611 93),(R Z5681 u27 27),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2490 49),Z6947,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,(R Z7474 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R Z7675 u104 104),(R u65 Z65 65)⟩,⟨Z1034,Z4874,Z1034,Z1034⟩,⟨Z1939,Z5864,Z1939,Z1939⟩,⟨Z2676,(R (R Z7186 u10 10) u16 16),Z2676,Z2676⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨(R u23 Z1157 23),Z5294,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6492 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2821,(R Z7287 u10 10),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z4277,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5416,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4687,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z5697 u27 27),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3206 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R (R Z7711 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1097,Z4895,Z1097,Z1097⟩,⟨(R Z1991 u104 104),Z6044,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2731,(R Z7217 u10 10),Z2731,Z2731⟩⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,⟨(R u23 Z1205 23),Z5311,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2214 43),(R Z6714 u10 10),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2856,(R Z7307 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),Z4364,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1500 93),Z5478,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6902 u10 10),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3067,Z7414,Z3067,Z3067⟩⟩,⟨⟨(R Z960 u27 27),Z4712,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1768,Z5797,Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z7020,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,Z7569,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z179,Z3719,Z7764,Z179⟩,⟨Z1113,Z5205,Z1113,Z1113⟩,⟨(R Z2043 u104 104),(R Z6256 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2769,(R Z7238 u10 10),Z2769,Z2769⟩⟩,⟨⟨Z353,Z4026,Z353,Z353⟩,⟨Z1246,(R Z5359 u27 27),Z1246,Z1246⟩,⟨(R u107 Z2235 107),(R Z6755 u10 10),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4506 u27 27),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u26 Z1537 26),Z5497,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6923 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3103 u128 128),Z7434,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z996,Z4784,Z996,Z996⟩,⟨(R u107 Z1818 107),Z5824,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7058 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3395,Z7601,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3464,Z7650,(R u65 Z32 65)⟩,⟨Z1022,(R Z4841 u27 27),Z1022,Z1022⟩,⟨(R Z1886 u104 104),Z5852,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2663,(R (R Z7173 u10 10) u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R Z7833 u104 104),(R u65 Z233 65)⟩,⟨Z1144,(R Z5256 u27 27),Z1144,Z1144⟩,⟨Z2065,Z6416,Z2065,Z2065⟩,⟨(R u23 Z2796 23),(R Z7268 u10 10),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z390,Z4228,Z390,Z390⟩,⟨Z1388,Z5404,Z1388,Z1388⟩,⟨(R u107 Z2271 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2978,(R (R Z7364 u16 16) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z774,Z4648,Z774,Z774⟩,⟨(R u96 Z1653 96),(R Z5685 u27 27),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2507 113),Z6962,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3179 u64 64),Z7484,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R (R Z7681 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1038,Z4880,Z1038,Z1038⟩,⟨Z1959,Z5868,Z1959,Z1959⟩,⟨Z2680,(R Z7191 u10 10),Z2680,Z2680⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨(R u23 Z1161 23),Z5299,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2195,Z6552,Z2195,Z2195⟩,⟨(R Z2837 u87 87),(R (R (R Z7292 u10 10) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4305,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1433 12),(R Z5447 u27 27),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2317 109),Z6851,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z883,Z4697,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5701 u27 27),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z6990,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3210 u128 128),Z7526,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3679,Z7733,Z139⟩,⟨Z1101,Z4899,Z1101,Z1101⟩,⟨(R Z1995 u104 104),Z6088,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2742,(R Z7223 u10 10),Z2742,Z2742⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨Z1213,Z5320,Z1213,Z1213⟩,⟨(R u43 Z2222 43),Z6719,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2864 u64 64),(R Z7316 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4488 u27 27),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1505 93),Z5482,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2337 45),(R Z6907 u10 10),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3077 u64 64),Z7419,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4726,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1774,Z5804,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,Z7576,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3758,(R (R Z7775 u64 64) u128 128),(R Z188 u76 76)⟩,⟨Z1124,Z5213,Z1124,Z1124⟩,⟨Z2048,Z6300,Z2048,Z2048⟩,⟨Z2773,(R (R (R Z7247 u10 10) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z359,Z4037,Z359,Z359⟩,⟨(R u93 Z1292 93),Z5382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2239 107),(R Z6765 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R (R Z7337 u16 16) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),Z4592,(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z5501,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3117 45),(R (R Z7443 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1000,Z4792,Z1000,Z1000⟩,⟨Z1833,Z5828,Z1833,Z1833⟩,⟨Z2628,Z7069,Z2628,Z2628⟩,⟨Z3405,Z7614,Z3405,Z3405⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37051 ok37051)
