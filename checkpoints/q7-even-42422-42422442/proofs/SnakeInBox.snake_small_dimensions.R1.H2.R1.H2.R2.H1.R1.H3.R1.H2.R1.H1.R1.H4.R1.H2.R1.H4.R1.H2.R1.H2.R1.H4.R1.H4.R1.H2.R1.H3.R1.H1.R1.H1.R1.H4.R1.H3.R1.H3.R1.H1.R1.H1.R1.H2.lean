import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 12953264273) (lf 7600923333064909127704) (lf 12953264273) (lf 12953264273)) (node (lf 1614019) (lf 14966620196) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1071984262045827128) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (node (lf 127554691563656) (lf 13690830876) (lf 127554691563656) (lf 127554691563656)) (node (lf 15772262603) (lf 1071979320820219984) (lf 15772262603) (lf 15772262603)) (lf 128108474212521)) (node (node (lf 113810124972175) (lf 12214362166) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638579221) (lf 98967589650476) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223439) (lf 130851414065166) (lf 6510223439) (lf 6510223439)) (lf 68727329300533)) (node (node (lf 2080563219) (lf 6863008529720864587792) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559987) (lf 123157785346106) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 130853024677926) (lf 1630359) (lf 1630359)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 1004417077522071594) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 8781713142954398154832) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 1351139264859291684) (lf 7600833264370896437278) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 100344827939107644646129676) (lf 9127264264) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389501029)) (node (node (lf 1225023080250851336) (lf 1008916280780783688) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573321) (lf 129752305074196) (lf 123709085573321) (lf 123709085573321)) (lf 139104664461525)) (node (node (lf 10330573011789929414664) (lf 109960827043856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029082) (lf 8265096213702441074752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777865) (lf 129754318340146) (lf 1777865) (lf 1777865)) (lf 3440913))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 11274616860) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 15839420524) (lf 57729259986953) (lf 57729259986953)) (lf 15906709733)) (node (node (lf 42333143965709) (lf 1597468) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 8265042151815214858270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 81373255860236) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 9002947938064399990804) (lf 1744981) (lf 1744981)) (lf 135256306680024)) (node (node (lf 3959660571) (lf 954846689523630104) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898681516) (lf 9298167931624653324364) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056415) (lf 16376103028) (lf 2056415) (lf 2056415)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 1008908577555300380) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 134155384815672) (lf 128107132035269) (lf 128107132035269)) (lf 15638257831)) (node (node (lf 918828891447050372) (lf 918841537910636588) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619602099) (lf 7822239234749645635624) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858267791) (lf 134149814779916) (lf 114912858267791) (lf 114912858267791)) (lf 7315726417)) (node (node (lf 117110136283283) (lf 927820693310242832) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 9298113876334496874550) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 936838887815708708) (lf 729111) (lf 729111)) (lf 1711436585663037532)) (node (node (lf 10551960982613777399830) (lf 7822194189957278826520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864796144299327646) (lf 1044957718224109576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820701) (lf 103366038847538) (lf 6241820701) (lf 6241820701)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 105563720712336) (lf 7822320290746845429784) (lf 105563720712336) (lf 105563720712336)) (node (lf 46734412161093) (lf 122606552809508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1071961177536184382) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370117) (lf 878307490117713936) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 13825064988) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246155) (lf 76974940848136) (lf 15772246155) (lf 15772246155)) (lf 16040960235)) (node (node (lf 7600770206283894702214) (lf 12482797626) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 102266124582956) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 90169885884436) (lf 5436448841) (lf 5436448841)) (lf 16980549875)) (node (node (lf 10671562903) (lf 7084387473004291375120) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648923) (lf 7822320312737077985344) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 11408965674) (lf 5973385289) (lf 5973385289)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 927828389891653660) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 14966734898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925283)) (node (node (lf 13624254603) (lf 100066497314844) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 98966650126366) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 127552476479496) (lf 114912724082829) (lf 114912724082829)) (lf 7315497005)) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 846776247694688404) (lf 7527136372163099492404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912724066449) (lf 846774596413046804) (lf 114912724066449) (lf 114912724066449)) (lf 9298262528114529304756)) (node (node (lf 10330573028832560971784) (lf 8265069165716397735952) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115557187765) (lf 123158187999296) (lf 106115557187765) (lf 106115557187765)) (node (lf 1007709) (lf 12751192120) (lf 1007709) (lf 1007709)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 864790088797028380) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 16376389748) (lf 57729796874249) (lf 57729796874249)) (lf 16443613413)) (node (node (lf 81000834017446539126980612) (lf 878307491057238046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228210703) (lf 8265069173412979130398) (lf 4228210703) (lf 4228210703)) (node (lf 8707800064226900869260) (lf 91268860657676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 909419)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9297996782744185028662) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 97867541135396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615675)) (node (node (lf 12550660251) (lf 6198817661073102192664) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 116562057658446) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 130854635290686) (lf 1728667) (lf 1728667)) (lf 3490079))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 927847081589604380) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 116012436914256) (lf 128106595131529) (lf 128106595131529)) (lf 15503777959)) (node (node (lf 17043571204103) (lf 12080021539) (lf 17043571204103) (lf 17043571204103)) (node (lf 133603213615283) (lf 102265856147496) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 882808890453426188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 202317388120144)) (node (node (lf 117110136283269) (lf 6346391609265000529936) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 138550679928886) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777875) (lf 936852087592583204) (lf 1777875) (lf 1777875)) (lf 16980549869)) (node (node (lf 10671579279) (lf 98966247473176) (lf 10671579279) (lf 10671579279)) (node (lf 105565935550622) (lf 14966423564) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 1098981675117740082) (lf 15101305045) (lf 15101305045)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 123158188458128) (lf 7600977376260437671960) (lf 123158188458128) (lf 123158188458128)) (node (lf 117111747322053) (lf 950373881590972452) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843409) (lf 1044949475376562256) (lf 1843409) (lf 1843409))) (node (node (lf 110512261177481) (lf 13087408144) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 1135030259721961500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 81372987424776) (lf 59928820162629) (lf 59928820162629)) (lf 16846282987)) (node (node (lf 927828394254614662) (lf 927847087293972544) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987297813) (lf 8265060173910305767468) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 7674584206371291693076) (lf 5436448785) (lf 5436448785)) (lf 139104664576181)) (node (node (lf 12282159251) (lf 7379562399781945344016) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 7600977398250670227520) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 129753781469226) (lf 5973286937) (lf 5973286937)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 10603446300) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 1728700) (lf 15503794375) (lf 15503794375)) (lf 7852597349)) (node (node (lf 11476885643) (lf 112163272884252) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 7084387480700872769566) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 855758700152291336) (lf 121510062301381) (lf 121510062301381)) (lf 130307900154029)) (node (node (lf 114908697043081) (lf 1008919579315667022) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675319459988) (lf 105565196386356) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1008921229322190992) (lf 1098959680723943444) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023607)) (node (node (lf 10268876937) (lf 711652306021744664) (lf 10268876937) (lf 10268876937)) (node (lf 139100906021037) (lf 112163608428616) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007643) (lf 15972810808) (lf 1007643) (lf 1007643)) (lf 3490073))) (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981128999074) (lf 12080021532) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877768) (lf 950363986925699122) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547813)) (node (node (lf 95117487743109) (lf 1134996726899245086) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600039) (lf 116558836432926) (lf 7449600039) (lf 7449600039)) (node (lf 1695823) (lf 97865930522636) (lf 1695823) (lf 1695823)) (lf 16040935654)) (node (node (lf 46731190542357) (lf 6715299469142098378768) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 7822320307239519846454) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 114360215797796) (lf 134704470204565) (lf 134704470204565)) (lf 16846315707)) (node (node (lf 1279038238836817932) (lf 6715371531134182948888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341815) (lf 138552693194836) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956932425629850) (lf 130855037943876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 927851479636181020) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 130856850522222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047258185)) (node (node (lf 5301739535) (lf 878307492667850806) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 8265042157312772997160) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 8707718963693170966540) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 7822230218758660702340) (lf 7084306408210998558736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511056563710617616408) (lf 7600959380553625829434) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777815) (lf 9002947946860493013028) (lf 1777815) (lf 1777815)) (lf 16980484285)) (node (node (lf 105014032031887) (lf 9297978751853001097240) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926223028280) (lf 1004417075643023374) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 127555966140472) (lf 16980353237) (lf 16980353237)) (lf 3506491)))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 113259898847256) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 1098994318561935396) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1071984267280367720) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 878307490654584856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 9297915704756752678942) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 90169080578056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15772246187)) (node (node (lf 44531361898505) (lf 12886237248) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460787) (lf 116559775957036) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510223377) (lf 9932570644) (lf 6510223377) (lf 6510223377)) (lf 16980549813)) (node (node (lf 6715326495144419672198) (lf 105562780467216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 7822347334334842257472) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 11945836594) (lf 14564368537) (lf 14564368537)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 900812289282998300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 14161576004) (lf 15503777927) (lf 15503777927)) (lf 7315693605)) (node (node (lf 15944059559947) (lf 123158389325852) (lf 15944059559947) (lf 15944059559947)) (node (lf 846771849111306380) (lf 7600923336363444011038) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301325) (lf 1044938476770623496) (lf 121510062301325) (lf 121510062301325)) (lf 139104127393965)) (node (node (lf 1204243) (lf 14227767331) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 113261777895476) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 1062952876085444628) (lf 1745107) (lf 1745107)) (lf 2023657)) (node (node (lf 1269787) (lf 864774695634042904) (lf 1269787) (lf 1269787)) (node (lf 864795044787683500) (lf 138551887888456) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1810635) (lf 13960183888) (lf 1810635) (lf 1810635)) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 1135007169977434140) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 122608297689144) (lf 110514274869385) (lf 110514274869385)) (lf 7986864231)) (node (node (lf 774698310208405636) (lf 10603749406) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1360147564766478350) (lf 94569274638376) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 100949364644900102929465358) (lf 114358605185036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131407344877774)) (node (node (lf 46732801187861) (lf 810727101253779472) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 801730897383931940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347548)) (node (node (lf 10478164980977407000588) (lf 8264898033328603856920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405495) (lf 14966390792) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389402717) (lf 129757942218856) (lf 8389402717) (lf 8389402717)) (lf 3522863))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (node (lf 127554691580068) (lf 927853678659469340) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262142083443753096) (lf 1099000917376532542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638257833)) (node (node (lf 87420906365067) (lf 954870335600754742) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061900174174208146) (lf 112161460944936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 12617629710) (lf 44535523155985) (lf 44535523155985)) (lf 68727329415253)) (node (node (lf 1677910035) (lf 9297933711458680799248) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 8265069188806141919290) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 104464745218086) (lf 1827015) (lf 1827015)) (lf 2072801)) (node (node (lf 15100797081) (lf 9297996766251510611992) (lf 15100797081) (lf 15100797081)) (node (lf 12953575613) (lf 116011094409236) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 1071961172301299768) (lf 778271) (lf 778271)) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100747921) (lf 7822284261949826400280) (lf 15100747921) (lf 15100747921)) (node (lf 1630403) (lf 950357388916310052) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1071986461069115448) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 954876376337989660) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1098994321514725456) (lf 13758980235) (lf 13758980235)) (lf 15638012073)) (node (node (lf 113810124955787) (lf 13087719478) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864371) (lf 7822239236948668891180) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 103363622928398) (lf 53331750412305) (lf 53331750412305)) (lf 68727329169461)) (node (node (lf 2080563207) (lf 7822239221555506102288) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559979) (lf 138550948364346) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 1062940778772758566) (lf 2023575) (lf 2023575)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 756691601501437980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 1062972119015325738) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892547)) (node (node (lf 9597722763) (lf 107212987154460) (lf 9597722763) (lf 9597722763)) (node (lf 1351139264859291660) (lf 9297933719155262193694) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 100344827939109294114897932) (lf 12617580552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315693613)) (node (node (lf 1225023080250834952) (lf 13422362659) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702859460773) (lf 7084387492795500675124) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858284177) (lf 130851816718356) (lf 114912858284177) (lf 114912858284177)) (lf 139104664461493)) (node (node (lf 10330573028832560988180) (lf 7600977371862391160848) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150619963546) (lf 9298113881832055013440) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 130853829984306) (lf 14564270233) (lf 14564270233)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 3691323431) (lf 918828887084204060) (lf 3691323431) (lf 3691323431)) (node (lf 57729796874309) (lf 15973638254) (lf 57729796874309) (lf 57729796874309)) (lf 16443580645)) (node (node (lf 42334217707533) (lf 878300893987373086) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 109961766567966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 846758103201513484) (lf 130306960629901) (lf 130306960629901)) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 138550545711156) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 91270471270436) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 3959676955) (lf 1008889885857382424) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 114361960628286) (lf 1826971) (lf 1826971)) (lf 3408159))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 12482723868) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 116011228954686) (lf 114912455598217) (lf 114912455598217)) (lf 16040911047)) (node (node (lf 918828891648401540) (lf 1135001672419213347) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 8264961092519480180776) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 846774595876175884) (lf 113813078204559) (lf 113813078204559)) (lf 202317522370664)) (node (node (lf 99516071190661) (lf 1008885487810871312) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 116560447045686) (lf 35737953558553) (lf 35737953558553)) (node (lf 778263) (lf 1062939679261130788) (lf 778263) (lf 778263)) (lf 16980599029)) (node (node (lf 10551960982613777399822) (lf 8264916047727113371672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565935583414) (lf 1004392886252634124) (lf 105565935583414) (lf 105565935583414)) (node (lf 8389369933) (lf 1098976173398360114) (lf 8389369933) (lf 8389369933)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 123155906756752) (lf 8265042148516679974936) (lf 123155906756752) (lf 123155906756752)) (node (lf 97926681079912863791333380) (lf 116011094540324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1098982775300456510) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261111941) (lf 9663963152) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167022219) (lf 1008922871206674460) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634004080183119200394) (lf 7010393326728413020168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603)) (node (node (lf 927820697673220230) (lf 13087752250) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 6567779561946705330196) (lf 44535388905489) (lf 44535388905489)) (lf 16443662549)) (node (node (lf 10268893319) (lf 7379535378184181071888) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393267) (lf 8265042170506912530496) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 12617859114) (lf 5973385241) (lf 5973385241)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 954849988058529820) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 1728568) (lf 1630279) (lf 1630279)) (lf 1990851)) (node (node (lf 10403045515) (lf 107214597963804) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 7084369466302363254814) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 129751499767816) (lf 130305886871749) (lf 130305886871749)) (lf 68726792233005)) (node (node (lf 114908697059465) (lf 1135019269370642508) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319574692) (lf 7600923348458071916596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709085556881) (lf 9002812830075578630164) (lf 123709085556881) (lf 123709085556881)) (lf 1684411689229664310)) (node (node (lf 10268893333) (lf 116557896908816) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187757) (lf 138551351017536) (lf 106115557187757) (lf 106115557187757)) (node (lf 761883) (lf 13959299128) (lf 761883) (lf 761883)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 127004935774343) (lf 954862082686615580) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 116010422566962) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676933)) (node (node (lf 95117487743115) (lf 918841536971112478) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600043) (lf 113260301500446) (lf 7449600043) (lf 7449600043)) (node (lf 8707854109071898132620) (lf 93467883945996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909415)) (node (node (lf 29139004465171) (lf 16912769148) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 11006312484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16980599027)) (node (node (lf 12550627475) (lf 7526983234382605828120) (lf 12550627475) (lf 12550627475)) (node (lf 4362592311) (lf 123159127523406) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 134153170223166) (lf 2056395) (lf 2056395)) (lf 3522847))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 954868679756480540) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 127557510332520) (lf 128107668971721) (lf 128107668971721)) (lf 9076870068535266164902)) (node (node (lf 43431850270727) (lf 12080930868) (lf 43431850270727) (lf 43431850270727)) (node (lf 133602810945683) (lf 7379562412976084877352) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 1062952875548573708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1990771)) (node (node (lf 810731505810817156) (lf 6862900443329807499280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638497305) (lf 7822284280641524072506) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827033) (lf 1044938478649671716) (lf 1827033) (lf 1827033)) (lf 16980549853)) (node (node (lf 12819095707) (lf 7084369463003828371480) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1062972117002059788) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 8781505960878864318514) (lf 15101305037) (lf 15101305037)) (lf 3309881)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 9298077831044803428376) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 1004417077119418404) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1062963873886077008) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 89620398440472) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633913990596238000266) (lf 15033171996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 7231790284410349322248) (lf 44535388872717) (lf 44535388872717)) (lf 16040943819)) (node (node (lf 1187857) (lf 954870336271843392) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741415444) (lf 112161729380396) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510223433) (lf 9002749779680795328532) (lf 6510223433) (lf 6510223433)) (lf 134706483601589)) (node (node (lf 10671546503) (lf 7527136352371890192400) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610995) (lf 8265060184905422045248) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 134151828045866) (lf 15101272277) (lf 15101272277)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 810740295393411100) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 1827004) (lf 13490512007) (lf 13490512007)) (lf 7047258181)) (node (node (lf 13624500363) (lf 113260637044764) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884133) (lf 9297996769550045495326) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 936823494652919816) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605)) (node (node (lf 14026940557) (lf 13825064995) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 855787293226024980) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577880247)) (node (node (lf 14563877013) (lf 756688302966538264) (lf 14563877013) (lf 14563877013)) (node (lf 106115557138605) (lf 8265069196502723313736) (lf 106115557138605) (lf 106115557138605)) (node (lf 104576584825608356753915930) (lf 16375513144) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 1035920284480454790) (lf 837769590141796380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 1098994319501459506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15369543845)) (node (node (lf 112709673787525) (lf 1135014319085289502) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449403407) (lf 9298167906335885885470) (lf 7449403407) (lf 7449403407)) (node (lf 61028331806735) (lf 9395699724) (lf 61028331806735) (lf 61028331806735)) (lf 131407344877774)) (node (node (lf 46732801155093) (lf 7084234350616960499728) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 109963377180726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002018649834406084) (lf 127554355527716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846250171)) (node (node (lf 10478164980977407000588) (lf 7084306412609045069848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576148511) (lf 138553498501216) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 127557308317776) (lf 1810525) (lf 1810525)) (lf 3457325))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 1008916274136809500) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 134154580099188) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047028777)) (node (node (lf 2080497675) (lf 900827140072210486) (lf 2080497675) (lf 2080497675)) (node (lf 6863008549520194945170) (lf 109962437656616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 8781587004781436207116) (lf 44535523156041) (lf 44535523156041)) (lf 16846315699)) (node (node (lf 954862087049461892) (lf 7527028265980833103888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511025036863824265240) (lf 8265042167208377647162) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728711) (lf 93469628776486) (lf 1728711) (lf 1728711)) (lf 16980353213)) (node (node (lf 8191210140077751713934) (lf 100065759117336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 21475369022) (lf 1062972117136277518) (lf 21475369022) (lf 21475369022)) (node (lf 16980353229) (lf 130854501072952) (lf 16980353229) (lf 16980353229)) (lf 3522875)))) (node (node (node (node (lf 1597579) (lf 3539277) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 8265096191712208519192) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1099000915631702052) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1071986466303623276) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 10200834072) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 92369580261406) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 846766899026231304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610)) (node (node (lf 44531361882121) (lf 12885450816) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 123156845821996) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 12617678868) (lf 114912858317001) (lf 114912858317001)) (lf 16443547861)) (node (node (lf 1253401) (lf 7527172381168909221904) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 8265069192104676802624) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 12617924658) (lf 15101272265) (lf 15101272265)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 954855485616750620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 14161674320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7852564549)) (node (node (lf 42333143932939) (lf 138549404860444) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 7822284265248361283614) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 7674701293364533772296) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598604)) (node (node (lf 3422724115) (lf 14228414548) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930775) (lf 8265096207105371308084) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728707) (lf 1098981673104474132) (lf 1728707) (lf 1728707)) (lf 2007273)) (node (node (lf 2080612379) (lf 900803493189877784) (lf 2080612379) (lf 2080612379)) (node (lf 1135012671898730676) (lf 8265069198701746569292) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 2056413) (lf 15570796648) (lf 2056413) (lf 2056413)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 12214255644) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 122609505796152) (lf 128107132035271) (lf 128107132035271)) (lf 16040927463)) (node (node (lf 918813498284261508) (lf 13087522846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 127552744914956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449976937)) (node (node (lf 83418980840614172431630340) (lf 837748699420655632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 7822347328837284118582) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 846774597486788644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065756268)) (node (node (lf 1279072873654419468) (lf 9297915701458217795608) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691405471) (lf 122604673761288) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321693) (lf 130857453863016) (lf 6510321693) (lf 6510321693)) (lf 3277107))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044928033423917192) (lf 954875276826345500) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 950373883738456132) (lf 1663051) (lf 1663051)) (lf 128108608430249)) (node (node (lf 113809185431691) (lf 1008913531129298998) (lf 113809185431691) (lf 113809185431691)) (node (lf 8929061901273685835922) (lf 116559507521576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 104463134605326) (lf 53331750412361) (lf 53331750412361)) (lf 68727329415221)) (node (node (lf 2080579607) (lf 94567664025616) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 113262180548666) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 114360350015526) (lf 2023647) (lf 2023647)) (lf 2072769)) (node (node (lf 12953313425) (lf 102264782405656) (lf 12953313425) (lf 12953313425)) (node (lf 1581247) (lf 950373880517230612) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 1062963868517138488) (lf 1843423) (lf 1843423)) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 15101075609) (lf 105563317338136) (lf 15101075609) (lf 15101075609)) (node (lf 1663171) (lf 1004400584444756004) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 936853188714823742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 107212047613968) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959791659) (lf 1008919572671741980) (lf 3959791659) (lf 3959791659)) (node (lf 15772278987) (lf 1071986468652433516) (lf 15772278987) (lf 15772278987)) (lf 1049465172316979368)) (node (node (lf 113810124955783) (lf 12482723875) (lf 113810124955783) (lf 113810124955783)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 7674701296663068655630) (lf 5436465169) (lf 5436465169)) (lf 13724936101522781667380)) (node (node (lf 3691241495) (lf 9297978747454954586128) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559963) (lf 7527172407557188288576) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002143725928598) (lf 8781505954281794551846) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 900806791724777500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1099000916034355242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1990891)) (node (node (lf 10403029131) (lf 107213658325020) (lf 10403029131) (lf 10403029131)) (node (lf 1351139264859242508) (lf 94568603549726) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 114912724082885) (lf 104462731952136) (lf 114912724082885) (lf 114912724082885)) (lf 8389501005)) (node (node (lf 79724190736521) (lf 13423108168) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 102266661453876) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085573265) (lf 134150351650836) (lf 123709085573265) (lf 123709085573265)) (lf 139104664330421)) (node (node (lf 84628054252196339615170568) (lf 8265060158517142978576) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224218816401005428890) (lf 116561118134336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777817) (lf 134152364916786) (lf 1777817) (lf 1777817)) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 3691307015) (lf 11543085084) (lf 3691307015) (lf 3691307015)) (node (lf 44535120437257) (lf 15973736558) (lf 44535120437257) (lf 44535120437257)) (lf 15638241477)) (node (node (lf 42333143932933) (lf 819744752982736926) (lf 42333143932933) (lf 42333143932933)) (node (lf 2886000655) (lf 8265060166213724373022) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898132676) (lf 90169349013516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413527748780)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 7084387493895012302902) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 93469494558756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615731)) (node (node (lf 10671579283) (lf 1134990677302804504) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 138552156323916) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 127556100358206) (lf 1728715) (lf 1728715)) (lf 3440927))) (node (node (node (lf 22541666164743) (lf 3539313) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 900825483422728220) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 116011631607876) (lf 128107668906181) (lf 128107668906181)) (lf 16040911015)) (node (node (lf 1171471) (lf 1135014320024813612) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 9297978760649094119464) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 103363488710668) (lf 131405532684431) (lf 131405532684431)) (lf 202317522370640)) (node (node (lf 117108257235077) (lf 1134986279256293392) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 9298167919530025418806) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 1098968476816965668) (lf 581655) (lf 581655)) (lf 16980599021)) (node (node (lf 10551960982613777367054) (lf 94568200896536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 1004396184787566604) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241755165) (lf 855787295239290930) (lf 6241755165) (lf 6241755165)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 123158188507288) (lf 9298059816646293913624) (lf 123158188507288) (lf 123158188507288)) (node (lf 97926681115941660810297348) (lf 950363985986175012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 936856487249707076) (lf 1843421) (lf 1843421))) (node (node (lf 92919001391241) (lf 10939924496) (lf 92919001391241) (lf 92919001391241)) (node (lf 837764100167843978) (lf 1135023662652096540) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (lf 15906726091)) (node (node (lf 927828394321764490) (lf 900827140743299136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325255864357) (lf 9298059827641410191404) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 738671706507608084) (lf 6510223437) (lf 6510223437)) (lf 16443662517)) (node (node (lf 12282175639) (lf 8264979093723850162192) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 9298059838636526469184) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288969) (lf 107763548586026) (lf 6510288969) (lf 6510288969)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 1008893184392282140) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 1826872) (lf 5302198343) (lf 5302198343)) (lf 1990819)) (node (node (lf 11476787339) (lf 107215269134364) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 7822239229252087496734) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 130851011411976) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639757)) (node (node (lf 14026940559) (lf 13691543628) (lf 14026940559) (lf 14026940559)) (node (lf 1098981675319574676) (lf 7822284277342989189172) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709085524113) (lf 103364025581588) (lf 123709085524113) (lf 123709085524113)) (lf 2023667)) (node (node (lf 84122774184073) (lf 123154966773776) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399665325) (lf 7600977402648716738632) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007691) (lf 15570108472) (lf 1007691) (lf 1007691)) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 1008905279020367900) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 122607492333618) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676901)) (node (node (lf 112709673787531) (lf 954870333990141982) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449436175) (lf 8265096195010743402526) (lf 7449436175) (lf 7449436175)) (node (lf 8707854107422429315212) (lf 765688906225369100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909391)) (node (node (lf 15944596496389) (lf 16913031292) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 12617809956) (lf 121510330671253) (lf 121510330671253)) (lf 16980599019)) (node (node (lf 12550627467) (lf 7822131139562495524888) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 138552290541646) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 114362363281476) (lf 1663131) (lf 1663131)) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 3277175) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999369) (lf 1008911876090232860) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 127558315638888) (lf 128107668906121) (lf 128107668906121)) (lf 1908841)) (node (node (lf 2080514063) (lf 12080144436) (lf 2080514063) (lf 2080514063)) (node (lf 102816619585683) (lf 8265006128515753967656) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 1098981672567603212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 954846693886673028) (lf 7084261372214724771856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 8265006138411358617658) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 1071960076413943844) (lf 1777863) (lf 1777863)) (lf 16980549821)) (node (node (lf 10671546511) (lf 7822239225953552613400) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028280) (lf 14161133582) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980386013) (lf 104466221613112) (lf 16980386013) (lf 16980386013)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 112160387203096) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 1044957720103157796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1071971073140834384) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 107212584484888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578863022218) (lf 16912449564) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162573) (lf 7674512142180183867400) (lf 59928820162573) (lf 59928820162573)) (lf 16040943787)) (node (node (lf 9346855575561) (lf 1008913531800387648) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 113261241024556) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750363153) (lf 93468420816916) (lf 53331750363153) (lf 53331750363153)) (lf 16980549861)) (node (node (lf 12282224791) (lf 7600923328666862616592) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 9298077853035035983936) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 1062942977796014122) (lf 14564368585) (lf 14564368585)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 819747494782369820) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 14161526846) (lf 15503843527) (lf 15503843527)) (lf 7852630117)) (node (node (lf 7453250302387237781643) (lf 116559171977244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 102265185058846) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 882808890184990728) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590573)) (node (node (lf 14026940553) (lf 13826023502) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930803) (lf 112162266251316) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229187940496) (lf 882808890990297108) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577781943)) (node (node (lf 14563877001) (lf 810731499300290584) (lf 14563877001) (lf 14563877001)) (node (lf 139101174472885) (lf 116561655005256) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827037) (lf 12752224318) (lf 1827037) (lf 1827037)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 864791188308672540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 1099000916571226162) (lf 114912455614661) (lf 114912455614661)) (lf 1892455)) (node (node (lf 112711552868493) (lf 10603487262) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600015) (lf 123155906297886) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465414) (lf 12617613324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040935630)) (node (node (lf 29139004465157) (lf 83572547584016) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986125593821334) (lf 7822338321638029361206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8117540287063797563540) (lf 129753378816036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135045111048913082)) (node (node (lf 1279072873654468628) (lf 7379454317788934766616) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4228341791) (lf 1004392885984198664) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 129756331606096) (lf 6510321749) (lf 6510321749)) (lf 3359023))) (node (node (node (lf 79791760605869320014209030) (lf 3375485) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 1135017065582231580) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 1071979319612260414) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282128667113555558440)) (node (node (lf 2080497671) (lf 954863182198259747) (lf 2080497671) (lf 2080497671)) (node (lf 8929061901273753084066) (lf 8265060171711282511912) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 91268994875406) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 954862087250813060) (lf 8264898028930557345808) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511056563710617518104) (lf 109963645616186) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023635) (lf 11140530214) (lf 2023635) (lf 2023635)) (lf 139104664527037)) (node (node (lf 10671562897) (lf 7084387477402337886232) (lf 10671562897) (lf 10671562897)) (node (lf 175926223028280) (lf 14161182740) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 134153036005432) (lf 794719) (lf 794719)) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 14966636582) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 7674728344649111994430) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 10939990040) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 6641602572536254922782) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827885064449117683724) (lf 91268592222216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941613)) (node (node (lf 1224988445433233416) (lf 13087801408) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573325) (lf 114359142055956) (lf 123709085573325) (lf 123709085573325)) (lf 16443547829)) (node (node (lf 31337759285257) (lf 7600959357463881646096) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 9298086860234290741312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843417) (lf 104465550524466) (lf 1843417) (lf 1843417)) (lf 3375377))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 1008898681950502940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 15570985064) (lf 1646665) (lf 1646665)) (lf 7852564517)) (node (node (lf 15944059559941) (lf 138551552344092) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 105563719991326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 78074720927756) (lf 130306960629957) (lf 130306960629957)) (lf 1135037413930598572)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 65425170178103) (lf 116560312827956) (lf 65425170178103) (lf 65425170178103)) (node (lf 1990867) (lf 8707800032884510294036) (lf 1990867) (lf 1990867)) (lf 2007257)) (node (node (lf 1946378259) (lf 918817891967795224) (lf 1946378259) (lf 1946378259)) (node (lf 1135012671898730668) (lf 113263388508236) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1810587) (lf 15839232108) (lf 1810587) (lf 1810587)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 864793387331960860) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 127558314950712) (lf 114912455614601) (lf 114912455614601)) (lf 16577798375)) (node (node (lf 7527046280383705464964) (lf 878307491728326696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 32439284441139) (lf 7084369471799921393704) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 129751768203276) (lf 114912858300615) (lf 114912858300615)) (lf 7449976913)) (node (node (lf 99516071190675) (lf 864770297587531792) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 113261912113206) (lf 31339772813353) (lf 31339772813353)) (node (lf 729159) (lf 9002812838871671652388) (lf 729159) (lf 729159)) (lf 1711436586065756252)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 116011094310920) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 130857722298476) (lf 6241820749) (lf 6241820749)) (lf 3309875))) (node (node (node (lf 92919001325703) (lf 3473789) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 1008918473160097820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 1062972121565462608) (lf 5302231115) (lf 5302231115)) (lf 15638241481)) (node (node (lf 87420906365063) (lf 12214255651) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 114358739402766) (lf 5436465225) (lf 5436465225)) (lf 64329148440629)) (node (node (lf 1677910023) (lf 7084360451406527102992) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957843482) (lf 116560715481146) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 127554489745446) (lf 1826967) (lf 1826967)) (lf 1843393)) (node (node (lf 15100797073) (lf 7379562404179991855128) (lf 15100797073) (lf 15100797073)) (node (lf 1581245) (lf 1004396186398179364) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 1071971067906097208) (lf 1827023) (lf 1827023)) (lf 3473729))))) (node (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 15101075601) (lf 7600959361861928157208) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 116009483042852) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1044939579771912254) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325701) (lf 878301992559493136) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 1135020364117164060) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 1099008066416705644) (lf 13893197963) (lf 13893197963)) (lf 7315742795)) (node (node (lf 711647915559436422) (lf 12483584058) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412517) (lf 9297996777246626889772) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 8781505941087655018510) (lf 53331750395977) (lf 53331750395977)) (lf 13724936101521842143284)) (node (node (lf 10268893331) (lf 100065222246416) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 7600959383852160712768) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 97867943788586) (lf 6510288981) (lf 6510288981)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 918821190502694940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 14161428530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925315)) (node (node (lf 11476770955) (lf 107214463729692) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 8264952079822667284510) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 114358336749576) (lf 130306155323595) (lf 130306155323595)) (lf 8389500973)) (node (node (lf 9731956877) (lf 13422362691) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 7379562419573154644020) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 801722101290909716) (lf 123709085556937) (lf 123709085556937)) (lf 134705544077493)) (node (node (lf 10330573028832560988168) (lf 112159850332176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227823600260169882) (lf 9298167925027583557696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 1540152) (lf 761931) (lf 761931)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 819754091852234780) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 16376291444) (lf 57729259970569) (lf 57729259970569)) (lf 15638241445)) (node (node (lf 42334217805837) (lf 878301993499017246) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449436199) (lf 112160789856286) (lf 7449436199) (lf 7449436199)) (node (lf 8117504253868195217548) (lf 738667308461096972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322675) (lf 7822257256844736544822) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 765702100364902436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615723)) (node (node (lf 10671579275) (lf 10200776728) (lf 10671579275) (lf 10671579275)) (node (lf 4362592315) (lf 8265096221399022469198) (lf 4362592315) (lf 4362592315)) (node (lf 2056403) (lf 129755123646526) (lf 2056403) (lf 2056403)) (lf 3473695))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833158153) (lf 918839882200645660) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 122608701374532) (lf 119310502109321) (lf 119310502109321)) (lf 16577781927)) (node (node (lf 17043571204107) (lf 878307492533633076) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816485367955) (lf 100066832859176) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 1062926485121597452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 202317522337872)) (node (node (lf 117110136316053) (lf 9663905808) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 123157516910646) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038938879508502) (lf 855787294299766820) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980598973)) (node (node (lf 10671579287) (lf 7379508360984463310872) (lf 10671579287) (lf 10671579287)) (node (lf 105565935583390) (lf 14161117196) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389369885) (lf 1071960077353467954) (lf 8389369885) (lf 8389369885)) (lf 3211577)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 123158188507280) (lf 109961363914776) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681115943859833552900) (lf 1004407181514620964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843417) (lf 1044942878306795588) (lf 1843417) (lf 1843417))) (node (node (lf 110511187435657) (lf 9664225296) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578930204834) (lf 14227767324) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 42336231399437) (lf 7010402333927667777544) (lf 42336231399437) (lf 42336231399437)) (lf 15906726059)) (node (node (lf 927828394321764486) (lf 918841539252813888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64325255864341) (lf 109962706092076) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 846766899831537684) (lf 53331750395921) (lf 53331750395921)) (lf 139104664576213)) (node (node (lf 10671546515) (lf 102264245534736) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 109964048269376) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 127554758180906) (lf 6510288921) (lf 6510288921)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 1134993975837704220) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893181639) (lf 1540179) (lf 13893181639) (lf 13893181639)) (lf 8929278100447367282850)) (node (node (lf 13624270987) (lf 109964249595932) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 100066161770526) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 103363220275208) (lf 130305886871693) (lf 130305886871693)) (lf 139104127639725)) (node (node (lf 9731940489) (lf 13691805772) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 8265006135112823734324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322191048) (lf 936830091722686484) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023655)) (node (node (lf 10268893321) (lf 138548129792016) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021045) (lf 8265060189303468556360) (lf 139100906021045) (lf 139100906021045)) (node (lf 614427) (lf 15838576696) (lf 614427) (lf 614427)) (lf 3473689))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 819747502366670982) (lf 1135006070465789980) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754491495030974873608) (lf 116011094655026) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16443547845)) (node (node (lf 112711552835723) (lf 1008913529518686238) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228177935) (lf 9298113863140357341214) (lf 4228177935) (lf 4228177935)) (node (lf 8707854109071898083468) (lf 7231889365801174908940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407344877774)) (node (node (lf 29139004497941) (lf 684626310076760080) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 105565330604086) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007206549) (lf 104464611000356) (lf 134705007206549) (lf 134705007206549)) (lf 16980598971)) (node (node (lf 837756402512576650) (lf 86871619387416) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592287) (lf 123159530176596) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 129755526299716) (lf 2056347) (lf 2056347)) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 12885426204) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 130856045215854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047274569)) (node (node (lf 43432789811215) (lf 13087703092) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213631667) (lf 105564391079976) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 7674701295563557027852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 86871082516496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11511056563710617616424) (lf 105565599039546) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2023641) (lf 1098981674178215972) (lf 2023641) (lf 2023641)) (lf 16980484317)) (node (node (lf 12819095695) (lf 8264961083723387158552) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028280) (lf 14966439950) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 114361826410552) (lf 14832804045) (lf 14832804045)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 7822347312344609701912) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 1062972118612672548) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1062977068025610344) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 878288798956634136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 8559955857719852957704) (lf 59928551661581) (lf 59928551661581)) (lf 16846250155)) (node (node (lf 44531361898509) (lf 12885426211) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996995733) (lf 8265096202707324796972) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436416017) (lf 97866467393556) (lf 5436416017) (lf 5436416017)) (lf 16980549845)) (node (node (lf 12282159239) (lf 8265006115321614434320) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610987) (lf 112163071557696) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777877) (lf 936852087995236394) (lf 1777877) (lf 1777877)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 864783491727163420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165191) (lf 14966833214) (lf 13893165191) (lf 13893165191)) (lf 7315693637)) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 7527136360068471586846) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 936852085713534984) (lf 130306960662733) (lf 130306960662733)) (lf 130307497500845)) (node (node (lf 936828446616682632) (lf 1008922877850550356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 7822347327737772490804) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 936852086518841364) (lf 696403) (lf 696403)) (lf 2023669)) (node (node (lf 972861642219094152) (lf 819738698689249304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139100905971885) (lf 123158724870216) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810643) (lf 13154877508) (lf 1810643) (lf 1810643)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 918834384642424860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 14161510456) (lf 128106595147973) (lf 128106595147973)) (lf 7449944167)) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 1360121175145234446) (lf 138549069316126) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 100948774286038799349235726) (lf 107761535320076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040902862)) (node (node (lf 46731190509573) (lf 756683904920027152) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220062870) (lf 9298077847537477845046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406036) (lf 134151425392676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 1279072873654468620) (lf 7600815246673852039192) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228309023) (lf 14161084424) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 130855843250256) (lf 6510321741) (lf 6510321741)) (lf 3457327))) (node (node (node (lf 79791760605869320014209028) (lf 3391869) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92919873962120) (lf 13422362652) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262142083443769480) (lf 1098994320306765886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638257865)) (node (node (lf 5301854223) (lf 954863182198366262) (lf 5301854223) (lf 5301854223)) (node (lf 8929043885775664726162) (lf 9298077839840896450600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 9529917454) (lf 5436465229) (lf 5436465229)) (lf 2007157)) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 12617826342) (lf 1728663) (lf 1728663)) (lf 9335178535360133824700)) (node (node (lf 12953313433) (lf 8264979098121896673304) (lf 12953313433) (lf 12953313433)) (node (lf 21475369016) (lf 14966489108) (lf 21475369016) (lf 21475369016)) (node (lf 778319) (lf 936853181466918968) (lf 778319) (lf 778319)) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 14966669354) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 8707800055974254477374) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 10201096216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 6862963501421172195358) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 93467615510536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501035)) (node (node (lf 1225023080250851340) (lf 954873085252239432) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322573461) (lf 7822239241346715402292) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858316945) (lf 127553281785876) (lf 114912858316945) (lf 114912858316945)) (lf 16443416757)) (node (node (lf 10330428896601853558792) (lf 8265042144118633463824) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 113262583201856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 127555295051826) (lf 15101272217) (lf 15101272217)) (lf 3408145))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1134999473395925020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 15571083368) (lf 40136939708425) (lf 40136939708425)) (lf 6778560549)) (node (node (lf 24740957921293) (lf 1335324) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 7600959365160463040542) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 7010402336126691033100) (lf 121509793800333) (lf 121509793800333)) (lf 1067481769849749676)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 9298167918430513791028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 8781587009179482718228) (lf 1728659) (lf 1728659)) (lf 1908953)) (node (node (lf 1946378251) (lf 927825091356753944) (lf 1946378251) (lf 1946378251)) (node (lf 1135011022429913260) (lf 116561923440716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1827019) (lf 15973449838) (lf 1827019) (lf 1827019)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 918836583665713180) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 134154579509304) (lf 128106595147913) (lf 128106595147913)) (lf 15638257863)) (node (node (lf 918828891648401546) (lf 13087604776) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92484965266054652776169490) (lf 7527091329569755938856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967751) (lf 130851279847436) (lf 131405666967751) (lf 131405666967751)) (lf 7449944145)) (node (node (lf 117108257235091) (lf 918813493921284112) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 8265096208204882935862) (lf 31339772813337) (lf 31339772813337)) (node (lf 974937) (lf 103365099323428) (lf 974937) (lf 974937)) (lf 1711436586065690716)) (node (node (lf 10551960965571011592206) (lf 7600833261072361553944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911309471) (lf 122608164077576) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 134156257230956) (lf 8389369941) (lf 8389369941)) (lf 3391797))) (node (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (node (lf 127554691580040) (lf 1135019264605519900) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893214411) (lf 1071972723750453328) (lf 13893214411) (lf 13893214411)) (lf 15638241449)) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 138549740404776) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 129751902421006) (lf 44535523123217) (lf 44535523123217)) (lf 68727329300565)) (node (node (lf 3691192343) (lf 98965710602256) (lf 3691192343) (lf 3691192343)) (node (lf 11585104749883086422042) (lf 9298167921729048674362) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023623) (lf 129753513033766) (lf 2023623) (lf 2023623)) (lf 16913268928)) (node (node (lf 15101075615) (lf 7527136356769936703512) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 14161313828) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1098992666072973368) (lf 1826975) (lf 1826975)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p37935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc1a94fcb8be21dda7aac47f0ba121261e383519eaa21221a7c34f0b060d427e4c7bd109621fa7e3c17b1e6d3f162dd85bd07413f0e23f85349f8316647c547e191061f8241ac883106a159a2abc5990aad20064018800904721844114fbf80d6069a7dec3cb07e13eee0a881a29c5f0f5c7174fb9878a0fc27dbc2dd1c813ed60b385568c07163428986029f6704047274fb18a7a17427d7c6610d093eb671380209f57053c0ea4fa98aca06827d3c06b03413e9632382389f47163428a86049f4317c42ab4f4b8bb63d2a7b4c7f70ffe220c42587c110923da40f04f9f8b3a3bce29c8ef28f973d2c0bd884d03c2200c3e547e390de1f8a7cec5db0b1e3d2c0d18f9b908a3e6643787ac9f2f1cbc396862e9f2b21e443b875e9f271fdc3ff888310961f0442481e10b56181a78dcf1b03c13d767ae87c09f2300ec0b5801701c13a5629c8e948f931f247aacf5507e53e3e1668dbe9f1b04042744f8b8a7217bc2ab4d699bde0c2c6b44f898a72155a7c3c4110aa53e161e183f29f07147c23f84c69f031ffc79381e29eff190435e4f7d8a72154a7bdc84b10913c063448f009ef305041794f77838207527bac1d51ee73c8c3d54f71837605ec78a81e09c87390c0d14f6f82f63d127b6c3c707e5027e2198584813b0274002809e9ed717e407681e49ed315843034f678e1a1c743174f6582a23cce29b8f329ec70b841ce4f618e921d727afc2e107410cfe1af833e9ebb220c4204f378b1614dc79b4f5b9c623d661f88f5790923d5642587fe9e9b17547a64f53831a3d3a7a8c731032a3d3e17083529e9b054c79d4f4b8b1e181a3f7c1c30e9217e40c282dd07a60dec3f788790f8607827a4c42f08ed3d1e43c88769e8b17e41e481c303c13d0e43d882d0a913d064218e309e7f20c4425887f0eb920ae229880d905621e44064f3d9ca638c2416c86f10593cee29b85870a923ce67308e309e6f15240d18f35905621e43d54f338a923cc6416886f0f720752797c75d0c0e394e72988769e5b14e438d8e650c5d3cae37b875c9e531c2438a862e9e4f212c3e44f259caa0752791c8790f6d3c8628c8f1f80c2048278ec3cd1c663c6e1f88f198f82220c3fb4f17837638cc78ac1d51e271f0444187b49e230734244c4890ba1089601882249e1f17bc20885549e1b029c3624f0b8d2a1b4276bc2190cd23b5a76ac72f1da93c263128629028a0be2783c6290c3e01441294f05807603823d8c84b0f613c0e05380d89e03190435f42ad8436029c15682929dff1a3c05382af05253b3e3308ece81c702c42e840df81be001c0714efd8b421612267c6650d2a133c12b4efb8d1e0a3a77ac21d1de93be633286d09def01542c24ef582820c7c7464ef38bd2155a778c7311ddf168434187409ddb02b41484eeb8ba2389c25680e0901320fc4044ee981c23b9e25784c30ba13b9621884769dc70504770c03b02d53b7e2198020881b0ffc2a1840c9dbb16542c24edb808615440b94ed988ca1a1276bc05d04a93b5633485849ccf010c7334ed38d121af2768c1cd03960082767c05704ad3b3631286d08f031e040014ecb80ae0a4430f82569d93072c1d04ec78d2a3b1632d86d08f071e0c0014ec38c9a1af2760c6970ba110a620084c108513afe1ff863b0a86103a75ec21700820c8411f4ebb8b2a155a75cc4bd095617423c9c7930f653ade2e584ca9d6b1ce42c24eb3880210a2758c05d0b09219e32d8684900f201c42c88669d5f015c1294ead89ca161242ac217008a194c11e478f8c261e3c42a4eab88060164272866308753aa635d8ea78d161a342e84ea58d121b42751c62f0042093431780210e6a3a860cb83569d3f005c14382f89d3b085c32886ef047e002417b4e91842e3a6c11d86150c2e3a4274dc005000e094c30f82908fb71a3c148413b82760b7a3c4c7890fb53a6620080450ca6109274bc401008a194c2134e958b2e1562749c68f0d7d3a4612984cf801e0a42264c4cf0b721322747c48309953a3637782f89d17085c022865304753a2634c80b305251b1634a82908d831b0430b86c49d0f1e74087c8830f810436086800f021d3a1605985d09d0702ac740c0af0ba139fe056868f052939f634486d8902321844084e7b8bf614e42c985849cf317ec28e847f09d1392e2fe8e4a88cb119422b85849cef1a543694e758d2e0a42739cdad0dc236ba738ce650d9d39be1d28e6d8ea61d443174e6b9c7a07cc734c1c7004111e6218843304ad11ce23c856d08e5399e20085510c9e10a2732c6930d221742731c5a3036d39864218e5f90f220aa72ec1c70169396e2f0854703a63966416886f0f71395e2ed81d30c0a39563db8e5390f2210a412c48709dd1e463c888249ca3059c0db4e4f8bfa10bc23f851b09d139362fd85211c9710bc2764e49885e17ec29084e89c8f1d3c3bb4e45993a32841318ca88daf1a5414a46d58dae187c36a4e438f82220c3d44e4183820dea71fc6990ba10e7e1c680b105250e761cf85cf073938f60c781c503e538ee35686b30c5d38e628880c1023d38ce2fc81bb1c6538de35786b50c5d38d61ad83c505ba0cfa719c3cd1c5d385e36f86dd1c2d38c62fa85870baa181a717c18503c138b62eb850f093538ae2fa85190b1e182a714c58f0c05389e05280a90ba138963148617008208fa711c14105ed) (ReplayFast.packedGroup 6 0x426643d875ca12f01840d050958cda1d02849c2e3028d42463278424a11f11fc273508d88fa135a845c5af09ad42263028e610a91421e0c78146a10b0f0c0f950838f1620e2220c4411069420636d84d4a0ff179c7b0507d9e6a0682750c2471d4141ee0228653047d41e623e84d4a0ef0c6c1388354a0eb3c8c429505b8bb6416a839c2e1069d41c6048905f8d06417c23b506f8c021dfa836cf7d1f1205a4212506b893216b43af50699efa419e02184249f573eac064506588fe13a2831c5a10d06418623a905f8afe1d02828c4a70ba1401e34184729f571e143cd4fa38e621d023cac0730f061e527cec42f08dd3e4e026805309d138a61b28e289ee300d401c85549ed3065c7b2c0530b093cee20d8f7c9e5b05242ac4efb8d3a1d7a765c6f70d3a1d6274fc19100413a6e3858f2c9cd717dc8284e5b8d121afa72bc5e1200d220e2fa8f9c90f317d47c948738bf23dc2438c5e11ec921b62fa8f6890d717fc73548618a6e396a42cc5f51cad215e2ea8f3a90a7179c7d548518bea3e8a112c63f0449213e10d8eca9097086c77d44cf8436133a10ac0191d3d04ee10a813a907b086c74d48038b3239420f1c5f903c5182e2fa860a85bf085416f440b87fe102a207c3ff081d135e2fb84d68a9314dc2a445458a6e15122a5c5370a9518262fa860883bf17e40ef41e58bf2079226dc5f709b513562fb84d489b317dc26c42278426089a111c21304451fce40187f28f7b212c3de478590d61e123c1c8730f051f3643987cc902f218440b47d390c21f4a3d1c8610f451e3643c878c902b21e440a47df90f21f7a41bc883106d1fb644187ec8fab220c3ea47f58fea215a405c7f510151cae42c872a8fd321643f447a790b21e9a41dc87110751e0643887808e5721b4395461390a2184a41dc84f0c2520e642986128b6720f42d94837907216ca3c6c83b0b65159e41b856680071e3400147878f0e000a3c2c7850005180e2fa8602a0bb06140f0c5f903c1416e2c786058bea181282cc01705f13e1e2ca85ef1f0d154e2f885529ef308747bc4ebf805e3afa767c2191d9d3bb610d8eec9d5f08647574f0d84363c3273fc21b1cfd3a3610e8e8c9d3b0c7474e4479843211e282bc6651ced39d610d8e74904b17f441246d784361b5a11fc217047d08f610b823c8843100421044278802109a37ac53d0de90e7e10d839e828f14fc0a34239842e08e211dc217047508de10b823684ab086412a42578432095a146c21b0519094e10c825284a30864128424f8432093a2adc5390ab5155629c85548ab314e42ac448b880a122a211c40108451096200842489d317f4274443b880610ea14ac21b05290a3e10d828e8527086c149429184360a42275c5fd09d5139e2fe84e689db17f427644ef8bfa13ba17cc21d05f10bee10e82fa85ef087417b42f3843a0bca17ac21d05e9388e10e8e229fa30f7c7e84eff84363bfa744c21b1d1138f62ff8e3ca0ab02dc09141f38bfe07ca829c4310b0941460ef85af09ad413e217852308ed38a60bf858f0bea069c7cd8e28a09b11fc265504b80660252824c52908e1154e29c87210aa5411e2fe842f0b09411637b8740a0870c3c1888d5ea083117c2c2503f87be06541a9503d88f602dc265503b8a86311a7a1c7031e8535ce2fa83651ae540e60dd81d4a06f179c7bb502f8e0640ba40cc87f109620627a1c5370bce3d0a81ac83110fd40ce32386849ea71cc47a94f2f8bea3cba43bc87910ee1d72818c18d036d3d0e3ae81591e852036406844a9e9717d47a547c191061f04717502f8bce401a303c5f50c0d40b60dd8e2ea0573dd40cf502988fe17ac28e84c4a04f17e40bd81e0a04b17840a88f769f4b085c7d2502382923e22810c74d0e9618ba72cc51f098921be2de85cf0eed203e437880e8a8f14dc0a88f771cb2151a80fc3ed203b3fac0d3501b8b22069a3dbc87902921edc7bb47ad8f5a21bc3fd83f0a033403c1f647b38f66113440188128f7f200c3df5017826613127c6c5ff085e148c7c64fb58b323ed280ac0d30041404e29b8546a02303040eb500f9e461fe2806c81d0f39402e0a48fa18b2e3e82799c5e11e65402610b832aa00f05647995005808205b27fbc15903a920fe1958ff706591e2e001883f0f15400e2ed81bb0f9717e43e54fb58e4a3ed2362c21b0d8940060bd81a28aaf14e42f885569fff07347fec4830ba13fee0a481d49ff314dc0a485489fef010411d4e2f8bf238ba7facf230f3d3f8e2f28fe29063212c41847a590061e927f9cf990f412076441881c9fe31d3c1d78f5e8fb700cc06c41a984361f6a0cfc1a90ac2067a7f7c7e10fed3fb62d885a903a93fae7cc87fa9f4314e47d04fe78a06176c2fa847d1fce1e743d1888310c2207442384d70aba18127f4c5610abe0d027c3c5391f0d3f9e06084f9023d3c3e29c8f0e9fcb213440083f690bf218442f4fe38182076a6b9c17f1f3933d66b98cf5059a36022a9c4170aa53aee29c85f10e4a3aea7d0c7171f413f8639883569fbf090c6bc4fbb8b163eea7dac5390be23ed2722cd7d04da39123ecc8030fb11f5e43087d69fbb05440ea4f1b8bf23c6a7edc5391f693f661f88f191e893e062fc80ed1f020fca7ebcf470ff13f562f3814f1f563dcc0d14fd382d205840104fd18bfe06540e481f29f9f07047d54fcd8b02)) (q (ReplayFast.packedGroup 6 0x47ce76a8256a3e338f48f781f310d6173421b84e8a3df16040c984e923db121c01051eb89da13ac2c085cd03e53c3e2ca8f0ea3d300ec01f8554a3cf020c03c8020a35700f48d551e58146042a8f1c58f0c0d478630c82f4a3bf172c26251dd87b607241d051db8ae2160423a5171a2e241728ecc43701fe13a28ebc70310ad20be2ea882e8fa31f442055087838a421a8eac17b11052c3605e8b0ca32f05fc8cb51d382fe220a8e8c03301b5473e27a91cd88fa136279bc1531e6d472e076811ea13f1bcc17b50818326427a24cc50908fa420424c4e4382a2162c0dd8e42a3931b345e450278376409a8e3c6a50e921d7a8c2c1532309471624585d09f8f177c7e34f378bbe3cda721c1851c86417279fcf3f0a91470e67082991b25470614691ba90f7162c2ef870321f220b443d8f60a37f1aac3af51bd857239fc16151bb9a9a362c14c8cd4a3730a6c6de51b7827a06628dac0412367194411f51b187ae0f4455a51af88d6116c2c251ad8cbe19742c2482b8a1220aa505c5870b16162450551ab8c9a0ad411f41a382fe068a8d4c4092025469e7bd8604a34b0e8473a839ca347001c14851858bbe46128d0c2af0351467e144862ea33b07042f381d6a33714643045199879a061443cc87907e146068c0846ea32f053c4415183829e460a8cac3d907520b847e2516b830a45aa8c9cf991f753dd67ba81a0a3231ef43f84f4180d2067a0bacf231e8105be0ba800902dd216628780c110b146160bf87032309463e3308256a31b21fc3de8852a1a70bbc1708728a167001c04b47eb8fd62c5e3be8b0a961b030405c840b1016000a583c03d01b12a8e0348120953f02b40104a9d81020082427c0ad109d27862f98b128fd72c2c3bd87ea92f31e3c031800291c70f741d490d28fd72c644f2918d13c2291458b8b1b16160ccc0a885e11e96210c422884d1e46397c4078f990f4a152480986f707fe18ec54e81fb153e238c4bc85191546067c58681a1160e05e40be81c11f9e074c05e80c10172000c3c5880b0fd6102c1b786731f512c368598fd0954701a40358ad91de22c3254fcb0b1e96210c54e81511cbe3c8c87c918f0e620f740ca835305c22c0254ec5e102a2397c2a486f71e462a8c81b90f9153e2a748c4c3d90752462258bd18d13c2291458d8b0b23222c140a885e11e96210c72f85490dee21147cc817f1ae6220c0d08ad9162e25ec0358b0ea32307ec55247c18f822102761c68f1d85463658c8a45231a27928c7cb1d206e2c228c6cb1b02a217840dd918b9e4a3d2a8c4c73122ce0b843a0834f065a0cac020864704e208ea8c3ce551e9546161af8f36a3070d7c0d14f6b82f63daa8c0c0391d6545fe20285d0a2fb03dc0ef517b80da04828bcc17706a545de20384c6a2eb21343d28120a2e7175430251719eba38c28b7c0ed024145b60879116a2d70f5c7b551698d3202cc14851678ae215bc1ec8f4ea2cb0f540f14ff183923fc2802c2e11fe20cb4195813f2009458e01e823ea2c319ec340862ea2bf20e4404840aa22303bc88884d8a21703bc0ef4b1780c2067488590629487070c1ea902693c71a9452149e193c627842c78b1693c7162c2c389e2a2bb01a471447d190161f428adc64b084945660dd81e0a2af10ec2c2515581da078a3f9c37b0fe622028a9c4830999454681c914f9caa181a8a6cf7b0c0d452e05180d8a29310bc2735147908642767918f47213945162d6849ea28713bc09684e6a28321fc89fcf7b0c1144f603e818b223d44ee23e8836a2731cb437a51378b9a132a89ac64f084d41e62169078a14717542c385070812428a899c0ff004120be4178548a263109c32584caa25f015c12b512da1ea1dda895c74f075e1dda343c687106d44a617786f4a24f185430b86d0a24b062488f456d8ada16040db51238cfe18ba890c47f09dd447e2d281b6a23b194c759511b9046211a88cc4f520f1445e1e981c320b9445639682f4a227125c37451118b5e077a887c42f0a61443633686e8a217101c809510980a209e2883c0c1093544162e58776905710242ee882b2025440e01f8424a06b40d43ac51019ee20a0287fc80f08a541f683e8548a1fb054c83e90f89f53114c22885431f5143ee24f85ad0eb143e62ef81530e06152287bc565034d43d62e584cca1e7184410850f18b2a1c6c20b8f7ca1df127c876c8170f7543ae341867f084943a60268096a1cf025c872c01102d5438e41187c6813f015404f50e1a04217427fcc6f71ff1437e3368450a1bb131401f842689371794791881503a616bc24d50db8076036286cc4810c5d435e39982e50de94356045841908e1434e0e482e11fa20e841ce87531dd943461cd85d0a19f07240f950cd806a025a865c01702d5424e0c89092a19302b436250c7885639e2862c5650899430e34e86e4a0471bdc81150c1885e13a285fc17f06be069a85ec11509ad42ee24184c6a17310b426b50b78072108a85ac57103e542ce0728120a16319243a050af8c921af2856c4810ba13a7e0cb8e9ea15705ec0dd81dea153043c42086069cc339842a250a78bb6181c0dd90a59082043c0ef504f81221684341904e905f397c4218606893310248098499102e20ba851d0131cbe42864218604901b1774204880d20251e463c88862a13f063c010509d9fda1d7284dc6a50dc9) (q (ReplayFast.packedGroup 6 0x11bc23b803915394bee352875aa5f318446dc52f78c2236aa6fdc6111bf537be3088dee962b2a9458a80ef12f54bd61498617047d4bce201853b0b094bc635486e4a5df032c0688020a5db0b9c97352eb9aae377c14d8d92a5d333842a18cc09b1b373c14e8d8ca5cf061c0a352e5843a08641aa52e39b6e37042a18d1a93530f2497148d388ee11c445bc6451d6522d6288850d09ee26a2454c8b5116e008203bc8ab1152008203ad1cd0f221b9a000c075000201da463c33106521bbc17d48c5918a231c01048d191a2234c01051a98a4643022eec5dd23514b8e1e28aaea50f08649434c1d84323072739ce731b553cde3818f36a38f178c8e350118bca404287ec58b21f9460e0bf918290571624415480d8b1220327c0c3cf1f01496e280925aa4d709a493550898baa4222937c30f24dd43562ca90d4a073176c81c52b78c9e4ada934c04f24d139762438e5ca477029c91d50f9815a0a327f8c3df1fe108962c590f88427084c11252b98b264ae28dac3272369154e2ca8552a5c30b6c1bf8283057e0c5415e48e582b2239296fc7c903c547b627684eb086e47b296ec6030a264b6e42392d990be1ba2960c2e1046208bc9604edd8a723b72965c50f09464b2c8b94f43a05e16c47a152d7839217fc3a785f30ba124ae035812091cb17542c3915091c3238447286a912553cfe3818f3ea34f469c43f48e18d4a1a9c47052d58b2617a47be4d31880a189c20186230a4a34c2969c401080a17ac29584c49a631b442734d139a1634c417f8d12a5a31b4427752cf8802100c2d18474872b0e542e852cd853636ba922d24505754b2e40b8846993b1004201808f0b4611c212ecc9d1952354c12e8d7ca593175490d9172a58f070443852c58b2e1552961c5a50a76100c398818d0b0937ce82d8e551f9d379e11482809adb379c6f982ff1ad9243e487840912254b061a7824704923b4473683a0a57f0eb495ec22906554aee07d848709d1126621685e50b2210240a89013101a20a440e8498a06b177c81a8548a137144484d52b98bd2155295bc551084d448e33c912290e3162c43847618cb61a44317475b8eb616a43b052b58d4e1b92959c0930d060a02958c5fb0bfe082a622c6091eba078a60fc5a90b621f2a5f7cc1f188a0b345f74bd5a5322f52214c03f0c9610a2957c62705214ab62598e98a557018409152a9800a001c08851b1a3622aba953c21d04360e928d0c0a723414a960288094a547187c14852a18016038294fc61704754a76053828c9847191c5fec03d04752fae097820e97cb2ff45f2829b17d52ff614c829f18452f8e5f18bfd053a305a94dc7710efd4a663308250a4db003c1484c37986e0fac9368c32a4fb191c13a8c5d806e08ea5edc2e107d12f565ea8bdb181130de61b927d18652f6e5ed826b18b949f61f585fb24fa0ebc3bf52978c3e1afa936c5ff25020ebc1f34f5f86ca390a12ac66104a930b60288254982b015c1274be18b8617047af4bd597aa09b41338c1497ab2f841348bd4983b19849434bd9980230b412d826704b249b460e929117b14a560288252a5270144127529180a24a3e3308252a51b2a6c1eb8ae685a331141688c36a517415c13d52898ed21dfa943c253002a18ba941d283186509361268354a50b0f9c1a95283876e0ecc940c5fb0efd49fe1ea8abca4fb17fc1e783c7156949ee089810ca4e3044c06d42d185a2307493882d517dd49e6358862ea4ef06ec2ed81d2a4eb146430552418e3e49028b9c58722e549ce2fe86d484471994757402b8056088a938c5fd0bfe02b402b8110a4db49b4616526f861635ba936cc3f04d23002935c26b194149a60d691b6a4cf0cac2a88328a4cb017402b84e8a4c73a6421280390501220e0a7836b11054986366850109b1497e37782f6a4bb0c2c1808d48975b14345d6525b89ee13f45d74bad8a02144c5d652598d121aea918c04f035a48c292bc5970be21c5c7be52558836131272ec1031cb943862f990e0a4a710ac36384eea4a311a43228039084d49062d281671f1649042ac50618b42418227dc58d09f61812927c13f01560082900c58d240149362c6860aa497176c924cf590c0d491e66a8d4d053e36f2922c28f052a029c16152438cfe1d02920c731031a1d040db923f807219142348424a47b1a3c32682ab0d7d48ee154803d01c148e60978135098d48de14a82b8a46b217c4234de38be217cc7594c9d9bc609ac12f8c9c9bc7378c64c52338012036a918c035013548be198814105f548b6003801702d948ae002801102d948a60f480ab020d24c600d800d01c1248649084fd126142262c39088a44f1e9442652258182048a911c6510471488601e8236a43f389c86d521d8f563c8c0e8521b9caa075a850cf232141378e1328d429abb461c7e74d599b0e368414d8d489a57005c0b94d279c4e47a406c4d0b9a4e34ac6ae830f1a1534ae186830b1a55349e6f18d270622356290cc64d0471485e01d8172a25f199489741db817e26320e8c1d10b56076a90ac4d92427169c302521182923c3a907c5d70c0948362eb850d0c09482e08281030041482605380daa40f01042ad5205808201142aa52038c2e1b4a900c5d90c0947fe2c985e923ef3df48fb8f88a3fb3dcc81b51fb8392082a8fccf891efa05048fbc04302d547d62dd85bd0745) (ReplayFast.packedGroup 6 0x8a457c547f890602d28bfc53b22fd4aae05b92aaa8fb144c28c8990a8f71334264847f0a6551e61f38356a8ef0634942547585da4b9a98cc21d263151ce03f8e62a8e311fc275546f81ca04daa36c6b90eed441626484cb0aa24412a35ce530ebd15162ea8544a8d314fc29e82faa79b11fc9e684eea8cf1d24a32c6a70ebd518e50c8f558bfa3d52a30c41d0aa9517e8b58b4aa8bb0394363842b2241516e2408290a22303bc88850c388fe146ca2984cb0d8e430aa2cc0ed0d9a4446888856509b5515e35386e8a8ab01b4654516583864592a29c47f0a364522909c7c7021e208c420921309ad3ec63178e6d1f6151462d58604a89f1f1c0878823108248528b2c0ed22c945462ed9150828f0bb40a347c18f8218128a7c5db229e49da5c3c501170d3eb62bb818b1f59513621a8584a897010c23854499caa40e2a03d4071081511e0a88548a88b13f426a4b4587aa2d12a21c3d520055106005801d02d550fe1db9374a00b0ebc802543d9c4e0382a1dcf890ab6165474c4b858a2614345c246398c963aca012c0250c72089aa1cc141286f01040b954359e26078aa19c5f322554ade02192b6a863091c02f542f90da0fcaa16c5130c1550ae18b9284a85305247bb524d8aaa42447c45119885a4934420881d223145368a687fea84f17cc06a86b927b550960208236a847435c71d8776a5db05749765421879a296aa0fc185079a0792a0ec5a302ca011aa0dcffb1f1150663fc8f231fd9505e91a86e6a82b1bdc7cf470f8e1e44a24ebc0f713ad504e5288153151d504610e821b07393f2e3928fca87eb0f3c1fa53b782f64edaa07c811108d50368ec8ed0a817192c3248f7ca81300ec0b65407903a4e42a02cf732001500ea0193e321da4512a01c5e70d564f8ca00cfc90ebd419628f9064a7ff1bdc2ac53fd87a61f2a9fdd18723394fe630f86bc96e3144c2808b70a7ef334c14e8d88a7eb10742634f3f8bbe3cfa9f9c5290822131a77bc0591ded4fc67bd86028e271c4c86b47cb8bb21f2a98bc5d9262d4fbe0268020a7db0fcc80781d6a7d7009411352ed83964bb2898d131098d4fa680783f2a7cf0f349f2c1851e354f8e2f280c703ad4a7e01e80a705524a7c14853e185b60dea9cdd39b03c54f7e28a8122a7bb106c2ad53db88fe147c2655313a6261ba29ecc28707491e463668790a7af02fc0eb53d58d4e1d6a8f4c057020d10668f480da808f10647b891e9240a011a3e4c7c903c14bf635285e7018214440eb90798f761efc40b888125f913ce2799078a7a70f3c07b92dea7a31fe41f953cf89fa1b9a9e6c5730ba14f2e06a84c8a79310442ca8edf00f611c29e3c74926121d729e2c41b25a94f0e2ec86068f231b9c3c884daa783137c2c253bf879e0fca835c5e320d54ef67e481d6a777217c43e53b983763e029dbc1bb079e0782877c0c121de4042846c4f521194ed63d28832a7671cd482953b1979e3ed45a0532388f64c8a9d7cf71036d234e217852311a54eb60c693ab8126398a8dfc5e3237d4ea639187110c5d37363088dcc89171a6424544a1a72a12829d3c7fb07ed4e962cd842f0a4211c276fc4031dbd43ee40a8f4721f54606290842f0b3646047a453a38c96190423753a1821e290a13ec66d04f94e7e2d881dea73b144406186a9093d4e6e743811ea733052484b53978a4a47629cac4070dee4b5279fc1531e7d4e4e3a48b6e9f2b1fe42d88f94a71f4e3c0104bdb874a2f6c1d147218e421ad43bb4e4b8a46392a9c8c4f701ee4c2a9c7ce9f048e01e407f843700bd4e365c083c917514e2e01e9330a713357c6f083051a591fce3f98f60a70f1714277538584ae10d433284eea6a718549a94ecf84ee3b3c14053838c46094a968c6230806189c20292d0a7030f5c5b3537f86ae0d3c39982f8a23b011488e4ff39fe604829bec04104794dee048827ea6f3010499c537782924dd61148330a45f48bc19553738c2e18643aa537182820be29b7c24f04a2016c76a4ef38b263bcc84892b8a6db094c02d8352a6d71aa40618cdca6d302cc14a53679d1217429b2c68f05254d8e03c824704ed4d8610b821b0571128e10e82ed1d45127624e85a7094515be2b7857106a94b6696c887ca6bf0b6c1bf535d84520b0a9adc14107414d66325868d0d754d5e326823ca6ab1a3c35d53538c3e1aea9a8c56f0ae20d4a9a7c6ed0ea94d3607784d6a697013404a5349856a1b029a3c47b085e13ba98dc27926360a029a2c64f007e3aca1a2c347068a16129a1c74917014d062b585d0a67f1924325855aa67b186431286baa67713d490753398c9a08fa06ec0a701b944ce07d9132a66f0a1c1d153358d3a0afa999c24904fd4cc6328823ca65f0f545c0532d8dee0b6c196532b886e13ba994c5fd085e3b72993ce531ec14c9611982c2a213379c1149109012d443e23a910f08e54c8e07284eea64310bc95d4e618a0e10247308604a63f4aec74f531d89d613bc2178534a637014412b5319842e0ca21bec28506f94c5e8008f9b23c54c561e386cd07de1b9c989c85f0ff94c461e683c9169526a64d48ab4a61f070c7c0530d8a221b34985879121354c2e36691cca6133f5c1f95307800a001c0834f498b3614847a453058c223812981c6111bed4c060e183c91e354bfe3088dd4a5fb1d7c8a2c5a922892a762cd8521085e)))) (q (q (ReplayFast.packedGroup 6 0x3a1c8e555a9817e048aad3c08d036d45561e79154a7bf01ac9ef55a583861f2a9f9c5a1208d4f26ad285cd0b7a14a478793f3283a04fca7c80cd27923f4aad2c5cd0b7a14a420a80d3098d568e7918f76a25b17cc35c912cab43168423b537d8ca24df41ce91f5063a1bbc42a9504ab3f19449be559d86363de2a78c21d04320d3a319c63329e1566e32086baa5b7466c28c92daab331b3416c55979d121a3c07182929eb33d647a555958a623e1c299559387924c22ac8c21d04360e9aac7c53d05f11e460788790ab1b1c0caae558b815e042a038c80b0f2e01c29fcc18b1ec9351614e8d44a7d718549fc463d8c7a4faaac4c18d03120f827d6c1871f593d460a4859103453bf61ef8f508cbb19748d684651c37165c2134e178d0a1cc477e4e139c36385c70886db1c25386e70a8e190dc2386a8dccd4d2372362a821cf131fed37d66fa8d2c9bc33784181830d1ab537866af83071bc137d68218df4ab0f00847689336ab0b0d6c78e4ff78bc23fdaac1c5f30d7244aaac0c62f1cda1c341749138aaff0e1c17c557d8e620d4aabdc18d06a555e67bd91e2aaef179ca3255758a1a1822ab9c6150cc21ca43a0520f8fda55ba729ce53241d55c60b981b6a317053c8c5437d83820df2ab7c74906f939063a48e4087f30fe46d4514da29a0fcaab6c3cf29d155ae83f814905b61bdc1975569a15a18baab3c51d28e13d3e3988f4eaacb20047b6556380ba094aab0c5d90b1e4534aa6555f909a20047de47f38e921fcaaaec74905ba1fcaaadc3692ab3163ca4583f0a7cb0d6c9f2524d9ee24932779c5e91ee23bcaaabc2350d6e0af4aaac0cf01ae008289dc4f5241e44ec420533fa67e156c7c484c10b2a440aaa9c6611d5d103631d840caaa319142134491892211142054807852e1afa206c543081a1c1e40387069bd3003c00380989adf37a46878d6f0612356a6f4cde91a520c1c69d4de986220c146f4554f801e001c04a554d86c63ee20d1c3630345552e07b818503c93efe2c88fbeaa93168c76f802100fe11c2aa0c04d23c9199e170907306a6199c757541d811e168c2f784111e1e14a4a0e847102be3b7c06690baa21f55048878534aa8f10c423a55458c9e440aaa1c31f1c4555062d0859d0a6954fe24284eeaa7b004400b810aaa7704fc0e755398baa175c2ed8a7aa14b06ec8528608aa6f085c10c8276aa6b0aec3bb8e470e9a0a52a99c5e50bce2f02a98c5db24ee54be79188430c112f565ea936eaa5b215411e864708e931160dd8c44aa5753eca94d227023d3cae7958f9eaa4f395481b5525806e548e323823caa4314fc29c8172aa3f1bbc17a50a18bc60304850919ca6fb0c9c9be551d815a0a52a8dc50329ad54667e98f9eaa2f001c08555158ac215942284fdb8b323f6a023c595008d4b061ec92c0aa271a5c14955119bd235bc17f8df49e6f0da479b54158bce3c8c7a39037282a3d82a87c7b510ea40dc83f941582925052a86ce311ca641faa85c68f0d160e8aa84c4e709d610dc08355078d8a003c1295505a58a1ca2a81c05104de026a686cd0d06123592a80ced522ad53fe34b828ea9fb053c4394f9d8a363e72861ce4f01ca430aa7dc5d70a1e182289dc5f70bae44eaa7cc13f02d524ae28b892aa9ef1a0c0498f48a9eb145449554f38012001c1c382a70526189417c54f1888e102aa77c2ab267153b617982f50022188412b54eb879a0614a74c1bb0f91539e7f2919aa9cb1a3c77654e38bb6181a9b6c34f0c421ccc9b654e182a221caa6fc1c30792078aa6ec18d29b71cc497254d9a4a213328afc35b07d91bf631d86fd22bd51460f281e30ac25142888c81d021e4442a27c7c7289e208c2ae84daa9af17643044783a11621043c154d590863d1c98854d380aa46da988c5d928cd3cee38d85971e754c2e27b930a93534c444d45475839651d22a2c5870a8944a63999128a6b312ac9ac45dd8b1217729b4c69926d13ea62c88fa8a583085c9604d278a72349a8f7c18f23dd41f62c5907c893313dc24c54d189021a6a993c5d9264e4f0aa67c7171f0d53363418474a9970c743778728a9931764a3550c3823e02dc861534d8cca3c2a3c1c0ef0a0652fc30585ab0b4e15740f190e326990dd63c187e706e947a605691e8a98f0f3c07682d8a98b45ac58254c3a4a200e4213864f0e8153061b383f6a97f140c304908b108152f61eb8b4ea97719dc909c43108dd39ae28180ef0b1a2144216884124262074735519986b64662a5cc5010c11425637b909490ef21dc3fc54b78ca21ca2a5ac67325b94d5e15f9357057152ce38193d4a96345ac7ae8608a95f010411f4f9b9f360682a56c68f0d7952ae8da93790eed52a63248728a7bb46cc9ee823ea94f1bdc9ea54a58b5e4982a51c7510ea6448c736872f0e81128e17784a2a94310d4847549f8a7e14f417b466f8cde420a7d7c64704e23ebaa41c0f7290552760309062a937446c26b5499886a13a2a4bce650da14cae23f932a970f144c5c354958b421d02a49d1230501069e03481a6a2bb14648ae54918b2e3e2a98bc58f262d523ea298a0e9c5301bc71441a786ca069a41cc6f90dfe20e2845c81d021e03bc0f281e30aca422aa46c17b03c9522e7ab860aa913043c8b254878c9a08a435f54858afe13b2990c5232641520e1e781e4a15342a48b254819626) (q (ReplayFast.packedGroup 6 0x2fcc2698c7c91970fec48186270c56188c30d818d0e624a1c1ab48c3918622e42f385e1126d230e2ec8f6e914713ec100891c912f13ec2fbc77d12391266460893f093224a227dc4fb112e24d40e193d289f717dc45084fb03f2252244bc4fb119e1de427d85f7112e228c00a801b001a007c46888cf0bf64b0c46283c5118623341bb86270c5607044a09309238e1d5446549418bbe5632461c40125724b5445181670dee07042f3955d118513ee27d88db09f6327497981c3079218041f58377080218ac00f894d24ae25049618731186e0be4a3b52f38e92176446d83c9038621b479f83f10ac206149e189031082210c96187ed1e8e30dc1bd8f61060623ba79fc3c92be932762fb88a089f717dc49a8f3f114217fc2d2818925e613ec426880129c20f141f944fb8bb213ec304951b09e2224464e89289edf176c2ea96849e7f17dc45085ff2586240cab083c506a238c22fbc5f7126925064a4893f22e2240a2fbc5f7118257e4ab095f903363cfc7b745f79182236c2fb89412ac3100449f9257129924de20089369283162c81281510f723c8c7cc884303463d2cb4145f7833617dcab088a312822334421967f1e96233aab0c5ff2d0e55840ca967b127d5586481956112915a1e0cd8f3facfe24fa2fbc8c10e923cfc2ef858b0a6e18ac1bb86270eae1d542fb81c1204a05443da87b91e4620dc7cc884308fa068c7a588cb2d072524a70859d2cee240aa70c7311205232e46188cb119e30dc2f594e0928310047918f47204a40dc83f9683119924de4a09257126d5a16200800d003e006c00a88a924ae22f27b7c1c307921f2c7b787c31e8e3c8c20088b9204a40dc83f89372d07052437b8e94ad030db41fb567f8802003400f92b925aa59f638f816aa2ff1d3c8bf4f3f8b163cfab3dc5970e624bcab24c5972c91359638f8d64a2ff17fc0e4917eac7f0ecc9ae4d658b3258fa689cd0b1a260c041828d64aa4b09d4a9256798e6259de2ff819525e559d62c4902e99cf171c2e08584999b16d42db91ac998f331c666829b19cd54a6a948604a9eb0f1c5c05227a44e53d2b39c6cd173d59c62ed8df2acdf17c47be566d8266037ab35c0c7017e269ab34c0c72591599e7538f7e8c7b0c3431e51479e96053c8a354cb8ca2532ab32c2a7062a0e1c97a5663808208eab30c3b30659597e28c8978834b16240d285dcaa2f05cc0029516a0133c8c8ce483fa01220fa8f0d1e1047959768d68740a31f09dc8c78280acb717cc7aa565986c63ef2b0fc5112c3d595e0a795d8acab039471c425b84b636b2af6c7112bd9594e3bc8b1c89bf137c36a56518b9a1312b27c007047d5936aed8deeac973d2caafc3632abd592638f8558867f05fc16e833eac8f1ccc1778352ac4f589ca7d56458bb6466ab21c0c129f6590672a81d0ac7f059c2ac563d85da55f2b1dc35b29cd58e60b395d0ac6f181c2b08f44ac6b05ec3e456338e3e3e7ab18c06919413e9e2c88fa6ac5f48148d9562d8432085c13c562b8bc23f72b14c1ef021954067589500a76b054403585dd276a4892b0fc1bb01da587a789c1bb10e107860dd90391e260782b13ce55202138fe71f83a6ac4b09cc94855438dde550a6a8cdab1aa2096c6bd56239ee6068271ac7e11c69439e01a90e68f83176c0dd87c0ac433dcc7dd4633804e18cab0fc0c1273540361b28d7489b701ac21680f109fe048480684daaa970f5caa5561d83be2104b0dc5610c09586629484caa03701bc80d561787ae53f2162cd7719f20b146c556158b1e460aa84c58f034f05fc0d354fd8bce53f2a70c01b003e073c8bf534f837640ba0d2cf35034948562c780690a0603c4090879d0f4620744239214a2071784a704ff3837605ec7ea4eeb80d63fcc7df432fa69e1d54379832e83e307c40559509021918de01f8eea8923191488140718092009c31b84450922046403847f58b323df233ac7f50ce9481e2f79206ac27003c06c56118072456a394c6250e5129ee53d80c31355583e14b86c0ac1b0a5c06f560b887a025ab04c38b062a1bcc17c5607a01e3db25dec4d7177958163fd880f1f3254547df5603837650be2ed942eac033a2c2ac55ff9f9240daafec1671f3d486ea0a87f892f3176c0e080bf24361822033c06712f1481e0229206abf708441078189219d390e1e683631c8557e62f08151079221caafbd0810b0957d60e187c8abe710b427f84daabe33fa42a455ef8fb2209aaf6c74b21ad57ae2ed95e9817e56aaaf3c151202557968c38f76abc710bc29195e18b4211c240cc8190ebd12863dd87bf102e22043af875b0b5a12828dfd3e30b6246faaefd187207143461cc90d0a88f1784a235099905a16c484c55db829e0da4aed81d12bbb3c8c3fc83f6abb7046caecc3f72baf3fac0cf55d5880e11323d9c5910e3e57447be8149080e1eca023c169008d574e2cb8f7c900b02e43c08805081d574638f9490ab9f00cc04b800f01b557360a481d0ab870524ae155cb8bc205440e9505f8b42417aae4c6832b41571e7fa81d0ab8b184465355c38dee52423d9c7b3033d57062f48539278a559c7aa8e790cc639b2adfcfd31f1156f62f885d0ab770fac3bf55b9821e4562adbc7192b054f362f993ccab6b1c7c7ed55b3880e052488355b18d3a5002ad7d1ad0d0956b6030911eab5754a43044e87a2aa) (ReplayFast.packedGroup 6 0x4bce019853b0a7e028c9f752e997f206745ee52d38ad24d02968cdbd19aa0a746c552cfa7ee36ba0f8c4e703e2138a965c6a5158d49be27184e6a473005400d8106a41b34ec1c08782a3273d748b24baf975e1444286899e975f266c28c8baea30f06ec96f517da7722aa2271c5fd0ae6138c2e84df58b8a139a69dcdf524de343c1868d3aa253004400b8106a23751ec29a51198d123b12888c43d22b5441639883e8872b0e5c1ca50ef8efe1cec3bb50a5868653b2850c14102d941d69748cd699a75324305440d99a6352c14c8d88805f00bc206505b8bb642927c6c50f2141084e01882128bef161c2fb4ef38b16579a622c5931de5225e2eb88968c7f18fc6224ec385563b0a31ec2670c793dbe77696649eaf1a247bf4f458b16511a79dc0372a053bb618a94f29d47176ca99470f8ea21c3a698d2d10931122e6988498816702cc2454e458bde3cea6f9ceaf0c3e3bb26bec5f32845350ea788ea2961b0ffc5864d3d8be24412686c50528b1342e078930c80eb13dc03a4d078bae4b2a67fc5ef27b933262c6942c8e1f1ccc3874321864201040b54c458062103a5adc50f2a55205e2f288170b5e16b4a009010902f1794060849f21de205c2d8887d0ebd2d560dd93d696a300cc8a54ae193d205445284aad8ea244a24f6c29f05323642109c63f0fa2084a4c1c5ef28c1097e12f8e451aea097e12f8ca104ca36b212fc26304c232a212dc25f04b6352c1318d5284bf350c6ba82691af9096e12f825a8e53185c39449379992337c1698cbc91ef35fc6ee82d319fd23d60ca937e909310f421d47a78bb63112014c8490052260c2ed8f6d02b71ffc7bd919a805327b40e085db11ea23dc0fa8aad079221b41f889371082210c0878f231e8a537c7bb81d702ee06040c180a1029200a43c387a702b60d9c570808d223d24de2ed89370c1121264248f4a926f070428c85010a1a144c4c18b5b16aa2d4423f8e4f1f1a03941e392df155924d62bf95a0923f178405e815703a5236e2ed9146914702fc08f43279efa0c9c2aa482f86360c742ad46d99aa209dc9238ad88bef054441744d38be245fa24cc4d311b617dc48f85fb0db24b0c1f584d3126a0824313861b093224bc9698d0b0ef224da24cc8a109ee228c296967f0931228e24688a1001a189c00f861b0ef2253435d88c12cfe05b435288a31a791b6636c890299e706ec0f146d9926a03dc00d84d3002a04441e683eb0c4e188c36c83e90d9a341a269c4d3129207e42fb84d319e5224644883f699e759fcb4188c1127e22844518c218b1624a61b181a31f324e9a2fbc5f7123f134c4a44891a3261fea269c4d31122247c4978c21126a13d436681f5223222844948c810b4259e44814c818b1e59647ab920c984307ec48e491f89a6247c4974bef811e398a48fc93509ea175c46d94070c1123e61348c9891e706ec42944f38b1a13ca448c4d3126a224430086270c4614c4367800d0036036c281892f118203043668cf291bf168423a44d389a62fbc44844d3926a237c26988c10d9a3202269c8db09a607dc68648df9142237c5f7801509a637cc00d8c210b1e24d428186011186181442687a5001a007c6f0816d17de005404b853311e6247c47c88af1cc301ac653491f923e01ac46648f982fe21147cc81511f4e24a2479c00d003e006c00a88f300ee23e403581511929237e2c789350a0618046f985a12cf2230c30288451f32210c72f8de10b1e100449f88c112060544a23817f1ae61bdc0d0949d11bd37ce49a88db0b1e140c30088c30c0a2104087817b221606ec4604bef97de134e269890a9a270f0c8ac4bef918239847b78bef258616d40c685a50802101491c81b697df39846898df31ede4b0c31186270db2006c00a81110b6a1004202905b098e13148d08beea0b7052430088c309e251243044f6f926a18044618df3118252e4420810f1edd229e11288a69edf32144504e61918237cc30088c3126a1404481818501ee42926f9cd1311b53786200800d003e165c2f78f7d2cfa36162f792c49a2707ec686c601080a14ec96b877e9147053c45188ee9a171004202852b0bd6131a64ed075108532160bd81bb22f932062ed81bb0a0603bca2791112c3930860858fd097e7176c7ee4bf182921bdc47d49418f7a40da49bc0d50d7923462f88401001a007c468855492430f149f648fbabfe41fa470d187204923464688f7c89e7483488d84f291a31c940b548cf80d6233c2d0890c919f1004201806100d6533448648cd81e20482465c1490dee598244bc5871cc113ee38f8f8689a7134c44b893509f6230c45089491182140482d8df3108623bc79188a3206e1dec4a648a3880205240a89649127d1e0e6898d0b06060c1c68644d389f607dc46d84d30f06225c45188c3126a2244a5f8948918b361419b8df8910f3784a88478387a6236a27dc4fb1239134e45185a5112e13ec26988f12cf2083a269c8a30b4a225c1bb89350c4e006c31180151196134c3c192c32cf2042414a86d9118a14cc4438501124123160498683259d221e6408bf1059a30823c1c3c3126a003400f801b002a23ec44385030f0607dc46244d3912e0ddc45189030b4a24d4200800d080a189c315801f0036188c30d8015031a4b0c398967906a616d408482f90ef64a0c36c80d90d7a133429888e1190a))) (q (ReplayFast.packedGroup 6 0x19e34f8066968f2beca8481fb13552c7e25a82c2960728747a58841021e40b45684a17951e28740b797250bb63d2c4218f231e8e285c5b08b1f168e5814429814f0b62519458183ab1a35285e7a588451f32585459e4a098a0228247d98a16ae4b1dec5478a1d16c65c8e7a5884d100259645d256059e9621344008b4d100a2c7a925cf970b0943de05f81d09f730c2c84e480586d20fda338c501029e34720a6c3f70ffa1e8c3fd8f9900d658147df819f024643dc338817902fa05344024e3586b60f149258fb90ac2157c71a87f6aabf163caaf93c2a0ef1cc42d2818d0e9e0b841d7871906aa0cb419587410cc2058c32390772b0208ec35782890eee16f45ed572186c60da45b18efd16795816035960507ed2bde3548af6ae3f0b0c15c940b26a95c7694e9246ae370d2c1a69500ae333a641935101a40a4402b8bc6cd17995c562f58f54ab1701642b985d109c6562ab47d1bb05722b62935cdf124d6357ab41c03d2a453656b479683137127466ca836906b627426cacadd06be274a6b1d1d908fe5c526a3cd191b66331e1848d988533351c6ca8cc70532358ab8ac005001e0382b89c74f07495c46201840509ce1262b87ca2d01ee2a12b86c2e71d915c2e3a794feae07029cb814293814e0a4ab84d1a304755c1e7c8933eac4306ec0bd96212b954a8600c92a0a65f4cbc56a57059b4e346c1808d9aae0700cc07055bd8a7256f2316c62d0e66008417886f4ae030f445b356ff802200140b94d899b12352ab7ec2211a9558be2cc962eadf734aca9d56f98a12102424e562f8be241ecb17966eac9f05640a78a1ca0b3330414e8d20851f0a3c14686172c9d3bb682c8eed047d577e0a795deadef58bc7be4d55828a073a6a2cd551997332c14f8d449997331414d8cca9dd300240a28ee8adeb3b548d6825aa4bb4974b7a8d19060a3662b7ac30b05fe345a92ecd4b24ba3422b79c01700120362b78c17b110534ae0038d2a98070c0c60156ef836200d40b556ed8622346282cc6170c3241641494ebd8c8e3af26cecd9d1b51372e32891629b3b372c1818d9cadd709c47d256e9806e08da966c29b1a4136269668d88adcf3f3427756e58a3245ba996c149265945d628c91751c555b8e28c86e8a467005c9194ecd8c423b3284fc39d213e0e8ab70caf90d4a2bfab6fc74f28db17cca3656dd90fe1ef40e849738a3214344b951a780824dc4705c6190479379628c91a69a6737b46b38de5061a0c2c7058ef51a6537966f68d6705fe37923f9c1c10fe55b6e57483d115cd51ce0c59472adb30ba437a55d38bde574ab6bc5290d721322b6ac6b92da717cca3d4d539b5a099c6a951418bb2471c28691409f6f0f147db94e122bd5b462128558aa2f54f4a8b56cf8a221a9440c56cd800a08bc8c74e5988fe3962b65cfed0ebd5b260489062a10b176c9eb83f32bd606e484246878e8e1a1c3af56c78b2e3e8a842c0e521095b1609083f301ca0f0c43556c38b724c72b0dc5430eb14dde3ce87a3021e211cb0d81de9b230edc9bb4d559aaa364414c8cdc80cb07440ea819f004606fc0de806900ca3eaab60c5e70a220304352881920215af60b790a106554d9e1489169051e07342e8439f87060e7c9b34b45827e54ec1d78172955726a455583d107ae2ac2555cb451555351e663829d053e351a6a4d6bd1a92369417f8d569a930c341818d48ad7f33441818ce0ad7b36cc6a583071b315aee2ba8e651f2d42762f3909cad734b548338f9ead6f581c81250f78b22203c7cc90f708995ad61e78ac2ad6714344e156b18d9a26fa94bc615252d1c2638486f4ad5f17cc26556ad85d61bd2b55c5ef1ea95aa62cb8584ad4f17bc82641479da23a7c0a356a58bb654bc0e848198b5e16c440c849ead47070497e56a1a3ee05ba92ac5cb0b764952b4fc3fd1bd94ef60e085e7277a41fab4ecd3b26e2221ab4dc59323ed47968a5800523c956e63da85612b71439600290e4ad333c8c7fd569781aa132ab4ac5192d29394e2868e53238d483ea33920f10e95a562f386092a36210ab49d1930c115446acf9510a05f161c817569184920d5ab47c159029e280ab46d40b0d75432e00390ca86b33b541ac568b842e194c74b93b30c5d5a262f390110d4a030483c5687a8d61812714c5131c515a1632e8684ad07054c53553fd83864ff2b3ec6450c863df23e0c58d0a261f026aec5db1ab9599628c8984a44f489cb26566180120262b26c5db10a158762ed815b82b60fca984d3090ebd57fe1b18f58abcf36ecac7cdb92b1b1b7c6df5191a06e4644720557182a6270aaaec663087546360e0918d20fd54ce02b91f2aa571c6c921487790ee0fdaa8dc5e70e8616ec7918f4703aa408c3ae551190aa1944a8255038082548aa79cd7705a636fa19fd1830abe0cfaa76c3692c99466e7bb8f231086466aa70c7ed0fed537e6cd83791b1552fe29f958ea9730d9c6d3549d87924f1a86ec51d08fe437482652d98d4a4b648e35461aa020d5aa2cc5750aee0d4a73fc3771cfd513e23190b6a88f171429c85b7223a3a5c23084caa86f09e412d8ad8a85b1a2432487690d79508e0f7820ca80f10f4342534b82524d2aa00c5390a7e15dc2b49570a7ef14e429f9436a7df49f43a053dd8ca21d029d3c0390c714dfe21e809ca68300eca90530d8b8a14e42db91310845) (q (ReplayFast.packedGroup 6 0x3d1cab5576d9b4e36d419c8d76aeab1fdc3fc82290fda3c8c7a39754ab5b0524ad6427d81e2141416c81210dce0904030827caed74f540644fabae9203cc07a818102ae3eaabb4c6db1b7d5d9e35390958eb6425437143ef86b60fba7e4cfc90eb55d962039006aec70f34bb0c1850f915d6e0ac87032eb65302bafc15906b61c0cbaec3f72eb742743fc575982b2475a5bcc0f124c12dc65b88b7316e213f45bc57578c4a1b4abaac3c52ad55d4e1e58b9928324c22ba8c58b02a224a2ba7c1510b1617840d196cb0f561a7472f84c9080e3bcab65c1510b1617840d187ab1e463d1cb6554e1878e3db4a708e40ae9b581c7bb4feba3063fac8af574b8b0e57a430349efa9d627baba4c3c903764fa40ea57478a1a1b923d6c3630f5a068a984c6a526115d161e793e8ae870f3c8814cd39fda334aab5ce412ad640daba0c0f109ff01ac27f8120ae7f0f1c5be55f38d9a03c4af95593ab26471ab9ec1bb07924fb2b9dc3c301ca57eaa52c0fd00bd24860e08920a39f184468e4b379fe23f44072810123923d2c420881d239e529459b500f87ee403cb6057398bce3eca08fc6cd0a0a03c437284d9023e40f634e903cae6f562c2c2414d8a2e0532b9ac17b2ad9438e9c890e3190955968e3956511015cc67a38efb20993f5e7eb83f6a85f121434d48cb91962a3a567d1cb01da4dda479c73306a5232e3bd88ca91a7168c04788d2919750bc47981f711962efcb9889ab0182143ca7d8843109a3c8c3d291cb2d822b3ab99c18d07b23d3ab98c20111e55a2628881bb2d115cb6114963f2413482415d57298d522c7260ec289183923ce3be88f3151d3d061b58f4091e71dec50e972911e6232c5df8bcf03f626acb968b3c902f1a942888816ae5328745e8972911962efc5e783a911e607ec4d5850f01823d2c42687a5108620542c785e50d4a127c6d381230b5e067442c572f81822d6ab96c14f2c8523ce50e88f3179e3d2c420810f15a240b45b1572b8b9617341d048f397a22f3c7a588431e4623cc4658bbf179e3d2cb9483d9108e217c2c78f4f02ee2b44b959002a37f3d1c79191beae535ca45be572ba14e14343529724ae5328745e7877b11962f442c78e53177d5c9e0e093e2ae4b0b5437253bbaaee4eec95a4ff583a23fd4091572387f636d2907c1c10bce483ab43c5e72aee3f249eb561d885a1e4299ac2832669232e24688cb285d52c63be820aa85f1df45e7532d8bb21d24b4348cb80522a3a1f7c3c505ba58741f746718a3252c2014c67100524cb4465942eac3b53841bd48cb974a07d44d588cb2c3958962d28741036e58941ab5699817e4fb2a17c671265a50bab49c5bb0b96131ab1bc7b51e46043c4219636a85f2e9456883c9038250baaffc7f91ed94f861ea8e40a65b19c40148201135607dc5d18ad09ec324fc49d80209747176c28c969296c308cc74f4b4d9e8e3c8c3a48b4c954726ac5518afa969b40dc3ae932d03822d341bf4a0983824f5a1d9d3e1065900a63388029143a0a167a5884d10023db45d24029805219c450e95ff1e9621040878a4315a20f740ca88430fda07042ed957d05b61dec4e68bd106fe0a0c1428b1907662e8a4e6c74917a1232e1e38ba480532efc33888cb005227341e88b60939b07042ed8a0307a23db4b0e87ff10da26ac7bd89cd1992282430448cb91962d8a5a6c2831745232e0e085db2bfe28747a5884110861fb47918f4707a21dec5e8956f1c823d8481b8b1905b6232a014c029169957fe59e8d5d143919c6547867116f957a6426880117330f2c1f946718ce22efc5cc95e92bfd4c9606b9324abff57fc8378ad10e9e17cc39885a5031a17fc0e48fd103ea03944d5958b0b0a30c41d885192bd62c62b0ac6f72c0b0ec4b6f56038dee4272affd5ff174a26ac5b183cb2c3957fe0fa8ad0abd32e64af4513fa27e1ffa9eec64727b941de83b83af18664b0aaf4cb0317492e665cc8670aabf015c914545781da1464af44b999732515c0fb8ad0a8af08044d58519031a06ec2d285db20cb03b49bb81210c1201844219699036d2e8e7918f4703ae1d7c05b933497331dec5b18bd103ee2b44816810f1082535c28c8201135519c6547867116f9285e1b48d2c8ce3419450e8a170c0219c4a2b8fd11dfa0844072810117323d2c4268801174552967a5884d100220125d1d72107ed2e667a588431e46210440e8ba3165a2e64a528852a8af28748328ba51e96210408793b715a119c630094571fa23fc41088101025a05bc59e86711791515e300820ca0cb41945be51479086538a832c77b143a285c8328efd03f626ac7e88b3d17a203942ed91470dee489c8ba8bb500d23bc457d5065942e28745df945707b20b847e68f4b1082043c56890ab190a03940768bc920ca26aaa2bca1d0ef63d2c4218f2311e72f4456888f316792c0e1e79602942f2efcb928a17143a2c0c5b19723151a557c5355015819a40525b0d5ff17492c0e5be8b6316062a3a5a3c4ef0b02433a581ca1d16062f445a381fb13560ea45b04fb3a7ae16c4abb4b619e9614645b0866d109a1e944218f471e46369c7d98b192b5255dc0ce8fec9f6708a46f3931b04f20184332866922ea0394078912117912d86423885f109a1e94a2b86e70dd22c6436386cd0d3a2f24b1f9453016e2ed40358122968f3d2c4228f99168d) (ReplayFast.packedGroup 6 0x55e28e908e81e700c4add859d0bf617840be818d03f203cc0ab917d05be4ee416042df83f20634398854115c23d0c3fc858907e65ad41e180931dde0d4c30890070c9e434a160caa92eb62a6a0abc73105c23d3c1aa83c307e61fe4bba80f5075a0b04618813b8b0a3b54ab140f5a7722a92079d5bb006205f40fc80c912de03cc4bf87031cad03ceadd803103f203244b781bb111e222c0c687310666066c1bb859d0bf6178417e82e11e9e0d541e183f325be1f243fc80f501e6060479181d50292055c88f878700a21e243f4813b05be094c6138ed485bf09641b98d9882fb00c4add80c902fa0b7c0fc8613037653ac590934f15c259d42b087c30ff22d4c88594c116ba53dc5734613955e5d7c55442df819256ec018817d07d607e41f493b9155e0b7c1e5831f95360d846d442df87d60fa455783cb17321fdc3fc87fd103a3c8cbba87a310be5b045528ac7075a17ac3089305023e145c56594f7158505f64c381f929d625ba018c0c92b7600c40be8a21019256ec018817d02a215044d786871fa23bf4072816f1686571c5e283692bb6595c0358bb90a4e34ba0bec7310b3a15040be895505be27a40ac8f4315c216243fc881f0f3e216c50783f3298227747788683079e273c7e8903f01ca183430890d32b8e193c50a8f9d023e286216fcefd2772273a0bec54102a2162c7a1817d0f160b7c0bc86f7063e05bc56d8ef11666145c8e7431f9dfa0b8495f9743153505e62f0817885bf05442a083eb05be05bc1e08d1a85bf0fac77e820882fb25fc77e974312dd00c6018817c844f3e5c3a0417d94425d445b44063817e5b74abb4031ab7603242f0883900c600c41f987f90ffa3c8c72f8f470f465b040be89f316b2054477985eb1fda0744203875f016e1a7426684c908fe149c5ae974116a505f641c83f30ff22b8479196c12eea3d1c0e4859d0bf61784ba889e5142a27a41d6817d044e0b0611483ad07e61fe47a382df02920cc419486f7071e1d6c3ae869d0b620b0405b93ec85bf08a41d68f471e4642747f681d10dee1d7c05b92bf0d3a0e3c1604227a60a318c28b8505141e286434197151c0e1d0c370875e82fb57d44ee417990e242647a2406380c627cc3098aae80c753acba889ce806317841e589f311fa054401883f711221fe43fd817d02f23c8c72f909d1f32074477986ff033e01ac5864031879627cc2c58f431642054447e890106ee17842a0836d15ce00c43df806303aa07443e787dd037a02fc01582df160a0eb41148d0f1ab60c7cb5e80430f2500c61e589f306da2b9c2c58f43164217842a088331102206c7798f45080e18ec37b8793160a1a9c05f97752aee5ce43cf85ad0f764e743e982a3054a0b24018822712561f423c9c9f3075a08a419896bd006a418c5a9806b0a2e57123c5c36d00d25762031c7930f7e07540e881bf037a02f43c5817d00c60682570c1592ef120e64aa9751130d151e0ac8ae08193032410195ba819356ec064854717062884afc81fd15ad151e06495bb0a8e27ec44f889b03fa3eac4e745478bc2162c41c95f90e9240942a387bf080e2204a3391c70ebe1a740fe8aa5158e14ac9e54839ae8607f455a4831943e161c4fd8a1f078e45323cdc7f70ff21f8472f95f08f0b1a1412d40c9ab76080c06446699da2063417092ed06aa008494a82870cd2339c1d240c9819256ec0fe86868e57065c74f8ed127b11a1e510974315ad0326add82030191196679885dc81931cac39895bb0916167408985e10a6e19642fc81bb2e860f3c44f889b27a653a496f83f327da28640c1818101ca03cc3fb87f90ffa14947918f4710be075434381570f0a1e2c3cd80c9142a1a9497d90950d9620e2064c48d28e2032436397668cb307f42f089cf11b223540a8883115360db41fb87f90ff63c8c7a38f991fda1d7c32c80658d4a0192418c1fd0b163d0c55482e102a217844188ac70d4a390c55292bf0dee40d42d88f329c871a948df80c70ff2074483c83f30a1213dcb5a904f159520c60fe858b1e862aa417088d70b3a17ac2958831154a0eb406a8229257e0b0c39d870d24f220d612482789063162c7a18aa905c2054446b87310d4e20c47f687bb1e461efc42f87f911020fcc84a83c30d8e1b347e6908f159520c62c581510e6217843af903510fe1bdc3de8831155a1d040e88ef3224602dc2038481098d1cae39595bb16d25d441018a208e5756ec395820329d6184c4f9472b840607f4b6546599fae55da309c1bb0bf2178429b81510b163c4c721817b03aa1bdc37c86ff120223f43da87b90f761efc7cc882d10be220480081a11de61a1c1b68061080e2b9c8318b53087e111422388350dce19643958612ad972abc4e796cb0d4a1a9c5638aa50a560354ba7577da9d62d9a72bc3cf1cad571e06095c71c715dee1218212aef31c0c84e57778796056a61acc352e7b090c9b78d78abeb30c4121936f1aed564e1b08f1ca4f31adc93c52c98a1e0304964520f845255aa7d5c3c70bc2483cac995f52e7a461c9878faaaad70f1cab557759e463d1cb9c57738bd65dc628e904c9f1f33e47c78d8aa9e753cc67c55b9895212e42e851578022061c8ab54d98bc215040ea81d7029202dca6c911e9caf06ec7fb95b91cad5d5e3109756aedf0f0c0ad50438376410c8aa556b9eda1fdc3fc87ed1e46))))) (q (q (q (ReplayFast.packedGroup 6 0x5640fa885703a2404c4c786f7016e02fc06084071de22c24b6a8b768a832d045c081c12c0e3fda189c1f1031204742d28031062638c442687a50a923f440fa80e50a8205240ac81b71e4225fa2a0c731207e0bb41778fd101ca06241ef835703ea17fc96194dd1c62211c42f884d0f4a20044218e5f1e46161c3a785a50bc2150442b90130dee101cb128741242e06c4a8b81730cda19840208eaf29263bc4242854b0a3238e496d90850dce1a74363869b070e0a244f08e468a97268485192dd0f0e269a2a4ce31109a1e942f081f50a922c844c3815902b6215c419961511151526af48e3086272d040ac85410a920c4c5b3454983921d3c0c485ff0b4a1cc41ef8fd103ea0d5c81f80e5135a0bb4ae38bc30be6562c2c28c3117ea1db43b883b1070e485c3a08c4116365bac665431382b217841ad83cb17321fe479187df1cbe07440fa89ad018202fc5e18b1b07625b7c37b85490a961e6c18985892ef51e1e34e96d2823b04743c388391c6221344008f6d277e2ad241cc787023a07c401883eb103638c4426880107e61f461e783cb155d1e1e08e8e31109a20047b6883903e206244218f230b0e00c42d285e103ea263c28c9085161245341db8e31109a20047b6898f0a32241c485884710be1e9438c8c3707961e1c39895ed0e8219b43e886e716ee0b5471c483983e200c40fa8ff1023a38c442687a51002161c38c85e11072560c8a6888b87d60f0c1e595fb130e59545ac48399fe20fcc419c3eb07860f2cafd8b05130e039428c88a28f6f1cc4abd411d806207c42f0811d0f6d20c6398818d2c49206ea6e90768f6f1c641f58ad510360f9c5c083cf2efa0fcc398818d0ff21edcb12481b95aa25141f590772ef904760f8811d00611f4638c946d0d72171c3a691ad0c5e08d492243b386e61c642f9912b0d6638ec3568f970cf21d0208ec1f5135a062438c85a50bc20474a7a8b8103823db4b4c93ed0ff22c6c0608f23076e0ecc5e18b670be651b435c87310b9653643a0411d83ea26b40c487191fe22d9c3e88b990ff21ff479187a303a2052488f80610246047428b85050a2203945db8bcb1c9e2f0a3e8c0bf01822c6cac18bc28dfb151c81c41f183e21b261f5820c87ff04ec1aa41f187fe07c440d86c91c622134b5b880107ee0da459246c997022d04a7a902506d240621ffc1f10bc20fac1ff89e9143e161c718914d1082210c1e5881d1e4627cc7fb8fd10b5e03941089261020228621ffc5470a8205bc2f083eb2ea21f4471885f71086213437b8e5f10023bcc1ff84070fba3f44108812d0252040409386d520ea34746488d230046124c28985010d961b2459c89330df91f764028b208fa30fac5b38fd10422040436a8bcb0d9a348a0f8c7d100621f7440d81f1103f0fac108481b8bc220c20f8c58b02a21c642f081f12d6e2e0471888411086213440e8f2310021fa65c08195229a0754b4083c3037216bc57481f31de203940808b7116ea42e45bd47d180621f747f883eb16ce27cc10885e11c62210c72f8ef3080e0544718884d10023fc40e483af0e9e1c641f9968107862b9c1d196c916a6428c5ac8c310fa11f762f097512e96287a3ebc035231d1f46ac1916925ad1e7e3318e708f273ddc55a4787876e1c6461b8b4b120623fc0e08787259251b45ac4787876e1c642e3874d0e9648bc11a90211f2e59721d9c3b71702070449083c501820fcc5e187f70ff217cc35c87ed1e461ddc7bb874302920eca309cae929822c92204caa929822a6a1b9c74f0e5a0ba4384432f876e4af218fc5f31f0507c65b388e1169503ce34e943281931c648024031806256ec06480f303e22e0c4d781c11f0207e456b41f197065adc51040f58a2e3ea2079c0312b7603241f580f303e20f9c3c480f50e6206341a982db29c20c569dc8ab481eb0fac1f385e113521e4c9dc8613155e0704b4c956b01ea08a418f41f183f216742fd85e103e20654b3c832f081207043a496872e9a05444f283c71eda4f1c3fb87f90a861fb42a383c7278e1bdc0e093ed016e1cc42ce85fb2ad61d045a682b3062a0d5409d944718710cbe39885e125ca0cbc0e087492d0e5d340a889e5241e151a197c7310b3a15044fd81510b1605e47a186f7164a3bc4921874116ea19b433c806b0a2e4ed4b0e8ff516ee2dec05b80bf0bd611fc28e83731612131c89886b124f208a4021832f21ad07c61f583e30f0e1d243cf97511f6e0f144f481f1186a27723cfd6b713e51a1e93c86868f272d2ca758ab48f130fac104478793f65d445a546878992132c20990d8881327ec57481510f1507c6ba889fb03821d241e2968707e65d544f240f3806256ec064898f1116223c0798fab12dd03ce4c796b703f22552018c0f3006256ec06481f086e717ac86e42d7881237320f8c9af03e22d0c0fc904315ad07c64a6894b135e178497681f915ae06ec1b98731031a0b847a7835507860904076961f22aa2f143e187c70bd63c8c3eb93d7298e0b5c58e86c72e2e0a0cab382df0a3a11fc0f880570492555c736437395ae06ec2f0854107d62da471983cd0f861f1c79187a30fae217c9eb8b1d2b262bfc11483e901da587c5e285eb06e653dc28e847f1772145c7438d05016e4c1c8984373979a5c5c13e42df8a3a11fc9328253086a199484742c184524afc0becff90651) (q (ReplayFast.packedGroup 6 0xda42848dfa818b25544bf8245134e053c062424592fe255444685e92cfe14e40e4859d0bfe39146cc87df134209144c3893f832a24f61ef893b928e51823efc59d0a4e10447c3870b0e76484c74347ad8e3e3e7c4aa81491dfa261c4d785e70f5a5d4c4d347ad930e1c7c7c389a10b221f7c3d6485197a22874b908851167a593c50e89ab1273576c2f38939127a16743f4878b07ee2efc0a6965715f61fdc3fc87fd0bd62ed40308683103a3c8c3d1885f2186149c23b885303a22f2421585af2179214650e89ab1dfa2d8cb9085e7127624e449f893d039216742ff87e907ee2efc0a687f70ff21ff42f58bb5103a5dd43d1885f0a4e2c641d683cb023e2f24727945303de07b489396bb18c6411a40fc5970e3e56fa2a0c1c90bfe1502269c0bb0bfe00c426995bb1e8a207c0c48e6910a2176c92b84071f4205247898e2d2336495c20387170b2e14e45a58b770e62533c2c2874116ea10ac336858d0a2a5934a07844a9e2721442ed92571f42052438b85970a72263c4c38f770e623c8c2c287411086115c66489a090a33ed42ed9257080e3e840a48f831c5a3c4c7bb8e351e462cd442194cf10a22cca7c1c98f1c6a25fa734cf45103e2e044d693b1128a3e840af818924ae010c20081490e2e17c42cb85390bfe3e0c5b387310b0a1d04215866d235a191422b902120ce2edc28b8791179610dc7348f549f070f147db941922bd3d164d589e1179e2df40e096269e6753ecb2196271c5a210c0a485b1080e3d1c9ff875c9c5b0304a7d9627108616bc40a8e2c9e2758ec5924943944235745a144d3817600c44a195bb0bfe14e43a781c90be2174423d9257080e3e840a48597103e062479985db1e8a3e747c185390b2e1d3c26985f11f3a07242ff8f1302b60f0cac8958b0b0a1cbc39687311d0e2d627cec1c90bfe15044c34f83818238b487681d09e8b3ccc2ed977706660a144bf835b0fbe0fc48a687ff0b1a3dec4d08609299e14344d34f339f42207c0c481490e2e17c43a785970a7207242ff89ad1e62074479187f917322d9c2a0c7310a813cc606080bf1786581458d4f2d9daa3a1a789c3eb2ede57ea743c5391c8a17bc72bce6d2ad1381e0788fe69b331cbc7cb8e6d21592cde29c85af08f6546c2e849479eaa1d4c7368f972899250e4d589e1018217945e789ab07d6056cb9d8b5a8fd30304b6792fc8f2b1c7c836967d1f45184e2de81b92835157e39885970a723bc4a30428589a60ebc38f81c90a7217fc3a782850be2495c75c8e46817707f405d437da82a57fa1a0c53928163aa2122c3cb0b223faa062c5e52ea502ee1be80312b761d5cab080bb048a07d40628fa124ae010c0a487170b2e14e42ff83410e6206543a091ad08ca191487586848683176c3f48e07142a3c8c4219574818b3e840a487170be2165c14291f9018a184c1a08d9913e50d062ed85a713d20d6c1e583f10ffe3decaba42858e9e07241d792a71cad09160fa83eb143a09141428b7c848b28744f08245166e2d8a122ca1d1902278205dc7572ac2044c5e781f51f4205245e185e501765d345c040bb943e3e840a487170be2165c5e18945128e250c72b8b4123ee47e41b4813901762d9c062c731207d02ee0bf83cb07e21eb43fb87f90ff6157c2c887e11e463e641a081d1033e090c12280bb018a1e5272bc5ff0be2072429c8fa124ae010c38b859706e644ac8ad8ea728163e5c3178e438cee1d0271ccfef1fd1381e3f48f7713f536667a5884d10022014b258b208c272cd450a861316b13476274849897e3101c7964b718d4a5d1a1bec1fd06f9286e7878bf11f0d1fa62ed8f4b0b4e210cad18b4a8b4f0d8c8e9437d83ea123401895bb1c0e0df450d8fa10292287c68e89fa86fb38e429c87171f42533c2cb814906fa176c7a5858f1082210c422884d103a3c8c7cc88011eee1fa45b8437d8bfe2e04a7a8bb71eda16443fb87f90f5a1fb440e8f2316ce3ddc7f68731032a169c1be8585163610aca138d989c7312344f04e078be612342ff81c90e9e45fc4f085390e2e3e8492b94cf0b2e391496b8f551d72120489591f72882004409e8f970b0a597421d4dcd8bb63d2c303858d141d36665db8bcb0d9a51126bacf231eee42745c14d1d8bb65d3267ac6b1246d332e29494ba984f179cba64b719eee068c5a54b4d97022f4c8c68b40961b3a9c35e4a1b8052286a4f0c029179d19662f086589217101c48549338a164ed2490c571219d242e23d84c482fb05f419548a385c23d8c1a7935128b20a2476a9286849b0a24143862f00421cd41264891875a0f9a447c16304660ca2445c383070e0d4a42bc5a52b4e083a41cc13b06ad0b061d682c09067031c4d247df8796261a3cdcb6704862bf23c3c50b00da4892309c369232d152682285f6823b0d8c1b089dc806300c43bc811c85a70b4c67a4541ae6e3f42189c17300820b0a0f8cc2b26de35d208ec03103e2047418985a50bc215042c38e311086213479188011eda1524398818d0c260564a60885711ca45347fb83f715361bdc1868ab5078606e477887410e9e0d5cb5a8271214630046a68bff158e1dcc7aa95008c2717842c38aa90a970f3c8a645498fa245322a0cb4115aa06ec1e793e91fed0c4e08e81f100620c4c2f085410b0e38c48a68843109a0f1c1e58f231cbe20045928b4b0c26) (ReplayFast.packedGroup 6 0x533c4d68bb709a6112c27e8bca8767165c2f887170e621d04b3e94dd24ae10047d0870f0762581472390670cee38da09ccbcf16062b42075c0672b7600c406480eb076604e42ed8fa102921c0459090391e461fe442194c12c8a18246648ae7130e14045a9904f16b91c062ed8fa102923c5a09cc13915522abc71a8ab48273176c38b8aa9155e0d6c2d38aa52c0a2b1c28687d10271169e7d0814907ee1fe43ff8f231ef6074466480c71586533c56343b38e022b52075c0c90f5a03aa09cd13f22bd032638c81390b4e03242cb85f11f42495c9208fa311a259f40a4816907661e443c987b30bb658dc7bb47b393f61f7457447938bb6273caf28ab48f231c641d782e10f2220fa1d9cfa102d205242cb87191f46490492b8ef121d60ecc0dd85db1e4a37321d9c59711a23e840a485db1b9a235c42183b31e461e4a064c1390b4e0fac0648ad1103600a42ed850d0c1221344008b7d07920fca064c1390b4e2b4450e900307860f240648b7c8b4f04e42d387b290273e5c72147dd86da47522d3cfb50b4e3e840a483cf2006176c78b89f28b4f3e840a48fb5155e169c4e747b382721eb656885db005214343048841021e38cc5b1413987d604e45e7924104191e4638c82e12256581419586af22b6085c33b958082732f3c56a8fb502711e3e1b495dd10a51e2e4d5962700511c065b3958516811bee34d94d10b7241a47c4469f893217f4b3d465582f60da478d463593d256144f94541a0723c8c42194e303c30f3c2b081e089af05944c144d38a7217bc28f847f2ba63d548ec84011da10fb62f381bb2e8a07521bec3cf27a10cfe97d976a848b1b349e741bf8b2e17bca4891f723f204f4abe414daa4e332209cd73513dd047681c81e11e4615848a340eb959a2d7cac28b3a81770d8c78e406789a61de426981f9006202ec269806701d6047409c89af0e62065473d83eb170628841e3814d07762d0c0a7836907da37b43fc87fb03de3c8c7cc8d0303a204540cf414d8b3a1c7c96a8fa3080e19b422b83f317721fec03585910a2e43fa09cc9af170628845b481c106c605fc1e283ed0fee1fe43fd87e11e463e6419f90111f7e2d0c5e284fb1771047626980eb006202ec03381bd023a06f41be83eb0bce59fc4fd87e916ee04e41dd94ed164904e64838731032a39ec215859d0e3e574496a8fa31f0e05a4203866d16ea01ac2c8851708961e444098b7b10021e9421b96c4823b047409c89f324362e6209cc14d0e3e3e7c0a48c26823b27ec08e871f027106f61be898e829b50543fc954d0fb904e62f38b4b164a04741b1814f0dee0fdc6ba87f8823b24145a5890906c6403c5bb814d1f0e2dd2075c03117a200c405d89ab09a603ac50e8b3d2c9e0da449c40eb806202ec4d584d300ce03ac2f38b7d03822734b518f6d2e7e4fb45df87f9016e17ac28e973081d728748e489ab17922df428280f1139a3db49dd956b0ffa2c6411487a315450316a9e8e3c80cf07e442880c5023a019c51085e713d2227444d889f0bd259fc29c81c90b3a17fc3f48a151c8a1f7c5078517037a1fdc3fc8139103a3c8c7a38b370292052c0aa8f9f0dee1c2c3ad875d1d0e1a8434f85b10e861d1432a81d72e2a1e3c05c8a19000603ac85c41bd8bfe072444e8d9907ee0fcc1ad83c313e6065449d4139acfe22742f387e9142a1f7c50785170a7217a47228d9913d2226c44f859d0fee1fe440e8f231e8e427459b81d11fda07543af86f70c6a1bec05e80b9037a1a7c7cf969b002204f42c28947085610ec50c84d70caa03ac841406790a20474062967f039217fc033894b1686053c1b483f72cae1fe40358f23177207443ef80c11789019e0e485ff00ce04e42a0814f06d206fc2f3878b0fd20fdc57c8b590ff2580c77841bf8bce1fa4aec806b176104e62ff81c900ce17a4b3f859d037e39142468539048a04e429c8e45048a391429c81c90bfe1e2c1fb95d90ff201ac84e8b53124a2bcc37b819507be251c2af4245839217fc1b48b2111d61cc449f406780ce15040a782452bb6053c1b185e70bd216741fb878b12521fa4b2b87f70ff2157457c8061103a3c8c59b868303a23d2408a8bbc8a83179c3f48b34848b179c49487e90b222ec2033d67f00ce06fe78794410fbd019e246836300ce04e60a788ed11d20534599406786c6019c37b975c80cf39142f4967f0a7216747cf969b2882004409c813d1b3216144a3843b0caa0d8c2f383f712521fe43fd85911e463d1c84e8f991666248c49388531fda1d7c38086fb033e06fc033411d8e3e3bf406285e92cfe14e40e4859d0bfe0914510889d13e6179c3f48a151c8a3e1c6cc8a0f0a2e1eb42a0811c8f5b0fdc3fc977513ca0eb46f742458e3e3e7c0a485e90a7216741228b6911fe179c3c587e915ce2d647228d990a831d04a5186792db23a1a122c71f25aa101c7cf814906c605fc1228541178a0304288849b0ff23ef22a0c94b0e3e17a42ce8f87177201ac28b8eeb0f66039421695c1179909161b1871f1f3e05242a085e70fd20fdc3fc87fb1e465dd47cc81d1048a2c4a2a0c71f1f3e05247c3836307ee24a43fc87fb0b223c8cbba8f9903a22c3c122c19f075a046c6f740c592aa1eb44bf89af111a17a4b3f8539039216742ff8245134e0d0435280c5130e065457d89a121e24ecc736854095f7))) (q (ReplayFast.packedGroup 6 0x467c1d148d988fe032487048d580d601b44ee48d1ae2247b244fc3fd2e45226e06a96d6911b049c8a548778636469a428c7512db11c263968708907f04945a8481b8bc23bca3f9c8cb14d5135e2cc84d68db30b0c36c47dd8c4255ca32ec6150cb91f46a9b94928f67178c83c47ad8afa3eb21d4c3a92581199e1ec86668f3317f49e647938bce2d523c8cedf08ed1e3e71384188e273c3c1928f868e1f01840cf46ab8d5610b2380c7510e250d66010810310d507862f485930bf614e48fc969b155a4f140e5819103c21cd41ac46358732174226ac2e7210d12860b48982885b179c06384a127c51026b8a84371da10c5629585e90a7211fcb8a9397039640549fa8ed0837b179c7918f472b9a3caa064c5fd0e6a513205dd52f27c502869ca92fa80cf5244b684065879a4f92018c0c900ce00c405d80a1085a1c5c03281bd2772080c4d741bd8dee01942f38409040606f4a4e8314881317ec38d86f70e62063473d85e90a72167420483ff02760d5c1c98391071e0e04101958b058910262f485390b3a0f3c1f987f9213a052481893ad1ee21022244c59d0bf618d2216c0bb0e6200c406480a1031a39ec92085e90a7216742fd806707d63e7c96a874102ca057cb3e8457235a1094342820309aa51dc17c86f307ce3b34750855f2ace48a4b8a40a1814200c40648067017601943bc81bb14420f3cb1a433f9ed2025a050c067019200c405d80650376179c21686f70e3e1224b9a89e9113e226c1e793b92ada052c0aa93ed07e6461c0c180a10ff21e047a38799067d122684e837c885b179c01880c92cfe019c05d8065037617a42ce85fb1f3e4b540a4804303aa1ed4791810f0ff210b4380870f048a5a6c8fc813d1f0a55f2122caad0e6214e47d1967d09121e3c3428e6d0c5e11940cb82451d3d1e3e8d6866102ee344c8394489a1d619e4244470fa76e27ea244c73105c22ab4244844e8e034edc44e4489832e091c1aa442d8bce5d22032c065085910263648c4480cb1cc4032818d1cf617ec96194dd248217a429c859d07d6122437b870b0e3610240a492b9036e080c7b88f6908b2311404c86c90c220f9ca3b83571d1a0924a80814522523a6ca3846c98b3a1cc42fd818d036e3da496194dd28ea3b440108947090654042e8835507260d5a204d09d11f61fe49208ab507e60f0c204818d0e620d5c2f385fb258653742ce820312de1fa45638ea1049218d674384d71da112263988065031a39ec2fd92c329ba17a429c859d1f3e4b543a0866d2cfa119424496b889ab4b0ca6e818d0e622ab47438ed11d42091c1c883548913080c0a4896f1586309c28b8315091210dc26a44d38bce1fca032c065085907867368e3f0c5d019646b81e100ca1bdc26989cf029e2aa2269d09d0ff2273c4028aa880cb0784b3f87310bd214e42ce85fb07d63e7c96a969b23f2010c09e813f2afa0f9c4e780651de2490ca5184d3084a3d54b8d44d38bd23e7cb4d91f9027a0d52032caa9029e0da446a88d90bce2a6c20487f90ff63c8c7a38f991fda1d7ca32806483c3235c1f581e1041112264b78ac32c3a2b2a0f0c59d0bd21c7c7d1967d1f3e05a40a492d52cfe1cc429c85fb139e309c55a8aad03c21e542328677032e3a7c736862f048b3b4424441e1984e2ad42f38411158609140f08a9a848b19b433c94a31d0e134c3098acb0f76217c122413982ee068205dc0c90062019c05d813929d6080c9dc898689ab167472285e90a7217ec0b281ab1da2251a227ced11d0d04e65578139085b1de456b41398bd256d42ce842d0dee2aa41ad8139040625ba09cc5e70bd21fa41fb8877158e1fdc3fc87fb0b6216b440e8f231e8e427440781d70eb6052405b869d25723c3c2038139158510b62f385e90bf63e7c96a8149080e080c4b787e9158e2aa4208835b15860fdc3fb87f90ff620747918f47101e184c0e88fed166e02dc3af869d027303acbb88aca81d7145c21690b909aa045436d844e8177032407581390ef202ec5b49585168502ee05d81bb16421e3c31a43eda7921f7a05dc0bb0c6904e601880c901d61de4a758b690e3e3e7c0a483ec81d703243bc8067027200c45578aa9139e2b5c1ad814f0bce0fdc49487f90b223c8c7a3909d15863fb437b8f8701d5150604890068273019c06480310e3e04e47cf41e186da01bcaec413982921c7c55789cf15ae0d8c2f3892907ee16443fc8ac31e463d1c7c38fed01d74b2c3af40318062032403380eb15a24ee410189aa81d72b441e794e902f62872064d5bb00ce00c406480eb02723e840a486c90a8207822d3c4652d0907860f08aa90e2e165c39887410bb63e840a485a7156a3ddc79187f91086102466486831585169e2cb87170e621d0433694dd1f42495c0218401029217c438783b3154a169c1b38a9b21d61a0c33c91231c762b0c240851319925a9442380b7017e217c265896f048a147c56541e18e023e842ed814920723c8c42181e10c0d1c067d09257008653e438b85f10b2e47e40a48aa90f261d3c4e783690b4e3d6455283c307620e82364c13915aa0fac3648701271a3e840dd814917021cc41f5947705b60fcc3fb87f90fda3c8c7f6837a8e030ecc3a785970e2e1cc43a0866d29ba06ec7d092570086101c0a48b1b079e0fcc3e487f90ff615842b28f23101e4f8c0e88bc31e62) (q (ReplayFast.packedGroup 6 0x53c5be8d1a959b07640a78b7d03362b345d8c16f1a352b360ec814f01d62df40de819b1a360a5c86590db10a61c6c72286c11066369c9238ced00820c0c0b5814119c5214e14b94af248e52b48dd442d83b203ac5be81bd0efd07860d491ba837b1df40de8031166106f63be8bb10efa0a5c0a7819b006206f458186c1159a3e4467580c7172d06f621681bd033659fc0cd803112322eac55e85e70d4e06eca7e885307861efc44094670eb62dbc37b81e0885b1df42168bb180622e942d78baa959b0a5c5818acc885b1df40188b4f175606f41af8abd1fe606ec2c886a710a62e3c21687bf172e2204a538f86973305ac74f963c96fb0ff40758afb052e1de41e04b6397b204ea152c29705492d7e28f847f281a3d52509c6a70d52284a59bc141242d2c0e35386a917292b363608d38854b491c8dd940b1d2507660758031159a076450f8ba90ef62f4c0188ba9168203ac10089ad0f261efc440968917860a94a5988ca854b2f4c0758031175208044d687930f761e8c05f88ff0dee3e1c5db8517239507663be8031140a1de45708031166206ec14b8bab0782179c1528ba502b207643df888129650a9601882a517552b8601880bf16a90a962cf85fb03760a5c0188203133202fc3c987bb0f7e1f4c44086a727aa5a1c152830d0e86249c672470f968200c43be8b3081d703ac0188b0b0efa2c6a270cf15215503ae27080eb0efa2d02075c4e10efa1dec5e9870f01d606eca7e88530f6a043c8558ae105920b3c16a8dbf1b164d346bb4ae18e1e03ac270877d29fa07741d5932e932347e457091f689c31384075870f00622ea44c8848895d7393c5c7499180622cc40dd88530f6a043c855819b0b5e2e943df88810bd253f41e1859d190a03b45cf899913221d6c37b969b23f22b860c8957c93231a743528b9701aa5dc2270c0eb0e1e00c45d48b31169e585c244c779175503ae0758b1b0e1e03ac24484e11322287c5708b81168207749978b029323138424480eb0e1e2644570c77b17a526465b38b410fde2e02270c48901d61c3c2708990889f135c22744e1943e1dec10089ad01da0eac1ec818d2afa0bbc39883570b4a2524a0881bb03ba2f4c97e8bc3186230cc67c8ed502761614086955f24f210bc75584e111d219fc7094991891203ac3878b6707560f5cb91478f9da2008473693368d930fec6f6448995f603ae3bc80ea883b14e43c740eb8e1e1df40188b31091203aa18ace450a5617a429c859d0bf60c5423f85cf1cda131c4a38435083a4c7a1c2c38507120d4a244c031140a00c45d585e7040626643f48489172e2dbc4c88ba52912543a244c5e70062247448c81bb0fd22e5c2f58991174a14e424484d71c8a0f0c0768cf30f863c8c0ea81491e1e1b224c8c1bb00624d3c57096750ac22cda075c99100622eac5a787ef16de03ac6d3499187762644075c031175628145a78b5500620d7457783d70062179c3f48b97030a247448c859d037641743e18f2315c207545d2814909ae546c89e8ed101d526460188bab140a2d3c4c88aeb16ab080c4cc4aeb830a0f5c5754b378f862e3c0ef910b01ca393c5cf4aeb8062179c3f48b970376456498187c30a2e3c8c5708b8f03aa48445d240eb8bce00c448e89190b3a17ec0dd87e922b22e5c3e187c50f8e17ac7918f4715c2203c41181d503ae2e940a48539258a1f7c59b8f9f2e2a101c5c786f7173e03ac3ad499183ba0fa2387c70f0ef600c43878779175125c6575897100de2642575c06b00d22baa5a8c99900d22bba3d4c1e91c911c3e3d4877d0e1e2d02474ce6d11d12d360a481512922232a387c7a90efa2f4c56687a90efa1c3c56a4b3d816e4cd259dd5151f4d2c662f791f895c70dac1af8ae28e1f2c6c38781fb13591c3e2f3814f0fd22f0c2d788cb0e1e2e045a6903714361bdc3dc8bb72ba6203c7cc859100d6145c2038945a18a3e9a387c5af119617bc72285970a7225244a285ff07560f6c0e48d990e1e2d9c0ca83570e6614e4796470f929225140a7835f230a232c29c85971c8a17bc58c8f8708221bdc385909d1cae1eac33b870f2a8d2c66089819b176e01ac65790e71a5924f635289a68f532b343bf8031157a00c459881bd80622eac0de8ba50b5f162c7a141bd80622eac0de80310b5e1cc40ca8e7b0856179c018891d1232053c3f48b9716322e3c2c8806b0a2e1ea45b78fcf11f61ee437b880f2baa4b523d4ce450e6206542f485390b3a17ec0e4893c837b00c45d58b4f006206f42d7c1fd133106f6018814f02fe0d7c2f485e70fd22e5c58c8b8f0b223e9c7ea87a90f561ebc2d785b1103a3d1c84e81bd10221d7c37b80b70d3a4b54bb8840701d62e7a58cc031123a24642fd8a1b16de07243ef47338e660bbc81f4b178a361b52568c031162d2b365668a1f15a22bea581c18d07f655f4b4f82db23220c3c2694afb80622ea2579c03115791226398818d1cf614e42cf85fb06a60d5c1778ed500ba1222568c1f715a90fe61fc8da6959b1df40188abd03f22a8e0188a0494d71cd4b484a1d9d3e4ca2483c229076e241a4f7c2e10581273611682c2927f057417190869277328c08a8cf89273071c0f94833817e20ca493c0df0bde349a492d15b058523b600388ec92473e2c74c4907ad7a50fa13ec6cd04f923fe3538fc90f2523b6241913091d3) (ReplayFast.packedGroup 6 0x14e472287df128e29dc27f8a889f9f0df47d68031201e0eb452286a7208a28c47e78a5b28425d8c1f9905f8b563e527e7c03112ce403c1d68a450d4e167439882e120be06347e7903106aa145c282832514ee2a2477882dea0bf403c3c4904580620eb452286a712ce07e477e89c714b640440bf83631e8e0fdc3ad87fb0dee3e647df8a770a4e1c4c547858b034e4112807c03112ce298c807930f1461403e01883eb0eae0ef48078966a08b417c520500f806207e44e385eb00620fac62283f30fee1ff440e87a310be403c544811f01e2149c27f8a76a01f00c480786c72086290411482810cda1a0c373851714ed410e1b69630a01f559ca2980e5125629da1becfad0062410c1be40a19e8e0284807504383fa28c48198203138d40ce0188a81184305ec2f183cf261216c43e4437d8b3a3eb4018837d184240cc5188a8112ce271c2f186a50a223f3c52d94212ec63e541f94fcf8e6240c40c68325062e0d4c7d183c30cda4c4c1f94c2187d6066c104837d1f5a00c454089670d4a144481a8a5b20223d1c8028fcf25f62a3c2a18c20a06b00c477e956514c540660ca87310b3a17ec29c96330f2a1c7c18b8eef07fd0df67d6837d203240ce018902583f2271a80ccfad00623f9c812900f1102200480c4fc99f922562812cfad1fce00c480287f92033201452850118ff259621bec03106fa3f9c807888110024efc518500f80624bec5288703151d0df60188fe714620df4802c031014214444b340a18d4a3d1c0508fcea0030fac7fcc19b04113fce0188a309fdf00c44b34feb806229427f3c0311501398628b8e609fab101c7e7c8151e8e41aa7e4c22513553ef60188c269f6f14148454fad8ef23bee0188a949c2b5c54088442d82a2179c0dd81d50f721efc41688811df610b2706c7b90f7e20b42164e05a742543a65ec11b1979365e0bd858f214d0b2e7028e150596365a65accb51c193be63448ef89f57237c2974125824a5502708c14305e538367088cb7088e383237ad0210dea38da5d9cbad176534767d58cd4880b100c2028d1c9f5733e408b8db89ecb1a3c7b2884a9f3b003c8594f8580120bca7c1c46900721a1498692310cb93d963a793669eb309c43238e0f9c1e4a627a4cdbb1b4e09b46514e2d9c5a328a12ac64704e208ec0028041206209527a2d6ff2279383e330928f00ba383a7a1c6652a0d3cc630a861724da094a796c0052c253c9614b82909e3b04bc8e84f17814e0aa45834e2d9c5a36e278ac43d0a693c4e0278f649de700dc9984eeb852e0362760c0531ae93ade2de96509ab745a436a8f0b2192356a74dc239046e185c8d14e938b2e168474b4e778b763ada734c5bb21e9390e2de91369c2f06240f94e0f80b6385a6f8c533265614d2433c64710cd315e9748c569ad7412c04e804f00a6168433e8469098a17142df84812495357e34886d08d27196c36a86d1224e1a4c86088669ab7198c2744baf8a2e2eba694c47f24c932d66948e0f089232d2694c443088a32e2687cd291ab60c046874d2985fe0c2c6944c9b9be235ac64d826d1abd37c66f8826704d232e26f8cdf104d632ba128c251049e1854002823a9c6b093c128800f254538ce29c96a8927724ec66a4e2d823233e2709c9c700d629da0dac1b5035e16126fdc6951cee4c8414a4def801e001c04d4dcd9d325a9c74b4d758bfe57da69cd08103e534b61cd86f305f5349e01b92a49a273a7c1aa4073807a01142664023804601ca681c099013a16949fc4c7398e631942a18bf899db10f421241078226041a675c2a91e1904ae026812a933714644cd412b825602624cdc50d0a26266a672c957136601ac51c4ce38cc240ca631c72f263529760788a6894a7294c52e83d114a931165378c27878e298a529c3c70796294a5e8c6972a392ece92d8bb30a122eea4fec5091349274e3668bca932b5c045c0495392a627f403689d292db25b407680f7132925b64b680f115712f3e0bd8f3e97931b345444bc18d1e4da40718294977b3c242e84ba792ce030c5404b1196222e9a4f1c9e32ca61aa453f49e38d4e278a5dad3691d812b8e571972917812ec654886a514f92c463528b9295c71a9c3528b10855b3a2426284cb007e109c30b82ac928b186431286bc92171a5c3aa45e5806217942f38b948e1f34249668d148acf477c26484c50b8a487a21fc40700c20d9419e8aef0ace401c21f8b8e8b6701ac2c8880f1f322512216c5371036242c2d941e182fe069c0d08fa715de01848318b8e81d703ac38741d9852e391c3bb9513237103ae07581d9037a2b8c5da819b02de17c414b842d0eca1da40f097070076130425794f925a659ba0f0cbb501d60a5c57181d916fa10b49bc819b21960782429c16b29f24d6a216c1bd03b2066c0b785f121962df4075829710a63e4401d94f9085a52aca57813324a910b614b8c332372516c21695bc95c707640de819b159b1de43bd821090a70a5c9689247295610b63a79512837b2df40ec80eb037a2d045be81d9029e10b40cd8bb0885b07640cd8bb52196165c2168b7d01d60a5c1fd8acd0d823e44429924725a2186438d93dd20f6010497a87311efa388c7e24acd959a10b41fd81d903362ed4a2090e501d62df40de82971bc23914a578853025e405409e81412afa221c39d828115fa2b8c9354bb583b2)))) (q (q (ReplayFast.packedGroup 6 0x296ca10837c885b2c2c5378b4f157a26642508ae1030a06ec3c987b50f76043c3d1910b03be048c5cf80e50a2e2baa18cc1f9063210b2250c65514dd0c660c6806503620c62216c3f503f21df4308860d085a29bc5a78abd13322dbc5d288170a6e1e345cb442d806226a45318a3114b6070cbb043f58bd256d218cc3f506310ade15b84c487eb1df41f342b7856e131a18cc7310f6e0c64b124325957600c45154179931200c44ad406580ca0fd43bc8178848b4054264417982f207f4306860f0c221b2c3be832500ca1804075842d075a2c2c1228bab00ca2af40328b0303762e5c06386ab27c62e943d9858b02a2196443084f7171e101c9d28b9e848b2eac55e85e70c0203ac1d6848b0bf606ec48c843f174a58cc38f84a125aa052443981d50f6a043c12294bc887f24640bd81bb0bf214dc2c58151220607541e187b91e463e6441681a11036101c21f8b4f0e620b847a794590322065c80a84c709921734706442d8c0203ac3be817903fa183430886cb00ca10b42f28abd0fd22eac03293930bc11fa60dd887f0f7a07543d8c14902a23d42216cbab157a4e4c2fc842d16de38145d246cb82f21df40328203140917863af86a5172d07860dd8cf303be0f0c8bc41799bee1df403289990c0203ac3bc877d00ca07841d68b0b017e05e406f86c1160633720bcc0650efa1de45d580650efa180407581e10bc21b2c77e8325169e0d9457786111cc22e3c34195a10e2615fc5d28eef0dee05e22f0c0650efa3cdc36541e18efa01945b7877d0d961de41de81e11076180407580651756179c9c987e9172e17ac3088563174a58cc38f92d50e26052420387b08ac7070443885e10dee158c37f8b5100d623fe7788b8e8bc314dc2f0815116aa075415b87b50f7220dc416847b22ee206a41dc1f900ca28120f0c0651e6e1804075877900ca0784b19871f02922dbc3c4c78925aa101c30080eb0e262eac3d8cb8f206e145c3d847898bca1e245d547b18b661ee20f0c06516de2e940e085e10b16054443881d50dee1ee47cc882d1036101c0f08b4e8d9701943be8a6f196601943be8a6f0d961df47fc46ff8b16054437cd623206d1b2e3d8877d00ca26643be82090c1a183c308832500ca56d42f387e90d960eb455e8ba5172e2dbc29b878d169e1cc4818818d28551b2e2f387e92b6a1d5c17e85fb16160ef448b891b157a2e945cb81bb11fe1e4cb4386ff0df21ed43a18747021e3c640bb8561030a447c5a78371062e32c439883850fca0d5477c8e0d10761b2c6214f19923224740ef910b01ca2e7c73c85730ada058c2044e0dacce42c45864df780ca0fd21f6c5fb07d90c96032877d14de0c94659c60116f928769908a1c996317840a4856703aa101c3dc882d202525b63dc9036864b019419284898efa12223d8c7790efa01945d543258efa0c923c6c1bb0bf2179c3a491170f863c8c7a3878d03ae40f43af43259e321ec40328325040628140fe852b0bd622462f38abd037622445d295d10e2605245c781d50b225012448c17b0bf210b40a88fbb1ee63fb2192cf190f6232cc0328611064a3cdc4cc8891075a2c2c55e8b4f0f2606143da810f297a4562448c3e5157a2dbc5a783d3222e37dc65887c302364022192c7310b3a17ac3ab85fb1e6e0824a6e92c32c7206348188163064a0c5c1a98fa306aa19844b6955111220ef42b38385155a19046158e5692db19843988eef1d5e393c4b68cf69967066c1048f190f621d5c032861119660ef44cc8efd161602fc7308b4f171e05fc3898e0d174932ce3088f190f6201947e78999075a18440328b6f169e05fc7ee8ba519661c4c5c74fdd82a247f47dd4fcf875a179c3988b6f133207046598b8f0e262e940a8817920561bdc7778b509e3301945374cb38a2e01ac6594e0d82a248747dd4b559c1a3f723d8cf1900ca1df45cb87b114de281440b8b548f632e5c2f186a514de06ec3d883ad1616031c355962117491ec60dd817b27261d7c43f87bd0f6207547dd81491ea358cc5d24f3783f2281278cc0650efa3c64795c1fd15793c663be80650caa0fd23e4c9990f131fa45cb4655972e179c3f4899887eb1df4537437d830a1f221a9c31706a501967d6875700620fac2fd837d00ca122c10181fd117e271c518817b0f120eec1e08a5106d23cdc547831514b6508432a83f1037216ac2d887f90ff61f7c7a38f9914ee3d4479543158062080c4e38a5106d203540fe8a3102f622fc18a8a8907ea3c64a4147898062080c4e381fd146205ec3c48fbf875a29141e787c89e7f1054af047c98d4e0fcc82f87c88f1300c479f8a6280cb0df47d6875700620fac7e783bb117e230452889671f7e28c43c48a5b284201941f981b90b5616c43fb87f9021e3edc7a3941f15121d7407286f70e06570454747898b3a0df40188fcf1f7e1e24518896707d63eb43ab83c1077617ac2fd8731031a0e14308818d0e6200c452888c1117e0f3c7c083f30b5616c43fb87f91f6e3d1c544875f0eba11fc34e86f70e06132c2628aad0e822a3c06b9401083646b472b4fbf87d63eb43ab8fcf07760df40188a5112ce13fc52d835b03920fdc3fd8f99204a0d6c01888c1117e17ec8c2817f151e3efc3ef8a7689ff072401888c1117e17ac2ce85fb03f206547e889c701ca0da41fb87f90ffa397c3d18225151e) (q (ReplayFast.packedGroup 6 0x3d2c72a878883a325ac5f98fb5075e0ed464b8b6b0b0e06242ed83b7161607d40bc80bf0a321814421884d1e461e940e895ad0245325e64b81c117e625ac7da85db076a0edc585878b1c62210c7918a0912d60ed44cc4c9783ea2fca3c4c1c10bb65c9c0ea900b0f112fce4b583b5075e2dbc371c96b076a07042ed8a051e96210c79186e303aa402c5d24bf188fe147c9ed91d920292456ae888ca917322e40188914979f01bc6504af395e628c25d5c03114c5020e04196cc973b2d344d34939a1f224e41464a878b0e2a1a5aacba916a3018c575c03115252b8677d8baa956708044d74a8782a2246a515ca2b150d2a36522891713c92a1e2ec8a63156a2c240dd85e50f3a263c5bb8989145f08044fd4a2b8bb2298c58486a70bca263c0fa89fb1e96210c7918f47237e1d7c3ad8b771353256c7f649898376478c4218f232c5640e40a495d1005125ae1fe88ba92cb1bdc38f92c7119525065a6894092b71bdc5a6491baa4e4f0a48bc1c10bb2163c2f08f4b1ca64c9c4218b130dee3c8c5a681d49177018c3bf46ff94b61bfc5824891ad6626f2438c96b0bca2aca430cd211b9e150c6ef483b8b4a1d0437b93268ff7086c54f886a8fd31754353946b1c611f2679e93108f73176479747b380de144c3398fa88f6314e42cb813a8f3b1a9c063850d280517e60e185f88f1b1c7cb6347898dc600a2386c70d21ad1bfea6a94e28df306ec5f946e383822fca365c6a70dc51aae2298bf1034119660a48167207205d446545e58bce179232ac5d91bca4c422fcc3d52add1796b2288431e463d1c7d945e1a9aa3d2a270c1bb09c112862508ce500da26ea2d8c0c10d4a5be226dc4db136a0d6c4db456382923e84a0944ff82923e846ca44db86c60da452344a1833601a4672448b83624932244c731031a0d5221fca8700622e72216c6cd09b50e2e3398c968647014c73c43158e72318a15bc32327dd03d639786d081df013c0298e7a81433e748748d3880cb47cc13c406380ca07f415b8ff300c5019607a87790efa0eec0318031056e03bc03280610716028421688bb117a28bc4b28a4f1fa20da407283f70ff61ff47cc87a3033e04840a98511151a0c5453f442d80ca1df407782b700c60eec1c580a100623fcc4b38a5106d213fc1fb842d150102860188a9500623fcc46088bf12ce294452d918520222a3c0508315150110b605087f881eb1de40318031056e03bc032838b01ea10b47f98efd152a59fc01888bf14b60c548089005150110b63be9633029203bc1c5806300620adc03280611fe610b4529803114b60fcc1b195d6885b17a42ce85fb085a40643898f9c81eb0e2c03182b700ca018407a8ff31dfa00c45478a5b0b160d8c0bf901d07ed03d60318031152a1df407782b700c616747f9838b0062019403088c1117e298c4b38a8f0e92177c2c5843f206a1cc454085eb188a0fcc9e387f90ff61bdc7a3880f1f323e8c3af866d24a21a7407a8a770a4e3bbc6b584c8887f00c45298a5b07e60d8c0bf901c877b19b47d1438b81de0c64031433f8a561322031c4890efa018c53743158bd216747b88539039217ec72287df1b323e74760809680c718045be82b70efa3cac3be833f056e018c77e8abc80c70cfc18a877d0bce1f243be82b7075a2c2c55e81c900ca01842fd899912322d3c05f817f123a1ec40318ff50b62145c21f8b8f0fbe2e9219fc33f056e1df4795433f862a0e2c3be86550efa2dbc2f5877d0eae1cc42ce9393077a03bc03285fb133218442b18ba50a723dc450d833e885b1cc40ca92e52cf214e47b4881e87170c543ab877d00ca01844cc8b6f169e07040bf843f07162e921f6c58b02a206821c5d6330e3e05243c4431581de1df450242b7856e3eb41c585e102f60adc250842d00621df403280610eae0f0452890fd151e40cc0188a5106d222fc0bd848b062a0fb4a108a7707e2164480e44a1856e03bc25083188bc310b43be87790775128615b81dd200110b61c5842d1f5a0ada216c17b056e00c47df82b700622f3c531438b856e00c407789c6863300c44e342b78ef21df4216877d14de0adc3be83ad161603bc0328061063226641c58bab037628145cb817b0d5610fc5d2438b8efa0e2c5d5443f8b1658ac0a8962287171df42ce852b0bd6122c0dd83ad03ba019403085fb0bce281448c889102f610fc5d283ed2c662e3c0a485911ee90c660ee811304110ade3be8a6f0efa0eec077806500c22eac5028b6f0bce05ec3f491c70dfe2e5c5d287132c662e3c0a485910df103be3bc80ee856734646d983111a9503be1018319094203bc159803103f228c2159c03112ce00c454a93bf0ff200c454080a18a220282077c4a1006207e451884a10062259c03286110efa17ac18c83c1094200c403080ef08fe0adc15980931c92514c23488550446096c52042b38bd618443be83190782019403084a1077606c4077847f056e167c2fd8feb056649741c4838b0ba215d429c94c285670ac41598dcc81df03bc0188a8881df141407781210f3a0f3c7db44a186321df4216ca6f06fb1804075431986fa00c418c877915290df62448319840607e418c83ad0efa019403083f506fa06347a783c3085a00c45228a3112ce2a3c1f986a70bbe3e547c0442d961629bc55e899903761e4c076943486fb10b40188a451462) (ReplayFast.packedGroup 6 0x2fce83f8b3d0dee052416d832c967b07048ce87490ebe2cf41bf402b8c0200aa245c59909152f86014922e918f00a44634405880a47ba5edc40523e1136e01884da975f044c5d74255a4fa09525bec02916f92e760cb9430911f00a44474b5b80524dd25a4c5a119952cee6b18f2c962f00a4933432591960c9257dc26f1a4d2be67da962e95cb00a47e549f980523d8a4f8c0292afd26a60148be0865b00a4196433180520cc2195c02906550ca60148328877f00a41df43c180520f021dcc02907710eee01483ba8e131d2c384498b80524d024c2c0292631228e0148c32849b086c12643ad875a228a4a3c5fd128d26062ba8d9892a300a4b96492988025a2a37dc6170df5102620184088fbf17ec3ef4921802e3ba246ac0291af923360148bda82fb00a40be48a18a7e455a40cc5ab10311fae3a98e3e8fcf15ecb5d47dd861a5bb23e6c72f0fb91e5603193048c5b165c3ca462b8c5618b2371c5792b15199e03192f8876b2144891874086a749e416143178a364132156c519076d00ae3bd802a83a300a40a481510662064e38f88ca813b06543338fd0805707440158b1d005202740fd8a210b1e3d2c1b788451f3226bc5b4831702fe08a419881491f4e06845dc8061076902762ff802907ba06540fd873106ae28847a5836f109a211c3d2885f135e146404e8ef104523a845dc8331076e4334913806b02730b54652409d8a323d2c42687a5108a3e644078aff0f6201a446688cb22ea48945e685f70f6603945e28e4f177100ae0fd81d10bb600c4014802b013a163c7a5836f108621147cc819307b60d4c28c813902fe457415686e303423e9c03082b7161e3bbc34190630e5e101c3f5931b220e3e1ca4046e38a323d2c423885f06de00a40a48b4d066208a4a4086c101be03045ad86a52e4a33c209ccb050272018403482b715cd04e628c83db1e9621343d288451f32163c8ba922501ca04e45ac4353805225ec4c3817f06a608a43714353930e0f6c1a989770e27090c80646e386624e6415bc3db04520ada1dac6831bcd04e68678b4d02710ade8c78ecf056d064e7a588451f320dbc2ed8029032614641da817f22ba1b8c5848ae904520cc4195922f02921bc47d38eef16e91b8e7a588431e8e0dbc2c793fb151a246c8e3932d016e2d3434e963f15f10ed67a588431e8e163c5a5891b238e2d345ac41939e96210c7a3858f131e246c8e38b9c813b07440fd802b005202741ed81c9282222844aa89e50a32591442688470f4a217c1da8229076e1b1c3668a190c7a433c8f58b470326121c23f918f1a72022c29a463d81ca3c7c76743b78dce1b94336869d05024aac16143b5ac8a211c42f884d0f4a14644f983db13ba0d4c12183b50d8e1b3450c83b705aa35e21dbd72f0242285446a948e876b426c3738a150ce6283c1d7cd81162e35ea1a9cc15049e0ade0c990ce855b0f6c156409d93f600a44f983d12e4500ae2ff802907ba065477e873106ae00ac7a5836f108a203c7cc809d056e0d4c1148ea11de20cc40a490cd1bce19b41d7898f16ea01ac59d43af8a32144c4c543538bfe0f740ca8efd0e620d5c15b8f4b109a1e944228f99101e1ec446585f7131e2ba428c80690f6645d491288cd16ea03945bb8e4f16f50ade1b7858f0e6200a4543891b119605243c687b104e20cc204eca8d161100ae1ee81950e620d5cabe8efd066617fc4f2809d04b208a44fd803100520bf46d38d4d06e225543f396450f9a210c0159008813b00c404e425193ba090c6bb929325323d220e8c1fb056e07441ed83531442163c7a5884d0f4a26bc05f851904a2048c072806b219e160c1b78eef17710dbe37b871f0bee232a1a9c6a70bca0d4c7a588431e463d1c8df95770eb626a44d343538bca255215bc2b706a626bcb2f8b8286a717842f2898e856f2554b2f85e513f109462ed80bf0a3254a20e8c1fb00520adc0e883db055a094218bc5db144226bc8ae8afe855b17fc618976d182a24849b7425184a23d2c42687a5062e2b944c2966505590c5e2f2898684a327c42f2895083a307ec15b8297005207441fd889f2eda5b6c949929904a2326a0e8c1d1130217945a442b7852e17fc018833307ba065447187312afa0d5c04ec7b1013a232a156c0692b5102763d8802905fa30c46d3813b0b421cf439f809d1b823d24651836f0fce1f3431e8d4d10ee3a5c97141d193e617845b4402983a2018c0148a9283a3018c4b583b500522bea0bcc5870b1e2702014c17912d63ed401482ad006207441f942ad805225ac01883af184d05e64b583b5005230dc01883af00c6309c1f981d11f420524156817904190ab601889c714b6163c494417992d60ed403181950d3e08444b585f10a721cc492b859702f21e34232879483a31ffc7bd8e31151d05e64b585f30e624b9429c8fa10b2e1c4c18b816106a61dc41aa8bf12e3500a64b583b514de07442ed896b076a0edc58583af00520ab4558945702f10ab64b583b500520edc585965f133100a6014896b076a0ebc5b7402992d60ed41db8b0b03821b8c7da8029172e2e942869668805325ac3718fb5091a00a40ba86e312d60ed41db8b0b0382176c0eb80b703aa05241568fb5091a00a40e88e3110822af48b68b4e855b16944b585f31f6a0edc1d7818d0e6240c45f78771026a0adc1568d448f13))) (q (ReplayFast.packedGroup 6 0x1c7c6b296391d320cc23c5c029264905d64219644818b24b40e088170bb600c4062892510ce1e2c7d094cf029205d40ea48678bb600c4a3e860910863c8c3c594291f411e2e0e08031166223cc3c543458a721c5c92b84650e81031649680c5124905d67918843133253ec5cb40c580563ed41a28867038205d40624317843a085c19540c58e3200ac2d28377031217fc88f832d28d2251c2ff802b031216941bb8719065a51a44628985102e0f8c7da87410e5a0bec00f80c50382176c018878b1c62210c791899903ae2824b1380b716162e5c71b85f3062d251e39c9040868b219c01581c1102e17fc3009241124a0d140bac14902e924fe90482c282eb176c0ea81750f150d162d287191f4619f4a6e92c30cee4084af6802920620cc4196883108be49f41a28e370b6e43ba433c02b06ee205c0c485ff0bb600c4a3e860910863c8c43389250e3226644a3897902922c2c1988229127d251e0e085db03a924fe2d2911f06620cb401b809900220bec29e872d27f1219e01585a50c02205c2ed803128fa1824421877f0e323e8c79181c110ce3fec81882750661219e01587190062205ca3e81c10bb618047fd85a51f4624fc92094dd0e6217fc9619031066220c4a618de9006e219c0f780211a0637c402985c517f631fc63d84e91906150c8e4492f8c06144c3399416925b07d40154925902e41ba47fc6db1bad23be9b485d0918b1cbc829481783ee00aa2fbd0f7161500ae3008479005608422d7ce3d05f100ae3bd802a8b5b01a48ba402b8b5a3d2c4228f9910863c8c2c7802b102e07241ed85af0bee2d0c4a5894d029e460c87b8f4116d22c7457f81951fa20eac53580e50e6623a430b822d129a1f4403091748ebb165c1ed83ab282259e43d845f78b5e11e44d745af902e16b47a588451f32210c791858f08f200ac47f85f7029e460c46d85af21ee590c37b88cb07b61d744978b59125a1ec458945f7805623fc40b85ad0bca2c044628b350756146401588eb11de0f6c0e485ad1e9621343d288451f3211e42ff85f7119614e42cb87b11642542456d875d0bde3914385873b2202395c49280e51c7a34e449ec287213d24964958121166601842089546918b14647a5884710be21343d28843102a176c06086a51a162dc4b9793df093e2ce436380e5268e2cca2fbc5191e9621343d288451f32210c72f858f02a217dc40d86f7080e2314590817f2a1206847d38adb00c2418c59948c59fa21cc4072892b02422ccc0348eef15b51ec61d585970a720f6c0e485ff032a1cc41ab87330f623b5446248ff902e0f6c2d68f4b10863d1c79184790056176c4bf814f11b616bc7f6875f0dee232c3ae893c918b54ac47448178b5a3d2c4228f990b1e24948c18d5d11fe00ac5a58b8307ba065446d85af102e1bdc46588c516ed249647f85ad00563d2c4218f470b1e2c945a18f8d123641fc4ad8b3491ff16b423c802b12fe35744c748c5aafa165c58c489d8a725aaa2d6c77b1442231449297590b5a232a3aec5970bde251c00e91f68b5b59144218f471082207440b853911fe0f6c0e484790056176c44e8a150bde251c37b875d0b5a1d0c5bc9462928f165c29c81c90bde39146f091f7031e251c0624a078f620d5a47fc9fb0ef623fc2cb81c1124a589c50a85ef1442286c507858d264e408c48d492588f2255247fc8cb13f62314479c1590bb605d47bb48c5805627a2316c13508dd13662808513140d11ee2868501142111e623c858f03f600ac7a588451f3211ec0188b3123062d3a23dc02b03f611e483781951e96210440e80310c5a3f441ef80e5025a040436a9673118a14048e684d918fe2e5c23d92d6918b00c4b3986d51656053c4628d3f02de165c38b85f123f255f2462c0310a1a2e1c5c894cf02de348a316c47903f600ac0188b311aba2dba23cc03103f62812197c8c51bd503ce34180912b9211e49bd402b865e03cc4798ff1192e00ac142862d1fe200c45a7462d82fe3d2c4228f990b1e00c45d285f702a21bdc6b981a115de0184114918f24560cc21dec02926b90cbe079802b11e60ef464b832f1545169e74c8924865f1c6401480310b4e3e8492b8597029205a42008919169e35cc5778229065e089c5f086f128da186477784248b4f1c6401481c11e9621147cc88431cbe3c8c2c7803119622d3c0a895cb103605fc6b981a1016e101c5778061225a418c5cb90a3171d0ef6479802b0bfe00c40ca85a7077a2dba2d3c7310a723e8492b878d0c5a05a432285a6877b03cc64b802b1e96211c42f88451f32203c4218e5f1e46070438c802900622e942fb81512b96206c05b8407225a2e5c2868497077a428c47f8aee877b1ecc1de8b8e996300c45d24aa380622dba3c4c6170fa10d4e06a8352877b1ba42d083bc844f1c643a5874d17c2448c118822681e71e2447982851dfa32c40158aa31e96211c42f88451f32210c72f858f0e3200c45a78ba502fe054440d81a1080e01848318b8f0a26428c22386e901e62e5a316c7191de21cc497285f124ae1a7c3c6862d083619e481088d4996300ac0188aef192e3d2c4228f990f1223cc142802b006232c40bf83651f762e92658c03100561e244798ff1169d325e0158aa28f1300ac0188b0b154623cc3c48b6e91e700ac83742e585ca23ca61bc0f10a0657aa613c22f0661) (q (ReplayFast.packedGroup 6 0x45bc68690a72e5e02e4030804b16ba05dc0c08b591cc6000ca29814910161b1c80986330dcd0ebe1b788cb0b0e176c3038841021e45ac1d7445180da19cc497925308a10ebe1b785191196161c2ed86071082043c4218f230f26531442687a51cbe2054015890316a603b48e5916f0b621e9c8bd80b700c22d64946963f058208a435882e90fa10ce62c385db0c0e210c7a380c10d4a341cb0d8858855b21c40f085db0056232c2c3836f0c0e210cb99884710be20541568ac30a322abc078842f0672043456343398a32176c06086a516e25cbc24f86c726450436a29851b1c9e1b1c6d5912f075e0fec19c8dc281e3044c0868acb0daa1b340788d00855b176c01588cb0b0e0dbc30388432e66211c42f884d0f4a211440788151082207401485150bca57cc5528acb0f022a6c11485b10c7a0ab456386c708fe4cac277918f270a10ac03090df04f11e0628a85db0c0e21343d28845101e00ac03686730f0e45ec497845128ba2b1a0f0c78103c22c923c0c8cb0b0e176c1b786071082043c8b281e10dfb00ac55441e183c22e0c3c086fc83c31bf443881e10bb6232c2c3836f0f02181c420810f28bd1e0646585870bb642a41b7437180520cc476582ba83c3232c1b7883b11c2063439883330b0e176c30388431e4606ec48f8029109a1e94420810f033600c407690a703c224144848183030214648b791cb00c202dc05c911f0f020c6c3f291bd06e233da470c5870bb6181c4218f230f262c2241dc18d0e6200a446585870bb6181c4218f471e4621043f6950d12361bdc0a4883b065a0cc488f82db167a49f237ec6fd0f3300ac56b46fd86de232c2c385db0c0e210c79186fd1e8e21043f6802b154a1e6455a48718c0200ac1b788378226082a37ec1130056176c504887086df1dec465883703761bf41b7902f135d0dbe37e836f12fd20de01586fd12dd1fa659c850d0a262cd47278b328dff043c0dd86fe828f0344065814725dd1bfe7178b208dfb232c37f8e3110863c8c1b782010df91bfe3bd836f1196080401585471552475c56b46f99c5e27ca32cc2e102fa0f644fc89ef0752006c957454980525c321bfc037006a0cc21b7c5db1196161c1bf836f0cb238c42a48841021e06ec71789868cb300ac4b7436f8402232c1b78e3106fe161c2ed8549119638c4420810f037638bc71888431e461be44f945499086397c2a48841021e00a417083d922ce41cc398839d03c205f47a780e527ba065c69883a904a6187c37f970886df08041b74549843a085c0be436f86de00ac32c436f9196161c2ed837f0a92181c4218f471cbe3c8c01589cf02a20dbc7f687e91ae62a6cabb8083154a0b04114881ba1420cc23f4c37f0a9200ac55745499196161c01585db05c20f647a986071086397c0be89cf07b20b84a2c89a90e6241cc8b38f590a911bfe1438b608a6f05b4194437f91960dfc29b86ff03762c94817877b17051bfe29b802b156914de1bf88cb0a6e23cc100897e8cb31dec56b453786fe232c29b8e31108223cc9d089e88a6f232c01588f315510dfe1bf85370bef08044c745378ef60dfc465802b040226bc4b7950d1c62196437b884109370cb43f682db27c1123e5b487990dfd0dfe3bd88cb00560dfc24d8e31108a3e644218e5f1e46210408788e10b0e14dc2ed85f5156a27ec0dd817b2156054440d95cb034203947f680b700c220dc09b848f0a3e2dda24dc02b093638c4420810f15ae290c510449b8b0e1d2471887e9151a210442187ed1e463d1c3cc437f9196126c2fb837f005638c44218f230b0e14dc55a89fb037605447f6913a8937232c2c385370056070424d837f1c6244ec42187491e462b5c37c8a2091c3263c4d78a8712a90dfe46588e116ee161c718837f1082210c3f68f231e8e1e645e248e1919623840158e311082043c55a8c8513f523862c3802b0bb638c442088430fda3c8c7a3837f0f322b5c4c48a208f3300a42ed8bf312350dfe71888431e8e3c8c42087ed0b0e238451081c10bb61d2448d919d20fe1d7c0a486f7065a0b6c1bf829d151917de5bd849b979a2a1c50c40c582c6309a015c02b018a261440b8031124a1c5c7d081492c8a126c4218b971e4658142fb402b818a261440b85db00622e9449285870a321d3c30288431e4600ac598815917f6422458586f7076251b47f18b968057261428c85db0b0e1814423885f109a1e944218aa3130a205c0188919124a1c6401580c525da00a43a78519123a07242d2818916322e7c2178a1112962e5c3cc92250cda018473195b308e92c6640b8031186e381c585946d172d2a8e40b80311232249438c802b018a4bb44c285190bb6161c302884710be21343d288431cbe210440e874f039216943008b8f2be62e7c551894b0f312a8e0188b8f0e32044c33686730e822bbc2ba965b172e14d458c8d910bb91e663a7851902261804b7186e70d3a1b1c89587992d852616015881700622612062c0c5102e2a8a24dc02b29f6143c060849b10852fee0ac90f689371c5c24d4b7982b2428a58cc11300622c2c06f80bf19b12b6e31186270da25c4224dc5990aae59bc0a484070935284621785f30a36393c7aa8105020614fc01080891e7d26160fa899892f3176c79945078a0e48024a5c91d0312039408281030042058c78f911e925b059c4c2486782ce) (ReplayFast.packedGroup 6 0x3e5c42887410c5e19b432e867702ee0154934813709e21824420810f22b24a3437c85db0c1221147cc880f0b1e35cc0a68b52816717dc23d871f062e165c014853900560ba417388a31a5a0e649b780b3091e45a419885d1029217bc360849f0cda1ce42a684170c2e19f41488def001e029c0cc9247026e38cc5898b0f09e210ac2c685072a622114423880f10be444c225454d8e3e0cc40b483170b2e00a429c8127015a44cc094812d1fa61b6404f8bac893f096c9468db4882f17bc2cb853926de00ac39c8417052218bc00781991999105e0b481490052176c30f828b0d2a1a147e98f051dbe01ec76e8e4b248e04dc0bb8ad9162613c43048841108a20747cc84172722277a20bc58f262e068413086a51afd02ce2cb853911464dbc23d839905ce34b417485f70e3e0c5c014802b050e0a2424d8331029205a47e9849f1c8a449c0598f7d0b72105c072812700b203fc026812d058657843208bad04b64a343d34417a24e06ec01584170e82096c2c1857f251a017c27787cb00f62eb44eb87a6882f19f432082c3016e04cca9884eb175902ce72285970a72153432284170b4e17443a08133024e521405945f79a6204b456d449f8b2e14e401088e91f2e10e43a08e330cb619dc02a849f2ba63df435d85b9058613bc05b8bad2a61127e21280d51d720b0a24dc28907320ba438f83170b2e00a418d8233046a0aa4a4885590b4e100440988e888f71c7c18b8597005214e48fa839d1efa3e2417482e71146052418d936f08f6126c322940b237250da24dc5970a724dbc8fa8f8902923df402181bb0056126c39793eb0e8246e4336865d0cee2b640bb819900aa49a4587858d2786453c4208845016e043c4078f99026e13c40a686f8893710048fa8e6d0c5e0e8c2e6849f0d361b54899849a893f1b042608f870f0a5a3a24dc4010daa1a248d48bf1084911ee15c82bb016e04cc06a81270c9649649ac9531229e13ac2c7847a891f0c6cb00434f85c20d3c24780152705123e4fc8289050e0b8438083ad06520cac0b481610e4e350a1d6c9f9050e26a40149411046608d474f83ac88a713148d084c682eb039c189815587b20b841a789a90a721c7c3c68f59065503a6291842f21aa2872073c0e9170603a4189859701ce0c4c0158ab516ee143435294d710863c8c7a390390eb61bdc0a5c1491faa1562074c0e701d2052c5e28155135e464ca7d4155829603a4a2182011441053603786aa82971e64074c0e91746039c0a580e701d205342c78f4b27fa055442088430fda3c8c7a3848e829b05340aa814b8296450410089a682ab163c6ae8e5316690536189871f2482052c2c78f4b123621040a4849a8297450450a40e98382039c01580e92c4e2b1a074c0e702961bf46ae80e900560ef20a5c31300561c7c0a5814d077a03a20a6c02b0b1e3d2c48d884102921fb419682db236239020a5c3130e3e1d240e085970bb649043c680e90b1e3d2c9fd891b1082210c05b814903a21fb47a38559065a191c3af8e99008a1a7477892e1047503a601591411395039e2fc8b83093e17e42fb814d062618cc0738f0f1f0e052437b909d02e9039e2cb81bb0bb624244828b7516961464b2296950b1a06144218845214e39ac7918f47101e03a40738b7b2072075c44e814902aa052c08a86131b0a1bdc20387b90eb6114c3a287470d4219ba319c633031a0c4c2cb85f7029a06ec2ed851920c918ce2fb81bb093e0ebc2fc89fa893f17e424f8b248bf317dc5d1814c8bef00ac55a802b15ae053418981751e463d1c81b95c320fd127e1899639005605343008836829b05342fb814d15660c4c50d82010c6626821dec20112dd05360a683130bf206ec24f8b83131e27ec06a858f02f63d2c1d790a7108a2c940728f990e3e3e1cae98b4d16ea0684030806f026e2ba425983bc893f127ca218a20893f0c4c50d849f141e18ce2c6891b2b864c9a2fcc02b156a2b5c24f89ce8bc3165c4c845b197b22d8cb7a8784893f163c48d895b264d11462088f87169214a43858686829b0c4c22881bb029a2e0c4c78a2b164a0ebc517414d829a25ec58e8201151905361898451029a2acc98888750fda17e20a6c313029a127c50d8942893f127c5dc8a211686144cb38449f8bb64c4448b887f27e2283a0a6c48d0bb658e438f95d113123e1c0a48a21029a283a228c02b0bb62ad456b896f11ae2a9498885e110fe273c7bd941d0c062b0a1d7cc9d1e950dbe0768cf286730044b3043138ef6012a156c5db0c0e1bfc42041e1a82e181a001c8cb2eb2000a025c8cb0006239446580032eb21e62001c00316860ce446585870bb6000c30382ad10821bfc438818d03c20f64001836f1196169439887b707fa0d5c17782ed0f9a17f496185a529e206342c385db0c0e210c7918793037621343d28519009645bc8e58b01166a018405b9279062606da19cc8cb0b0e176c1b780030c0e0ab4420881d021e343459c42ad8dfa000e465858706de000c156802b0bb62b5c3038841021e45ac5b442ad90e25ccc0f040c18a321142001c2ad10e2000c0f0404b8a32161c2ed86071086205402540038bb6232c2c3836f0c0e5ccc420810f075e45ac001404b81821a948a28338800714640dd85870bb6181c4218f23123e211c42f884d0f4a397c420881d021e240447e80ed2396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2772060c09d01820b3c04e80db15350b3e0fb881713b1036e2f3809d15fa2b9c3388976818302744d98957146a28f40fb85d90ce2288a04ec3fd0efa036c16783dd032a030440b85ff0c66232c04e89ad0d92054403483dd032a1cc41ab957d03ee17fc3938bd71942324409d88770e7e32641348ca8813b205c04e80ea8b6b168446242cf8182036c40b81f7135a1b240348b6706ca32849498147943e1e6c8068b6681b7082c06080db028e0b3c26bd32f2e450b3e1ec8f5301d5051e06d820b0b4a0304075928316ce0fec3f78c3481b7082c2d280c101ce0c4c24d80db031a0f6407981470c6616d4a888bd881b7082c06080e706260fec24d85390b4a0b3c34d8bd901b6106412d8e4509ae17bc39d8f890fea3e1c0d596848e4f01447838afb2a9e412c91b46c9902e07dc50f45ad902e03aa1d6c3d515a503063be8727075a082c1ee89c712ce2a54549858f0bb24f0c422880f138e163c0ca85ff0d9216b407281f30e6217242e68357018204ec3f1c5a114ed1f3628c94d6875b1c9c3e68966869f0f64079834f05c20eb40be88ca8f9b07dc51880ed15262a5428c94d710822134087881d0f4a4594686917b14c62a2453b85a30bfa0f640c687311ea618cc82383570f9a3abc5f647278e4e07fc1028a5b12ce271c518874706ca0f5c8b587c51f321f8c7f481a68e4f1fa45498a5b12ce2a542ec87268fd307dc3f44837943e03a44e748138056272407489da8fdf4e0456a47e98f0e2a523f2c0e715f91f2e98595ef2b311efe5b489af0bb619c456b47b98a2e45ea3d3c9472b5d1e1e4b38a5b152628c42ec867080072b5c56a800314611e167c291e08f03039c075475f946229443f78a5a8e8f090c52d47458e02296a393d15d138d1c061e88a628dff2dfc1e88b648dfb17342de84c7056a131237cc50d15011b6627484eb086a3c2a364c9c715122f2490a46ab89662c7a34dc1cd0d351a8654086a515291a6e00b893c8d0f13d4544466f9462296c1eb86c88aab273c5579197155110669498bd485a3006c16842cf8b320d2416742d1801e001c00b849e81b7106406d82d08a9f140428c8960883f47e476491f688331064b8f40db8bde3f148fa925f050e002406d893f0c920c521a4c8552b3e4cc42aa800924be3f12168c5990bde3f14168855902ca388c99e893e85a30b4420f803f06290b4606d893f0c960c52167c59910aa1fd42ac8fc502ca382c711425181ce0c4c12880e8855b48e46984251831a0eac31985c10b8649cc16883a2828f03cc31987310b6a17042e1874106ae0e8cb3e8c1c81e70bbc9b640e9805618041058251037603a415683af13e60f5c07940e984a20c4c07380b307560f64a0885f70b2e03a486583490e76153c8808b9881d31cc47509411028e0b3c37b870b0e3617e434e866f0eb621fc7bd94d71992140450780e9143119be0dd85db075e1f2c8f18d97108e039416a80f710be1fa437245f9a8220afc1618287051208ac3178e9f14d50b3e39885970ab23e2c77892431d320c52128c6010056082c07383ab03760b3c15683af04a227ca156c0b3055a163c4f442cf8626039c05983ab059e05241a486f70e7640e484e87bf10862204a6b875b082f1b846dd43498e62165c1ec83ab0bc21d042dd85ef23ea214c14480410076566c16142cf81ce0eac1ec8313016617dc2fc871b0e76105c1a482cf021e21047a594d70a26283a1a4c59707560f64a0880d513064d5c14382891d3e128cabe42cf8e361c2c16786330b6a4b14a88954506290b3ea0881bb02ee065c8ac81df028e0b3c18a95111de64df47e282ab069235fc12f96e0882f0eac1ec873b0e361c2c2cb94110cde55f431982ed0b6a544420b466f8322105c42a8ef323b518ce3988a068bf31cc42cb83d907562ab42f085591f161d047e291f510aa1914176821505120c540688d4281670c4c05985f90c27059c2cc871f10ce123c9d585831ddd123e198848f065917e618980e70166126e0b380290e3e56d4198832d07f6126c8fa454d9e1e283a283c3d7160902ce300802b0166082a24fd4112b0d11ee8b486c509dd105e787831501a204cc0658edf025e11da18ac2b905860a2435d41758b1e05ec7cd91e2829b0c6c4918558816705d4059814d078603ce0dd85db0f961be408788410c06535c50784f101e50536059817501060c4c38f831701ce165c01481bb0a72176c2fb814d073a3f14b9592bf065a0cac0b0823129460e842e181cd26ce479c34a847b0e8209fc2bf884f09de0c5420b9718862b06ec2ed831488f71c7c2cb8f7d062e06ec29c85db0d0643ac5af8417882e13643048f5d0df1105e24685db1311053638f83170b2e00a417482e7029a105c23d827704f201e48f3867f22463b44a51828b074511ee38f8597063608c4a488559084a43ac9bd441791461c7c2cb84170896318c3a0444b8e72198412b805b00ba38ca20bc71f0b2e06ec2ed831b046209c413794910ab21d04931857f062b568427886091082043c37c85db0c122104087902d0bb61824420810f215606ec3e5884710be5c943538b04829b08a418a82290e3e0c5c2cb8029076a490c777861f05120d4c8fa906c81670fec189871f062e039c2cb8175005206ec29c802b0bb611ec2fb80b31f8a0cb41958f7d029205a4745865325060a1c14482a91fa6) (ReplayFast.packedGroup 6 0x3c472285ef011608046f085970a7203549b083490e620f6407985e10dee544416183530d3a0fe4075808b0402106424f8b4315fe16c40bb8882893f176c40994b51419106604582070402127a1a4c37501d60dd4078808b040210645108f4b1082043c1a4928d204e2a6220fcb6915ae0f5c19d441986ea0f560458207040215521a4c08b01aa4d8410083fb0b2e14e41ea873b0692106412d43d59c8a17bc6f085970a723e2cae991f7083e215409e85c12dea39b21bac0f10bde022c1008de101aa4d8410383d507b203cc2f0951105860d4c34e83f9152a2a4c2ec837487f310445a443d587aa2902141c3f9050503c60458207040203c4465866f1c62293451e89c3152228b4381836b02a63f1a337c8cb152a18f64218e5f138e089452845f98e3e574a2faca1f10e62b52032d22b02da42848db853f250608a495f873d0e7601922d6c009003e0504689458999ea0b0a2aac0e9106e2aa4557835f0aa9134e07484d286770cec51044d3906e2abc3898a9a893f03a441b88db155102762ec89c714621a8404e91e28937232c50f91030005110629f819105c60ffa1fcca63138e21ec52843db948207c652d89c70e8e0d940f843d5938e19bc1b58365148d0ede50f8b671ebe2bf21baca77296a29021b8ca63138e5694518436f87aa5c8a19ecbaf133627f44cf43158cf24cca172c67904fd0b06460831312910ade2e385c1235a408213eca5100562d02045c77b011504362cc8855240a4cc43fa40bda6a6043204ecc1f2991022e3be827d01160b94105809d0efa022c13e80bd04524acc433804b17a509f60458a94817b1df405e808b04f902f60458bd305820f6405e820b29e2022c01588bd0f620ada05ec09d05820f641d5808b03ee0ab405e8bd3056f022c15b42c185820c5219dd00315ad0c56045820b152a0b9640b8bd28583022c0fb8bd30f7e2a5215bc313152909f613e828381ce2a5213ec0eb15210946527804b167d060e5da82948303221c7bc8d3a81171df4045410da63619fc18a40b9ae56114c1ce40a188061004237408b8116043407380a10e6202740c08183032a0f749728a6b0f0200a411482e50172094437b873d0e3a2e049de96770c5e0a0c05b868f057109466f38ef106fe442205cc2290052039c39883570bce1a0c39d82730662052405c898d16e609f44fb41838302022c08680e7013a4cbc3c0822917020dc40e88a1e8303022c08680e7013a07dc997878104522e041b8814916b60ca437b82db09a50436050810d2e663bf4105410d81420274045810d0b5a082a086c3d9075607dc15680bd01e3012c07540bd831a29ac3988ea10f6e0bb412885a5282202f41408741010e1c6c3c740bd8f6e0bb4a08867f0e7639b44188165093d02e63a482832b6240da050c08b0142039c05c8029132a5c8a05cc08b0f02028605e80b90116179c07883ab013a0f6c15b8061282207dc0e4822912922d9c50f81d102fe043495f833106fe4284050809d04521a0c7c3931b26a62542086c6f70e3e41f446540f18416027405e82290172022c24d92b31196179c1d5822915aa26b43f78bb703760dbc07685170b121f0c3e3939b1cbe1e8c05b82c10c7a0ae41c78cfa817b02e4075808a8173022c189802b0172126c10540b981720eacb9140b9811600ac1d5809d04160fe4015819b076e00ac2f3825907d603c4557890111fa03b428c905b2b56369c0c18181017a02e41ba40f187860c4c2cb802b0bea0f5c4bc96450a3203c456388410bfa5db46d38c2f021a112c137833d06762b0c6dd8ca30b1a11021fcd2b300560edc2f383f9037603b428c93770c7a33e21fcc02b15522b0cb2688431b4e35341868fb8876f261c1eb896e85071d240e08229005258fc15d80b705064ef48ce86f70f6a0cac3f6935e86e3464447d82db0dee0caa177c43510490b3e4e685f884fb01ac651413994c6271c2c7932681b70cc40a0832a81172a4c4b3808b01b609f428c819507ba1cc404e8ea12afa07dc2ec8a6b29e223044e38a631c561d24421884d108e3d1c3d2885f059e00a411482e3076e04e437b8ef51ece1d641b8868f0d421e2c3fd4139938e1cc47508eef0662384c866813922e90b3e4e3858f14a221ec993932d11961bdc0df86a084fb259c549851929ae2104518810f22ca298a06dc08b013a0eac1ec87311d42036c0ca903f03921ccc7e88efd03ee1d7453582ed01ca232c5498e311086213472f87a504fa0bbc79082ce85df229c44a42cfa82223a4128878884fb3f244a740db84162a4c1d583d90e623a84156818d14d61edc176825105de259c3e6884d0f4a146406d4251a82208b4115878e81b728c48e5916f016e018416182b90d1e1f42045ca9312ce1e1c04e8a5b01161c040fb80db045200a428c8701138e22fc4608e2b1082213442387d50f4a217c13e83b70c7a2a2436383fb1c7a030446380050fad036e4e38a5106be0fe2045c51907560f6c3e6884710be21343d294111182036c15b8229076e18f43638bc901822d1c8f5808b1f85036e0fb89c7075629441af8da6818303042c0843710d5030641284ef0b9a34e204ec09d15fe1df404e80db059e036c060809d04a20f643f2425195fa094454d469b9e6a3e9a060c09d15fe1df404e80c10336082c06d82cf902e2bf206dc09d1481030604e80c1040a)) (q (ReplayFast.packedGroup 6 0x8040e8c0650eae012c0018a450eae019402588cb03a21f2453141d18eae07440fb80651196012c00188e30c7a38c20e8c75700ca012c0018a450c02082c03288cb037e161c3ab804b2e66259c32a8a62837f01944658757009638c44218f47296629420c8d2471e0646e20a6c62d08e9051e18e814c82735c748dc40dfa0f65bda063c58f0b1a26ea045cb1312f225ea032c065102e000c522806503ee205c09c8757018e1bdc9ea81fb0115031e1ee8731032a0d5c0fb85ff0b2e000c3a085e12dd616ec2f781fb124e1b041fe9246811721fc7bd85d9028d019609c800300ca037c063808b02d306ec58083af13c9022e09c8065018e06ec06f875701ce0f64045879d075e05a49ea86f7037e28520b4c5d910fe3dec3de8603207205242a68a14818f037c09c806500062a9406386f727aa21fc7bd8f4b139d037e03281d10eae039c1ec80df02d21bdc4188149289206420b4c0df031a165c00181911086213484e87a5029206dc10080612dca25ea06fc1bb0eae039c1ec85970e62037c9ea86f70e8220c43368149023a40e43da87bb1e46043c42f884329c615840ef82d50d95037e0dd879d0bca1d5c07383d90e6206341ab85970a72176443f8f7b0f7a180ca6b90390a0205240db820100a2037c064816883a301940018aa50bca0ef20c9c165275d06460019645040225ea0b4c1bb0f3a17943ab80e707b20634b23869f29e2176443f8f7b0f7a180ca6b903903ae14040a4820101be17f4227966a81bf267478789a2818f1a9c3ab80e707b217842f78ac70f3a031c2868818811706ec3ce86a70eae039c1ec85d9166a17bc2f086f70eb621fc7bd87bd1e96180c0ea921113cd0196032818d0b2e1cc429c85d90116037c37b93d510fe3dec3018a770402411c0b440df80ca022c35385970e6217643ab80030e8219b496e8a7704023e1c4b386c101be4dac540408b80062912032c00300ca1bdc52285d927aa21fcabc89c680cb04e43ab808b00ca0f640df40658eae01920b4d3d510fe3dec2a794d682970dacb7e41478f9a478c4a741398b2e1cc429c871f0f1a0c5c09c85ff07ba0654b3c957d06ae1614171805d0c663d642af833102d20d6209cc75702aa039c920834880071dec00140f18ed20caa041c1cd050e5c4a001c0f10106000a04ec0d50bde1142045c0e7138e0a0c04e85ef0271000e00183ab0116039c1a4408b8402022a078c00300c62df454940e994b60f4c51840bd8bde1fd2001c08b03f6000a041c1fb0115000e074808b040e2f4c05e80e90006022c103808304022b549978a1f204e1f0c7a38bc3238e2e0205ec0e90116081c56a8083037603c40458201040e03a450f80031d462f0c8718bcb02962d9c0a3902d04521f0c0e88f2303a602dc05e963e8297022c1ec82e113f241cc7e6972b269a450a078c08301d603a6041808b0402039c02580e901e2055420f40f18106039c0748003178a14340458201009628847a58841021e2b5c855833b07862534423885f10863c8c5a1814f2de2107c93b8aff2e4a02dc34e82cf0e162ab2074c1910106012c38f80e702aa4a0c0788f4b108a3e64421858f01160804074859700062abc563817f0a1a1a940a58d7303422a6c030822904ee112c6f34191810603c4045820100063d2c4218f230b1e03a45638aa90a1a1a940a78cd281e3020c0458201040e20da041c0830116081c549409d8b1e1a845408a630a1a4cb2041ca950116000c1008065938e163c9e1884710be210408786a1150228c404e850d02f65324b92939e8007022c10381f117a603c40c981f10006022c103932f0bce080403295d1029217d2032d32f0935000e0f8808b040e2f4c0c985e7011603c42fb81f101aa4d84103820100ca0f648ca82e102aa3d3c4fc88cb032e0644143802104660cac194873b006a010c8ed80b91416147c0be8829021e287c0018c851795019604580f10bee07c40c980d526c208040a382292c7e020c15c86b1050e0b4419583290e3e01920a3c08b0402081c9418afd069e14e42cb936f0116081c1008146869f232c0019381076d07c60c980f12506022c06a820101ce012c29c85970e3e37842f78e4502aa574c1a781f1083d0d3e9419361045258fc95f94a305724d6431a41f1811608040258539040e4dbc26941938116081c549808b04020d2454a85d9011603c406a9361040217dc4e3858f2786210c72f81f1045258fc15c86b1050e0b44195817d03250b4611482e905ce479ca4941f18b1e4a0c1a78a4114b607c471487e281e3022c10380f10f022a4c04580f10f0208041a442838506232a078c2d101d60b44078808b01aa4d841038201009637842f783530b1e3d2c4228f9906de2d0c0a7841f07b2178438582cf24f229ac1248177212e0b921b7c08b04020b4402585ef07aa0f642f086f708310d4e41b8a2085a3022c1038a93011603c41008353138e2a542c785ef1bc2165c04580d526c217649e188431e8e0dbc1ec85e10dee1cec3859101059e1a7493c875914d61d0c1688e9e86df28c42c793c3108a3e64420810f14b62944aa583d7217e2a24a4680610a3e51ba1a9c08b0402232c3378e308273298c09c83710ebe1bdc1e185e081e3022c100820701e21e041a48a6106de28b21a4c0f30bb22a52079c9c71462163c3038841021e290c53140f186ea) (q (ReplayFast.packedGroup 6 0x341264669801a19a232cc00d24f11956006872a8c7b00343ef4635801a207a319c00d130118be0068e868c5b00347cb4627801a1f9a311c00d23cd186e00691328c2700349d44607801a4202302c00d0f5917de0069580875300341d445f5801a55222f2c00d2a31178600694a28bb300347d845b1801a23522bec00d271d128e00684a28adf003454e4567801a4bba2b0c00d1d3d157e00687608aab0034891454d801a438229dc00d249d14de0068ed08a0f00348b04503801a4082269c00d1ecd127e0068f28893700347e94499801a39b224ac00d10d511460068e6e889f003471d444b801a38da220c00d0c5d00860068020883f289c2848a2488334bac6c483031ab110369ee9662880736bc2018dd8848b0034122440384c635fa09cc0030272022a200c16b02de010cb3743f980c64a6a1eec77112d50f562c0857120910dae17e80ea86bb27441ae836706d627aa1e9cab70062289a1e2cae31762000c0188b10877b00342be857700aa3b447408020876f2e1c5c584fd17350ebe1d78c0718be0c1c62543af875e300c60c43af85fe0c3462943ab985a096a1c5c5a50e81054e0a989c686f730e481d8bf486eb52fc5de42c19a8a10343ba82c10fba0c3c6844371a59e361c14e96be85a30dc46c982d10a8634521b8c29d20e90d661ac92ce86df00a477643599b420c0c6ef43538d521a9c5ab434f861e4baa1a4cc111826174219dc00325390a7e14f8ddf060e3682171cce1060e334216ec0030ef61b0216ac8b505aa140428289a485ab22d44d1851917750b466c68cce8583470c6ab4077806a512a009c01d00160064009889329ba01da15dc58f06d24922156cfe524e90a4639883548343068448c8031117d094610d821726c246ec04541a5857646e404541a187fa0694001808b0c52086c10b861d0341069647580030116086c10b91b9042e08743b4888683431af48dc419fac0a022a0bac6152405028673286fa812f16ec8ef401f801a086c54f401ba43208dc01e82be802b3bd49b886f30eed003600a80030036189c30d800d0d7e24c416a400d801a126428f8ada802b0ab448e400d85220944006889900622252006c291002a00344608149080200c40a8814f122659244734015910a00c4444400d8522094424c8401001a007c311861b002a025c04a80a1115a22941b68069033e3e6442281752cfe4e940b688af0d0a0e2a0bac8b91186163c28c8604814300540068251012e0254148803111ba01a40ba40978522094424c85fd001a14ec2018015034a018404b85a10d06028427885211172230c2c78605108a3e640d0817702fe161439888ab006223c20d2c291034a00c44678175858222e4461802b02ea2322160c29104a21264200800d003e59fc9d2816d121a324c28b890f0a3a32520d2c29104a21264200800d003e006c00a88ad04220824b3f859d274a59e40b688a9115e22ac035851706c605fc64a81a50a3a22c2148c25108020034313801b0c36000c06c82910582378492b86bb05a10b063be82c085ab0a44168c0030116003430d82bf1a8a00a411f42cf862603aa156c0311181094615681f903ee094215fd2d1057e022a141d5390c11094645c802b1181077e55a83cf16dd075e1e282dd07e21fdc3ff87ed1ef6094430341698e3a4f7419840b3a23a4d14198408b85062c6c04580b320f629140188b0b062605a43bd8b1d0bb6012c0ef83c316020b3c0dd811d160a052482e920d0f86043c37b8f231e8e21043ad81d729c6535c24a858d1626104458742cf948a00ac55241df948a00ac552808b016641ec52280311616012c5808507023a5a7c18583fd1acd02ce522803116161dec58e802b016505a6522803116161dec073408b850629140188b0b01160c4c58d408ba4ae2c7452280311616022c0fd820103be0b3c0b48aa4859f291492b80311616077c04581fb163a02ce0598aa483bf0a0c58d408b850629140458613041600ac58d408ba4ae2c742cb8a45059e022c5229257059e00ac58e85ef1b0a574c37b8149148a427442194d709e2077c2fe847f0ace131c34e80b72dba1d6a0efd09d1086535c0ef89690a062a820efc5e7213a210c30385610f8606ec58a81de859f06f4522428395a22912128c5ab0b520dea103cb93006229f20f8c03114f1074e2f8872083a3086c8cf41bf819a120cb57417d9daa0d520aac1551ba6376436e8dda82ab055437086df1bb9055647f8dd4829700ac07540f397ca2f8a032c2490add012e3bd804b01ce06fa025c77b02fa012c07980650bee0ea2032c0f305c201941958a950e3e0c4a079c065152a05f403281fb03a22d0c5108f4b029e210c791903915ad012e0e8804b0e620f6400182e122ce27e483989a902aa3cc441e8441047614da025c73103a2000c032860101e641ec91196e904723e9483093dd0b2e012c12889c5147e29d41b58bce81e707440018065163a05f40fd83fd01e6293c4e2814b147d03ce58e8b4301e62a64aef89da83a308040bec77b02fa06fe0328a9482fb1dec0be41938b32064a0bec00300ca2c742ed8799037626bc05f8519159d03ce1108d4c80cb03cc001875700ca012c52240f381e607ec0e840f38eae05f40e9806500961764079417d87b2019446585870bb2000c71888431cbe06fc17089f920e61964748817c83a7) (ReplayFast.packedGroup 6 0x18b414b8285095e120c253802d0042188c07e8136805b085c3dd864d04761ab43168297050a120c23f84a7095e17340fa8757091a5ab422785550e2600b417387d32e2500b62e687bb0c9a08ec10b802d2142019436a847900620edcb398dd688f3135452981ef1b69103e23c8a6e805b0bf46e092e31b6e18ec383840f1d7e00b466044d587c61a7a142c5f30bfe0a141edc5d1076b071c0e28020852f15a429e8720850b07d417e86ad0be61d5c2ff80fd245601e41968285052e174496983b528d10a5e07e801103920bec3758ecd265612346e092e30e0a472443488091a463afc6e842858b6210e45ce424f89aa424c1f14227842e17fc74b853903fa17bc3bf87171d265244113800f002e120c0e392d703ea17443b281bf0d9223f420086d504520a5c6f7824f07c60a141ed8cad1b92360413096da87b759cc01883da850b0f8c36a8da91b623ef4b3942279d2e07f4749877f0ca6085c2ff86070c3e240447f87e70eba0a1414b8147044e1c24572844f0d5a10e447d48ff9d261c5c2f786b901aa23fc73b8ae510a9240638b8e930bde194c10b84b311fa23fc42a802915ca2384006874091ff004411481f523ed23f629c84a525ae12cc74982170bfe1f9c3ae8ae5052e089a30fc2170c0e3a5c0fe877f0e2e52442f785390ca617fc31a80210fce08f40e281410d722144384854d11f61554aae861f094a055230fc1fd0efe1c5c0cf80d50d7217fcade8767052a0afa2a6c61f0902153247dc62d1c6523ce3f384c491e3172c2dd803d008a131a475d40b0d85151679c854491d3165c1a048e784c235da38ed3dd0e3a0caa471c9f9050e1582470c72d0e5e140c225877691bb16941c58fa32229123e2cb871f091e0cb41988683028d0a5e722871f0b2e14e40ca878d001a46b42d840d9852e0362193c297064d0a4e14b829285470a5c15148db852e5c2a1b7c29706dd236614b8ed280370a5c00d48d7852e4882206c2970819022eadb808a8107020c04548d5852e24e20e9c1d30115233eb4b808a91930a5c8e041d183a2022a04ec09d011516262c4808a81bf0a5c06f4191852e064237ec6fd0115231e8de808a8deb1bd404548c5927e022a247c297091d11ee14b847a8d571aac04540038006022a2d3c5a70115230e14b93ea8fb70a5c3ed48c1852e356a45fc2971e851b06360808a84ab0a5c12a48bd852e3cb245cc2971ec922d614b8c5c91630a5c5fe48af852e38d2456c2971e0122ae14b8ae291530a5c4a248a7852e5092452c297295d227614b8af891370a5c86d4899852e278a44ac9070115223e447808a912727bc045488d96b6022a1d9c3b301150936126808a8cd319a404546598cb2022a32ac6550115222614b8b0c83530a5c0d44885852e50f2441c297254121fe14b8b3a90ef0a5c94b4875852e487a438c2971d7921ae14b8dca90b30a5c583428f852e0a3a429c29726cd20fe14b883e90a3509c045484f9136022a425c2972de520f614b8920873f0a5c1cf483b852e565a41bc2971efd209614b888c903f0a5ca16481d852e479240cc2971be5205e14b936490270a5cb3347fb852e3e923f7c2972cd91fb614b94e48fd30a5c7ab4637852e18da3f3c29720f51f96896808a8fc70a5c91147df852e458a3eec2972a251f5e14b94fe8fab54d404547d3852e45a23e8c29719fd1f3614b91b28f7f0a5c85747bd852e46923ddc29726711ed614b93788f630a5c42540dd852e03722b3c56701151eb614b92f48f3b0a5c93e479b852e308a3ccc29721911b1614b86c48f1f0a5c8a5478b852e48623c4c29721f11e1e14b91b48f030a5c8c44775852e3e423b0c2971e09133e14b84ce8ebf0a5c786475d852e3a2a10ac21501151d6614b8e888e930a5c72d4743852e3a72399c2971ce9112e225808a8d631ac404546af8d5e022a395c2971c490ad615a808a845708ac04542338466022a11fc297047d0ac6158808a87630ec404542a98552022a157c2af0115035e06b808a85570aac04542a7854e022a144c2890115033e067808a845308a40454239852e08e211dc297047508de14b8236851b0a5c14646c3852e1b0a070c29701c10b0e161808a857b0af404546b78d6e022a35ac6b5011508b6116808a846b08d404542b98572022a35ec2970d790efe14b83be87830a5c1e043b9852e0ee2065c0cb01150346068808a850f0a1c0454727a8da022a35cc6b901150a96152971f0115035606a808a8ab3156417140d99e5a036429b80a707451c862aa87138c5a1d02193c32701bd1b66ab88a4c89c30b8419542e3a5c6232a164c9750056255a15bd381154d0a8e74d801a80e30ff4001808b2372491c05397031e0a038401f8127026636f467c8d1b1b6e328c6dc8071033a369a14fc29f05c50a8634a844083ab1cc42b08356829f0adc3be8201143e2a4c0ea814f0e262d020eac1bb0006022c3be8bd30d4e179c1008a1f10e613840ea80e5059203dc3dd8bcb0fa6147c23f947105460a8436c91271da627b2389c14902a22452381c77d0402000c0458a1f17a62a4c5c080eb268655dc4b2894110fd0ade3be81fb15a9003600682b683a300340e8409d801a0272060c00d01811bd600695548d9700349054227801a089a1dac00d07691b260068bf08d83003437a46bf801a35d234fc00d1a7119be00688d8849b)))) (q (q (ReplayFast.packedGroup 6 0x15740f294510aca526a467c5d72ae9178618b85e08303036c0c0454d8c2e153214bc317052d1c4e18b871280cf165c03345ad802e16b2445c2fd2d3921e61f58a6e878f00a41e348358cf220d21e8c3cb07a11e063c080028fff1bcc3ff42a184360a821b7c36f054d020e1d8808290db351415e47d5a3760ae2360c92d03410c5e18b81a08cdf17f433741d983b21f52319c6b50d8110262b984088af715ec319483d8a7e20f2161d2470585210645e8494894f129c19544a18226210401884a0878f0f1c3ac486985fa06f2431ca7500622e32430c0631a76221c0b7814123fd21064b889528fff0e6c48547fd85ca329c1f9c3f319190fae1f583cf15e50f1e170972a85cb0b941e34181ad3a060417888868fef05141964789815a1ef43c447eb8d7213223f0c53707491c1e3e985d08e0b30f461f85d08df30ff43b683c08dd722a46c294a88543196c15046d985c20ca2361c73107150e363e984ca837f0e340df46878fda04da31dc6451f05187e6ae8b7c85ff187c18682ff18a9187e60d83031809182e630830718110c8e02683228abb043c42087c710464cec2ae908c8b6b06ec2ed918b063d16c609782bc8a83000c287c3b10efd13e627c8daf1b420c0469044f989f2143c1808d230db6347a287cdad0db636c227ccda30db6367a26ac1951c21129e379875484d336a41348d4e813710f404d4479836208421ddc0030775103e5df89ab0a1e13e45e343d187a22dba1f9c11719110b9608c82e4878f32f467e41df83be0f1c93f426b9aa609ac6a543f1a97e0eba1e6d13908810f262fe93c0876f12dc828439f80520e240a282f2870b0e146888d71061e35821c2c3851a820c34697438586160c446ff437380c62d5214cc50d0a22265a0f8c50d0a0207c414c4351876e00c411b42998a1a14045c8422180c60edc04e80630532088427e8ac08533144c2808abe8443018c564809d1735070e0318ac51726027604e837707d60eec1dc8b5103860f240188f8112ce0fcc96f886d01ee175c544885115010276031809d15d5061601b93dd047d02761b98031152a02740c2873100620f3c1f987ff1ef638c46648a8f14ee1c5c7774185830a00c45204185975602743988185031a222c1c2837300620fac18f8367152a0ec43a7822106a21ffc7bd8e31151e14e42f8889d24ae0fe4604863705310dce1f587571175027604e835a830b06145a8435b8062296a0c2c319079e06121a8d4c1063d0cce753864b0d85061618f858f02f60da443c409d83ba0fac031820f00620c7c1ad8b51066629041a88185079a00a40d08fd923323d6c1f88a630b1a2a3c3ff83b114ee02747bd8a95209e2a0434394d686670c7c1ad8b5106a206141e6833300624c048af8a630fee1ffc1d887e11ef62a549e187471fd10d7e0af802086a30c7c1ad8b51030a0f3401883eb0782466478d83f11eb616342d587ff151e29dc7bd94cf0df2182218fc029063e0ff459843438fce133218fc0291fd50b9667e811519b10b465b6803114c10a1632686bc84a7181ca528020847308e46e1424589b626e4524835f14a908e63708dc4837f1fac42940c78a5617ac02f40658c9a236202fc4c9098e193424086bc805b07ec02f8779018e017c0168045007a07d40df80290ee2052c26484f114de2a4c0a580650296094a0dfc1bf14de08e402f802d008a495c0638245050a29dc3398a40850b011401e831f046e07d41178285149627041688804850b08dc8b98253909a200413e8805138d091602f802d008a495c0208239018e2a2c5398673147a07d411789c30db2285c526423980be00b4022803d063e495c0638239046e017c2f992570dd21a745498e690eee1bdc38c81f504fa271c7a68a8e847308dc54988631ef645cc5474237846e2a1427e8a72846f144c2808a70844f1ba491a860a818f017c016804524ae00f418f80370012001410b852903fa213c478824508e61a74326866d0cee1a0c227823906e61c340df8a53018d06fe018812b80562ea2063ca6f07e61ff43ff885f1ef61ba45498e310a022a0a016c05f005a14a42d080c702561c640df90710eb906fe294812b0e320a14b64864d047504ae3f38541046d031e29485f3042e17fc35c884f10a2233c0df86530b8a1204303862d0b6a1194367815480bf07f43bf402d844e085c2ff85f324ae07f401686b901aa214414284cd099239a42e285cd0902120c303805f0eee4cc439e849f1daa04d4172405f89e20ec40a58a6f00be19b40fa8c45018e29844e18a85149a0da498a40c786a2019202fc14b042e13c402f823d0c2a031c07e812b04a6097c52040c782961a7c1e181f507e61ffc7bd8a9300cb031c305405f842e181c11681f502de0d0c220812d00ca04d484380210872092c02f43438e1204b4032c1f5029613c434f83c3026a019453784db15260fc4168c0c7291501961a1827e805b089c0fe92570be6085c0168e59050a08fc3e686150c2e191c36780650ece0b4424180cd09990b4603281f5050a17cc23c84cd099217142e6812d05a10a766c98ddf053a3382168c4f1029617fc34f83c3073e05bc20782d114962a2caad89c085a30b44430440f881e29b223cc13302a901962f98064850b17cc014871900cb1ddc04b81331cd100b611381fd24ae085c32683f90d5a1da43b287bb0476) (q (ReplayFast.packedGroup 6 0x23d40fa87f512ce3734b1487fc873f0634a3c430180520284a4f839f070608ac158952507fa0684031873f0e7219e43bf87730ece0ec4ace8e1105e6447c0088017060210ec35f820c8603018c2fe85d10b0a138c26e8137042102861fe88bb00520c04020952304e254841c182b107ba0a9ca9283fd03421db43b987670e7e1ce489c86790d0615542d785410bfe052c05081f50312259c2c285d51d56137c3fe45d58df650bc450817281435484a7c80a102dd16be01481a1091216b4190454187620c7c1f28aab1b39107e3418e96878300a40d080630d061554a68942f0a5d070618f81c107822aec7188e551fed0f0618f88e517490c0639d83c11a320c0418f43c1863e0c046d98cc7063d0e0e1fe81c3063e00a41e08871047e1f7c37c8771000e0d747b7837b8602351a1aec6f9063e2544967434f869e1c3a159c2ff0a81070e1fe835d0cfe191c32086430c8a1cfc33e866d0c320acc0e143399a920c7a159c619063e00a4031877f24ae24546a441c380c6070c20f877f0ece06542ff8e95063e1e0c01480630baa0acc2d78a3b070628e40db81f50a260ce41c282f913e20dec29a83892b7221b22d7c31f056616bc51c42b386ce0aca2d7c06304220c7c3c18029070626cc289955b070a0f0c09685ae8bab0c7c0318a6d146e29943f985d50c062114426880f1f321e943dc89b90f663d323dcca65146e065418f8783005206dc0fa895d06721ee417c80e5241a433a20fc31f00c6182c0c681b7041e04d409783850992107c04e8b8514d9070e74a831f00c600c44aa860b031a06dc1078061026a04bc1c284c9125a2e140e1815910562e2a4aac029029524569b88b37070e21b22d7cfd10b5d182e031820c86bb0c7c3218647005218641ae8e231a9115063058c4c84af5bfc12b435d8c32191c3218029063e1e0c17a82f70a8219041c3886d02861cfc33f835d025e06da1aec31f0f060e1c48a877b07620d746c44915863e1e0c1c3802912aa24541e0495580c6000c3bf45418c8e190418f86430f060e1c4368063109615024a9cb7d14d909ae136826a8603254c18783011b49254e69283031a2d254614e830f20b234524a7c0ad014621b24a6c0b11d090e0e5768031147906fe1c18387037d252e88f879d06611d56345875485730ae45e082c29293369c1818d9a928f391c00a4945842e086c0d249438976583a44cc26f1859218e5818031113110fe21f84fd10c52506af6844a927f149c78784111f0e06c41dfc73b08e50eee1df83ba8fbb1d3c3ee425384a652fa49cc7630ea924c60368ca6925f343c9c448e79946239c6d3492d977e14245c447fb8d2a1a240d24305989e302c1828bf88db334d469b8493198519a62d2873102d2063488f94dd05c21b64244826f006e22d402886688aef01f40104575806229da05ac0b5008a14e488e85c50a7e15dc2db8c3100c600a43f3800305620f74b0c84cb08c605cc7318210816b24e405a4569972a0f7e0188a7e830b09c43cd40b58aea15a405a81850ad202d401b857507be024c9ee823c87bf000c2b98569016a5494237813521e502d62b4857308ea1cec9fb85771cc602d429c8c7318ae249a129c5c90b8e14f429f83a3074a0f7c17b4171841a14b410440b58ad215cc23a864708e24fdc0b880630ff6000c15380b5047a001418f80630ad215cc23884750b9215d42bb8e63041a084409681f304a630ac1ae928f06a9094e1c094be816b000c10b85c90b8a14fc2b98577045609c4731820d0422094c09680b48ff71a0c3fd478b98562fd41878c4682e300f42b9856902e211d4341952c82e315cc2b4952508de04c40b8960d125d05c629c853f0ae615a449685290a4e24c449c878b007a21ac46b87df0c8e11d4049817106f6232c108478b927224c42e285730b6e15a426687bb0f1600dca66493d8daa19aa49cc029186124c62e285b7125e13341ee8c30925f0ac4618492d8b8a15cc2db8569098a131c238846f0f3a0ad2493c8cb140600c44e0492380960bda1d5c3ab04d924763d880029067143428c895e818720cc53e80c312c523e691681a88fef051409f832c839f14dc055853b0fee073a479c7bb11e509b613688f8922f245c1fe891d0faa1da4001881fac1e12ec6dc881f0e7656346dd491d922e000c1fe8c31123a30cc49187d5124e2424320960d07f6212c3598eeb014a2494713892d066206c414086c31b6a326c946492da6e61b0c84f492780061f54492803b123d248e48e94b0924324947538889100e1d94773491d922a0cc41fe87d5040200ecb5e877b0006245c1fe87d51242583a48ac20107fa245c0018923122e247448a49258ede130cb0749238faa1dd40b789218982574a48fc7d5267e1f54465842925c524563be80030ef6583c23e94911229247610083fd0faa246e17e88871dc634ea48bc3fd034924561898a50922711fc27494710cc63a92486c093084d153e486854f0a0a2a122aec6a917850d0e3e9855d0685243e4b98af50a2225d2486c54f12c5242e3bd8ec29213583477584c3014a389c483c765111124163268903808208ea480c7d3072a038a146c6a715ed038e3e987d701c60a3247fcfeb149123f64658b2c91e312ecb064565914a1864711455d8352001ca7744f581d6292223ec0eb149907961b6901a81ef11f427a83cf01ee) (ReplayFast.packedGroup 6 0xc7c4e38a810a1a556a04ec76d01421b0c0df83b1006202743bd8af316a2294c0fa815b031d054e031822100622a4c11081530ee206fc15e82570ef606fc1d8876d0142018c10881d72d8e0274018831f053a2a3c7de8f5a853b00c41b48fa31362249c2d0802d1376428c4de41d7806200a426d8bab14b600c418f81d7138d095e01881bf07621dec3b680a10d86294c0ad8257031d056e018831f02b616ac2d48a6307de296a12bc1f5013a3fca110c1530442095c0df83b10ef61db405086c3023b00a4075814b1556047455e428f890656f2110c22104af1dec5374221837e0ec43bd806304420b444fa802b0b6a2ac2110c31f0c3e1dec50241538ef60c7c11084ff063e00c40a980310292095c7d089c084af00c4014856283af163c0eb41c18052018c3f98b6b1742052c0e042218eda06fc1d880a1063e00a40a488dd06f5087e04e8a30837f06fc3bd87710ece1dcc3b6821f04ae4bac436831f044210646c482ff05820c34600863684af06fc3b8876d063e00a41478257053a00a43f3925702dd0a7644e9439053a0d6212bc029051e229430a876d0ee61f9c3bd83b900820aec17888a701421dc40df821f0ece018c44d8761058204cc0978f55098a0e9c14f84730b7e083413f889d03665c6c12b428f8eda1dcc3b881bf043e1d9c1ae803d051e0a7e01e85ff1c4e22140168858851f1dcc3bd876700520684031820f041a04bc302911e843f087c01493f70f160c7a10fc31f10da4bac4c5870f06222ffa0dfc77b0ee21db418f8029043e0ee41c381bf13164fdc14f8bfe837f1dec10f87670ee61db4014832107720e1c18f82b3037d087e0148303051e0c0c10f876d06720c0c3b683010ece1dcc1848c49037d0c2618f833d061230a40df433d97ee06fa181c77b0eda0c7c1dc83870f050006405879700010a761b892cf06060a7219cc31f00522ffc9fb878a86431cac15d8f2486030e1c1b742ff87120ee2178c029039253e43fa8b44858300a459b87f51dc50aee865889d1a5505960b2835e856302348e8423f807a191c11f429b8c8a3b620e1c41f10a9063e4b38031133103ce09f921681431cfc39d80a107fa0c7c01482b101e625ac3b8877303860ec41c3829b031e088214dc1c3070e0ec418f860b035608861a78d888387050c01482ff1c22063420040f387fa018c3bf82b103861ce439f873b01420ff401487710ee61d9c07983b104420c840a08f79053654ec05280b105790a6e1d7802903420e7c9b183450ace17449b4886c84430ec41d786830cf200a403185ff0b0a08840a093711ef2100431281f50da20a6c3718e17214a5bbc13b429b853610ec0f58ea08537071c2e684370c5600ec021947b03d24c72110c3b1075e17fc2c286830cf200a40d08221227a06dc0fa843b010e0a6c0a281c700410a6e18f80630ba2596c26e833d070908867d085ff07620ebc341822111de00a478481c7052908861108029029617fc1d781a1063e018c15e80d101aa16c4093813304ee0e14a80889117b60f0c1b98a6f2a720aea110c063042103ce341831f00c60ee41c3838101e6433c110829b036e084409382c085370c7c41f82c084430ee42ff82f081e70ee41c48387063e0c8418085bf0bfa03cc1cf822102660d2462d829b18f90c8603188570c150c061dc82f187120e1c17842b18e76028419c41c38e7e1cec050831f00520ac41dd87730642070c09e96a1031a0bce1798d488387028439d83390706028439d82b1075e0c841dd87670ee60ff41ee81c300520d14180439f80c6083a1a2c31f07ce077c6078c59061a31e2180d3710c421a1431287390e7e1e9c1a28465235e34acb7d8b3706010e0e050873b05620ebc19081c307fa1cfc39c83bb07720c7c01480630bfe052c1c1839f0d0a0d140fa896708ca46bc19c8b370fd62a4c537953929ce0d9c52043af863e00a41f8439f863e00a431091ad26e20eba1c1c40102de002429f9257068a5a12190c1c307fa028439d873f0e720ac41dd83b9063e00a40318783297e0bfc19085ff029646b434293f308ca46bc1c2854f109e07c4549432187fa028439d82b105fe00a418f8783297e0eec7d083b90e7e070c031860b036e083c928812f0f4e04d45f787eb0bfa2ecc1c242ff863e1e0c0148e1109aa063430542f185fe21b20c7c18f03125a82158c3fd00c61dfc3b3877307f21cec050831f056235241d882f1070e0e24436831f069e0bfe014898b166e18dc92b42f1863e0bfc1c382f1182e0c3464342f198020a6e186829b18490ac61fe80a10e760fe4031877f07620ce41c38d8881430ff401480632a4a0e0c05082f12a460104158873f036e06341cf42b186420ff4031820d00520bc4050838307fa018c158839f8a1e1e12158c5ff0e721cfc050802905e2548c0049609000e21541c182b107ba54941fe81c300c606543bf8773076252fc17c8585235a1894342845b026e07a4180432180c60ff41084301899257842bc842f23890bc6050838305620f7415383fd00c609c4115868306021cec39f87390efe1dcc3b383b105e208341d8839e85e300a4a5f82712a4a018c2ff8195029616141ab82f10ada07d40f583210a66596c29a42f1805254940d0806323f23a5c27184df07820bc488d802d0a5e39742be44e380c60844a118136864300a40a0832102e6))) (q (ReplayFast.packedGroup 6 0xfec6da8db9186230cc16e816d060e3ae4074908f046e5b242a740e99f9a03a20b6c1fb0a9e423c7e68744818300a46188c3307f60b741db813f060e07ec0fb81e902da0304aca4307805254ec0558f8e816300a40ac877b05ba000c05887d50602245c26084c3109607dc454830706563b8448f43078c920c0c1949504816305643bd82dd00061a3c40b80b10bde12f43df802911960cac69592e2816300a40018817016230cc61887590ba222a43aa40e981d2298a01dc03b017a0c1c078c15901e10c1e0148372807702f438c80db00521f5405e8719062e00a41ac80bd06f60c2425d87790eca1c64198803b060e008443f83511b710c2635686b30c5a130492b84bb0eca1c6445185f3292a19dc198844f281200ec29e8e270be9069623f9498817b00a43ea8029034a00a418480d306ea0d6435987690eca13046198c3112420dc405e8d3a86130dd41ac85f306f61da43b2836f00520c243ea437b805206921bac02906ea1de43bd87d5034a12ec6dc8feb165e14644be437580521de43bd87d5034a12ec6dc8feb165e144c2808b271656049c7274373a3720d621b8c029107a04fc6b7436f805234ea1afcdfd1c021b84701405b8872161402d866a86bb00a46b4435980521ae40d2434fa4a2574491f42c580520b121a4d2ed0aed0d16014803d01ae1e640d2433d807e1e3a19dc43d256d0ce63cd82a8866700a41618647000609c411d873f0e7601042ac4321805236f218fc0291b810c460148db8860700a43c3830302b61f52031c02900c60fec7e24309805230cc6188874860f00a40528c3318623b9a181c7690052207a180c1fb122d0bfe0148c332b790bceaa787da82d73ae431c40bd82d602f40b9429d800e0a72178c7590fce01cc26680a70f590b462f983428593083401682108583188430c85030e4d0af67f584f485771c3422042b38c3a18a435d894481bb12d401f80dc855b1a3c15388371f450a9e324828e853f005c3e980e30e66072c2e8429d8e523c92147c68f0d7909b6480800284d7310461e86db1885095eb9587588443185c458421f882e36e210ec7650ed20cb40e7828f093507ae3c785fd09d215cc48441d7807a193448441c1863650e20dfc029186505663bd8063800601c40e0875d037e0c6c16e815900c657447788e9680c700a403881bf000607043ae804505ba12cc25e831b043a0a14454868b186630c4031814505f6073429b80451d26574474b80810d061e420e0c1bf00e20c6c00182dd02b2063c2f7882e837f0b74038800302b21eec90387b50fce063e01482e282b31e1c377831d0ed252dc3f38d8480e3000c014807102b21f54161815b8d1e1da43df41598006056401482dd034a029c070803f2c1a1fbc038873b037d05660388003005205640d28c331862029c0c7839b0732056c79241bf805236ec6dc80b70efa08040fd812f19460a04239844904d628e457889d5152e39cc2c7819d229d056e34a815a831f00a40ac833b0349056eadc873b02a90566038800300521da432484c3097605646198c3111123bfc48b81fb000600a46d380a503d21f6c39d81ff03f600a46dd828104da38b41644159800605640ad81c9122d0566038876907f6000c014950b0f7d01c603882dd000600a40ac85390bde0fec0df85ff03f6063c3ea84c1267e00ec43a8f7d0f1e173c85a418f837e0fec03882dd02b217bc001815b03823df42b8818e837f05640388917037e0706001815b05ba17bc29c8029095630cc2e8839b123906fe48b80030382056403882dd0bde3df42b58003122e1a3c29c8852831f1fb40f94159831e1df4038800300521dec4548159037e245c3ea81fb1236212ca048331124611f20dfc77b000601c4461868f02b61ffc41b82dd005230c46198dbb1eaa39c41db958e82b301c40c7815900520b74261800311f21f520c7c77d00e20b740018029031e1dbc26185ef0faa1a3c41b8dbb1b4e05640d8828104da2bf41898a40831f000c014818f0faa06fc0e0c39b0fad06fe0148071031e1f543478003186630c4429418f80e246840fb891682b7173c2e185c90b7a0e6441d4153814e42ea038c029034a054c1cc839b0586029c0018c31186601c401d889b0ec20804b5e85ef0e0d01c60148003186230cc16180710b7218dc2ad8159805234ec19882cf14a101c619880291a76000c6188c3305861744306847d00e208042d2960d14a23e2c189407188fa2944189802b292201c41054153805204e208ed0cb017a34aa014c3fd0051028601b87ba813b12643318ce680c73ae4199402980c61dfc01480a1043e0882014c1bf013a0a9c1d887670ee61db418f802902a604741794153837e0ec404e815326d217fc15387670ee61db40f583af0ba1054e0df87730ece0ec404e8029063e1dec050876d054e17fc3b8819502a617340e3829506ea35220a9c5ff063e00a40f9894f188a4da414a85d106ea314463b8307181904762ff853f038a23ba050c031037e0ec43bd831f005202840a980ea814300c4050409d813a056c0c780a18eda028436181bf07621dec3b6831f023a05240ac85570381063e3bd809d14dd056e04e877b00c6254c04e81bf07621dec18f8153940a2dbc6ae8a6e813b1dec18f8031013a054c0c78b51138e0da42c782ac82a7054c04e81bf076203547de8b510062) (q (ReplayFast.packedGroup 6 0xc118828d066a22bc12f4335851a030c001875d0efa443c4878310851b0a1411880c303fe000c3ae877b116a1854326865106b20fec3be80df016200a41fc832d0f0213340d8889906a625dc146936b1b42371c19a8ade86a70d4c1b28a1308050d4e1a98402850b08c4061929e84af097c94642318006030c3bd83fb0efa07fc0588371063611443ae8401105e063a102c3fb06e107fe001877d11ae012a06cc03d0082088419640c387f6030c3be80b08187095c1d48231018600f410b8003104a3c5c45e884b2c1a03641b885c70b8212640ac8285040a07fc308860f033206948d6847b8daa0552142c00301863c5c1b8825707521d0c01e88250462085c06c87510ea60a1410582ef8aaa18b41c54285a19e15c42f04257818600f400187e710d62164b06811d0fa2063a061c77d016208841b8805d0d2e000c3bd804b050a08c410b862d0ea215541d480c3041616940d484cf013a06bc13f40c3800607fc0fb80b1044247ec1b885a903fe02c402e875104420dc402583a9045e08c40fb91fb0ef6085c001869f219e15c42c182570d8e133c2af827f1f3a1d0403286d511821c7c72784f11196030c0158e31108e217c95a92f114fd030e45580c319b9095e0ff81a9016208841b8804b0462000c3bd828e8353012c11880b1042e017424c822106e2000c2e785a90d2e3c94177877b04ad0176025822101620dc4117877b042e000c2ad83890a92073429b86690d8a06a41d7867f04fe015c02e847b0cf119fe02580030162085c3bd822106e20e240e68549045e14dc36281a9075e0fe42e485c310a61ce439f8679086e54fc1de85848cf307acb8b46698c4601f4105428b899a44d4b0c9473041508863bd80de81d314c411040df80960c7418d80b105ce085c0018159057e037c118822f01d2123c2cb80670e821c4c2bf828b0d2a0084040827f00ae11ec12bc1eb2e2e0eba074c04b06360c740ac80b1057e0e6406f822f0462085c46584f5223a109c77786830af618b4258869502a9037e001875d1d2a063a025c77b01be03a402540298052095a160c0290581195601495e68c7300a465a421f8052087a31bc02929e518ae0149768856700a415942538052094a310c0291291187e01489448c1700a4ac6430580520c1215cc0290571180e01488e68bab00a44a345b580521b622d8c0290ff516be01486688b5700a47164181805206022d4c0290f11169e01487e08b1300a447042a380520a8a06cc02901b115f601487e48aef00a439340158052005200dc029003515ae0148d3284a300a412841d38052074a2b3c02911911596014888a8ac700a42c44191805206422adc02923b902e601480b88ab300a44634557805223122a7c0290d55150601485a6859700a4165453d80523472297c0291e91143e0148c9a89ff00a449d44f580524b8a271c02910dd137e014865489bb00a4b9544db80525c4a152c0290549135e014970489ab00a4b5e44c3805252e215fc029057d119601490ee88a300a49be41d980520762227c0291c8d0b0e01482c2887700a469e441f80521ef220cc029254d105e0148d6c880300a48fa43fd80521f521fcc0291f890fc6014845087df00a463643dd805231aa1e2c02918cd0f060148ce8877700a46db43b9805231921d8c0290eed0ebe0148dbe875b00a470c43a7805238221d2c0291b690e8e0148c68874300a469b439f80522f721cec02917bd0e6e01483a2871300a41d04387805232e21c2c0291aed0e0e0148d4c870300a465b4379805233521bac02919450dce01483a486e300a41ce436b8052362a1acc0291b4d0c260148cae860f00a46f64303805233e2074c0291196000c3f394cb28724b8a025c0030ef6012c06f88cb0fce03a401480b106420fec7e2972b099a0f12025c02901be232c3bd80030fce02c4025830306120fec7e2972b099a0c1a184c0e900050c0e01480030fce532c2b292e281d300a43f387b5050a1ca497140df86061dec001832101be012c07481eb06d62a4206fc0df0006159406f80030fce1d0c74a40df8052000c1fd80b11f8a165c06f43078052000c6d38321113e0b8c19a83528607000c3f382dd0f6a361215bca5106260ada16ac029050a1a2c3468c3318621742149c0291a35088616a831082db088414940e7805230c2058c3fb0162000c181816d01cd0c0e073889f00964cba09cc0291b7502c6014877b01ce012c09c80b1128a0fec15f8db5007a0c0c0f583ad16fd0c0e001882503f6065442040e78ef602c4181802901620fec6da877b060e039c0f586fe860f00a41fd87011b690c0e0f58a5901ce2d92171c0291b3507ae00181db8d4e0c820b6c19511a904e601480b1027103a63538b3e818300a44978303110d02c63bd80b10c9a0b7400180c1060603a43ef95d1119605b40738a630f922a520b6c02905ba03a401e800312860a14346864d00ca1c0c0f589d318e231bc0eb40e980061934147815905ba03a401480e700060fec6da870319aa366c6c5837903b503a601481590c9a000c14783fb1b6a537c53140c182b20304014800305ba0cb43f38d8505c5030601481590c9a000c14783fb1b6a0a143458065042e010448280c101d2039c0b68f8f03da55f44ca416d8052000c032864d051e0a143458905042e010406080e901ce135a074c02902b2) (ReplayFast.packedGroup 6 0x1b2622383ba8d8b0c44359c13908860eea355c6db02711a7e1fe81bf01ce22e234bd5252a0606da342c2c326aa0ff233fc081031d19e614a886c8cd310bc0c745df9fde177a31bd3f3031d0f8e2cd818e87c313c4284821085330a641f1851907c1128e1448287094518ae47d842687130e240188a28866b26f4018833483bf2a2401883aa8007000c0ef42c980060b2215ec0030579178600188628ad3000c2b4443f800610fa0b8c00302e1177e00189988943000c25043d180060f422d4c00314b915d600188fe8ae3000c5704479800611e2127c003049d0f4e00183d28533000c14c41f1800607c2122c0030489156e001927e840f000c10344df800621e226cc00315e5133e001967288fb000c622447380062c0a232c003250911460019104888b000c232441f80065622201c00311991006001928087f7000c4884209800608221fcc003169d0fa60018b9687cf000c5c843e580062ca21f1c00317250f86001899287b3000c53443c780062caa1d5c003173d0ea60018a008713000c55c435380062e6a1a8c00317490d0e0018ba0866b000c4ff4333800627aa194c00314090c4e0018b228603000c53642f78006299a179c00314dd0ba6001877e85bb000c48c42d180060f9a167c00307d10ade0018b3084f7000c5d4425d80062dba0b2c25d04f605620afc15f0bde059437a8e8e855b1d7c1bd42a78c3e1304128429f8fce0a2c4518eb8853b168470d428d84324dbc2b0813a851714e405a8e968257000c0958a6e850b023c0c7426d8dda1bcc196426989a63e8a12bc2611af5093631c823788e6063a119c00315560f941d242318126063a110c47f042345240c7420f84b60562106c2290501082e11982c2840b193435d4201879e3daa0ffc6a50641063e2ba818e83f7000c1f141f783ee0b841cb870d09be09320fbc8e31e9d07ae2c585df112506a62f38872831f000c5c7415b800608420acc003148200c4577414f86220dd422283ba829b00cc01b82c281e3000c2828a6881c7000c5f540df800628d40188adc81b306340c382f68187000c533802b040d02c60c58eb080e3061c0ae81b68097000c1a84007800601c4058804b0eba001c2f9876901831f4c266400781621944025823b000e3b0c39d86c5016704e4315832081630ff40ad82c28097000c0258071a5120afa033c0030419018e001820e8097000c3bf80630fa6012c45187870e3e08bc12887690ec6039c2e880e303920a2c29b406380061dac3bf405d827218ac66e404b8f0e1f9c025805d0bde0d0a02ec7870fce012c168829d0f99012e15f87690dd500a61f0800387f61df4058806300ce08841b8877b1d861df40318067009600a400180b104420fe426e8071099a1d7432996191d2e1c7c74985e100b901c6031800300e21d7416e877d0162019c11084dd06e2012c0148201016641cc8b38fcd10320ccc45f814d01863cec06c40b38efa02c4033889f00c6000c038875d044213741b880290166030c09a812d0182036476b863681b313bc7d540c18182000c267825681870b743be80b100c6019c1108371000623040aa40b38efa018c033804b0006191c06c823a80e301c416e806700521df4031804b000602c41d4822106e206a4267827f026a2302038c77d00c6019c16e822101620dc476381a880cf018c014807119d64684099815500c6000c03880a71e4a185c3ef91a1007a4a7c675923b005204cc093877b0efa1f4c27580b70d0602cc0338bc9046e2a543538e2080cf0c4c38f80670292176c01482012c823d2c26c86088167053c014407180e2018c0148003026602cc11f87df224e0552059c07107f61df4058840106e2018c18e831b018650ec059818e81871df405883fb06e20ba4173831d080200a4099821700061b2436a81550c8e1e6c39f85550bc25342038c77d0162056410240638efa0fec03180c301e202c403180c30e9e1524014820105862b94a0480710651030e01480c3058604cc073837b00c6029c05888a300520804001807107f213741948761098a2c5c14f94088187018c00180c3054e01c419540c3860200a2060c1fb0051018e1fd80b100c600a4100800300e20fe426e80c11a924974161816f0aa2405c3ba4063816200a4038830107f211f40018a5106261dec2cb8b4303d6502c14740298efa037c3bd80c3016200a403183fb00e20dc2031c00311861a3c41b80e7037e018c136807103fe4c6a06fc02906f60b0c0538003018602c445e87db231e037c1ec91fb00e2107a061c77b0162030c8fd802900060fec038837107f20e242e385c103ee0d6416182dd054e0a3c32588c30182204c19595d3027207fc1d582cf146507fe9a882ac83ef00a4038800301620fec1b880a711360ca492e80c304160bcc23e8375005626d4519806912b1030e2d280b103ee00a400180c301be0b0c34783fb00e21dec03187b701821af4153883728160cac09c82b708fa09a41898a3281bf07dc06185a50052000cb0680a70fb6226c77581b7130606341fd83a500e20ca492e82b68187245c014c0c3000600a4323823b03fe03663be873b01b100a611880c3050a0a34001875d0ef6242c1fd877d01be02c401483f909990a3614682850462030c001833504be22fc1a988190462030c0ff877b00060fec3be80df078e5b9c07443538186))))) (q (q (q (ReplayFast.packedGroup 6 0x29e2066c2810a1e0562063c4eb11a2121426980da8153197c32d84ec810f0b0c04380d506f6029c78e40a584f2083a043c2c306f6021c1ba80a7025e1f6a043c0610001015e46f818e807b021c1a440258e6a05f200dcbc90062133a000c0010036009401f84c10c9610a444180e1014a02a4b0788770a060bfa013c475031d0096012801b0002009c4928057007a46ac32688a301ce24842e78885018e07d416440c780360094000813300ae085c07391ab114600f401389250c9a24842e780a5051a019c30281cf0bea04fc9d540578002015c12681330049015e00d80012342006c32080570002009407381bf0076248445685cd0266015c01d80270622053c0c79149017f07c410384f701470d4c0188a8480af0094000828d0036250c80381ce804f00940008027049a053c0c786830519009e00d80010ef2250a012c0010bbe00942d5824d0036190401381bf01ce192449040278002009412688bd003619042ef85ab014617ec0a780e7031e4e9449081e90211009600d88f10001006e05f8001004a06fc0738057030a0cdc0c7802700360c8406384b90a36149c42c815b014a168caa38e7106d5031e00d960d000102fe013801b000212d4b0640578002009401e801b1e2e1e3c162402586f600043af83af06421aac13380270002006cb06837506f6029c44d8293091a0c841c180dd07760d6418580250f9e202431f873b09e9009e00d85df000216ac013960d0f1e0d14a29881c809316fc45188f2804f063c00d85df0b56000419e814e8047145c188401b8642000401180490672087c01380d3019a006c3229551097e015c11f82ac80af0c8410f83390cb61a9c30f86350e3e21fc017843f0621006e024801a804f012401180268093008c1908001051a1a0c10f402f8a0600ba013c18f00020dd4188814f0892124409c40238266000200dc0010266073a000c0270036008c0008e69000e0ba4017c5f30761000600d83210d52009c2ae800100562a02000c01b06421a9c354802f0002009c2ae818f0b1a008c16183d300ce22745df804905ee23948a883e502921c6427a4049804e006c190855d0d52000403382c30d4e00bc44e953907a6063c2c6854a805f0f7c23940278046006c19080bf067e1de42f04001803602fc0008137057e00bc190400180360b0c00082a300360c8405f82bf0a461a0c02b4001817e14a400d83210d5201245df852d0a4613c421e802306ea0b0c15f802706b2000427a8041063608ec32391db06d6415c06f400180360d6419086a90d460dd405f81130dee000439d852e8003000457a402786421aa4351852d0a5213c421e811304b25b2437b83590aba00062a29089004e102c0ce80008093006c19086a90d4e02fc29480230b2a1c7cb3785688047006c19082c3057e02fc3ae80230092148c230805786d6415c13f404980360afc19080bf026e00be3cc83388047006c1618321017e3a6474b85ef27b6008c29586d50671008e00d82c31d323a5c2f787e7000e3f6c164401b873a0ff402b801b255a006c0c780c7066d006e0a3839d00ae02fc294960f0ed20c7c3ab83fd0c9a1d2421e80c70272044c1bc837506060ebc02486570046006c3ae890505fa0eec0178292804718c412c80230cea1e5a0a3c057025a02fa063c057018e0e741fe80bf0a52583c3b781bf0d92039c75386830e7246bc0f3846b02e2056412a8602818f015c05f812d073a0ff47d782c4813f3bdc0884057873a0ff405f8251026e015c04f80c70fce12f414f8e97043a0b5405581e91d26123c43386352a76051c033805500b20dc42288e7a843b0ff435682c7005a0ff474b889d0fce01140df8251073e051c10e439f8b26019a163c3fd008a19340df825100aa0164315429f818e0e7402b83fd0d061d72063c39d013e02fc1fe829f018e0ba214fc0bf013e0e740a7818f00ae1de41ea86830ed20ff400d8905129602be0168066813f583c04f80af039f053c0c740af813e015c1ce83fd087a02bc00d890505fa3aec39d831f09ea2efc2da8757005e0eea057c68300ad027e02b88ad073a0ff43ae8271058d015e05f8137073a0ff432680e7037e094412680450fce015c74c911d126a1654772809f039e0a7c75d853b093602bc17f429f80ae583a0e7c5bb0d16140c4754057849a0e741fe864d01ce06fc25e80570b9e241a02bc39d07fa015c032865480af02fc09b824d073a0ff414f81e90fce0114128839f00ae1da40e7439f87fa093413f875c873b02fc34384ff017e1bac25b84b30a52063c3708ec3073e22e41f783c5088e0e721cfc39f0772111c1ee46e1817e1b8437582e9096e1a7a375d60f247a1b8e3b7869e8dc314ac3bc960e8d931904294880689ff1a3c41b87650c82201c2f981bf01ce214a05fc5df05c602fc36480e709fe1b640df86e10eca19241db46e18bbe0b8c36dc2e90db313c433346c98bbe02fc27f82e3057e02b4308800705d217cc3ee83b0817f177c1bc80bf174d19260f48062870b1d3c174436b8d560eba19bc3750d9204e2163c38506d60b1c1d742e386ea0c4408d837885230b0c324868481bf0e1430182e305220cdc06f433986221b741d7428d8db204bc0ac852f0672049c16286d9025e0564297873f0e72338c3cd80cb2d06228c01e80b505191b660ac812f04cf0d641ba82670705) (q (ReplayFast.packedGroup 6 0x1c5c2c48740805b44747d0911d1f6a01143298de3021a43ac73380450ca6378c10b80070b120e2a015c039005600b4329911d1d32378c7da8093021900f61ae83a0805b00ac91f8007007a1abc35a93a70b3200b201ec02b0072001c01e808f0aad00f601590b70be2122a019cfeb056d00ae01c8007005600cc01e80491d66108ca2786150c32193c025855702de0dec9908287042a1e0c2ba8feb1bf623f41f283c70a8e13dc3668d3e80973c741614049805600cc1bd80490be200f438b83b1089e17043a6829500fa16846f740498be200cc0248717089d01260198039005601242f8804b25620204233803d010e21b420e92330ec647da043c5f1256214e40d0807d010e00840c181c50411021e2f892b10a721d8c4a6407d8be214e42718f892196060a025c033005600e421290912b9e3e7430b844f0cf1012601c8007012204bc2a0403d806600ac01c8007114600f42129091216e074c27185390be21d3c04395cf1f3a060c436403d805600e401e8eb30e46206c195403d88ce00cc91f855315ca1d340164033ac224e9c91f8595000e1ad4019402ba47e001c329911d1d32165401580338d5e00b638b871280573a6401c86531bc6447491f87170b2a0ec43a68712800f001c5668033007a0b0c015875d0ca600040a6889d121900ae019803d057e00ac0608001006600f4161879d029a001c2ef802b009208ec025802d0126056c8c080bb0ccd012e019803d058600041dd879d0272001c0c78779088614d41884049806600f41618651006605f401ec0010066053400381910ef200ac0198001000e1e7401e83b1089e1d2c18f816b0d8608cc42581b105f61884196827c807b0004019814d0e321f32019c033007a1ec2019c7690eca00cc024831107fa193400080370476028407381bf000e00ac03e87f71d4e1744a43847f0ef2056c049804a80fb1de4019804906220ff43268001006e08ec1288007005601f4010815b0186227404988ec80fb00cc1fe864d000200dc11d800700fa056a024c03307fa193400080370476028407381bf04a2001c01580490eca1da406e87f7004201f436c815a81bb3a9c1db948680931d9407381bf000e01241db81c70309012601983fd0c9a000401b823b0142039c0df803d0056521c75381c701b900f6000802b0e9e0124050864d114600f40738fff1e22201a01ec0490c9a000401b823b014200cc128803d02d7001c56640498dc600ce8d080010066001c015816b007612ec26084af0092075c3ce80b5031e17242e38c391876110c382419d8eca39da0c2c77900c505e62e2828b098905ae003960c815f04c41fe405d808a14dc0b54007815e04c4003805d0dc502be02e80af00561a7c00340af800e193405781a3000102be0bc8779000e1934128802b037e039c0c28001006e22d403c80af00ce0ed47538806815f1de40574185831e001c326889d033a3a5c31c40e98cee140a003c05d000e07c416180e90309001e02e82c303e2001c0c78e99077607a439d813883e301740bec17d057d07a6221831102f304d4000402d8b2a0c9a003c05d057e0b0c01580070762113c2e58e691cee0bc4b0c802d0a563a5c7da8066800f0afc161861f03d21a640bc833f000d05e625281790fce1d7400387110c26024430785071dc907a6161802b099a58640bc41e7877e063a0e7c7870e623bc42d0840c8347024445a419d811a22d20c2c7190fc505f601588db076105e674b87250fcd03a6048800081a7085c10d803a817f0f6428083008177141428880d300620f9a015c5f10be602ec88e802b02f202fc359818e817f17cc015800101d216e42f68129235202fa0bcc0bb02631e7400040e98be217cc05d911d005613c42f685df01d2063c0ad876b0b4604c43ce864708e210bc2078683120613d2098c5df01d2063c278911d02b6168c23780f58afe0e2a074c5150a16081a05dc76f005617b42f980bb0187177c14c8511006220cc10340bb858601760978000805700ac05b876f058617c42f9911d00560c442f680010ed604d4b358a7b08f213d2015c5f3005658340008131062100ae01585ed0be217cc3b782c30ed6447418f83c119ba157435480c307a60bdc5df85432a6100ae2f9802b2c1a17b42ef876f02b6337415f8cd90ba616e42db80e90a6a15742d195ab01ca018c98e81890d2a03d41e4402b805604cc188402b8bda17cc015855d0ede3372015c05d006200aa02ec5ed0176019c0d88000805700ac8b9884d100221147cc8587017605242f885f303ea05bc02e83350346295c7f88f6d14bd00ae05d81490bda17c42f98bbf00562a2c0be81f502f105f62f685d30be202ec0a4802b15161824423885f108620542f98bbf0ed6019c0d886a900ba1274374858d080e19b4830818e805700c41a1802b2a620c9205dc5ed0be205f405d8185006200ac1a14185817607d42f885f302fa2efc2f68a8b02f305e402ec5d30c12211c42f86a925e2017411340bb8be217cc0be8bbf0bda174c05d8a8b0c12211c42f86a925e21ba402ec6c70cda1dbc02e40bb8be20c942f98bbf0bda174c01881bb01760d0a0bec76b0be217cc3b782c3223a13d20b8c2cf05c20b420a7c1ef03da3f820a3c521031d042630082e881c3080c2ef40df8b221a6c80940dd80060b441d240db8b46063a069c5110a0a) (ReplayFast.packedGroup 6 0x104c0c741a78d02063a0d1c677031d065e22f818e832311b40c741858cfa063a0bec45b031d05ae234818e80f701ec0c7407f80fe063a044c089031d05862ca818e82a310cc0c7414d8862063a0a5c5a1031d04de0d0844080630ccc01889b682570ea401889be823f3f9c1f4411b86320ca208ac35b07f104365d5825c82130fec01888b281bb001c44a40d381a619ba064c28b125102e69398e70813b001c444408f800e162203bc5670ac5011e2fd851d294218ba001c0b90062000c13d402d80e20082001c109017201dc03180070192027403b8047006221440478fb50766495c15b800305a200b42b5408f80620fa402380c9031a02741a880dd031e2fbc04788d30086578a06ec077008e00c45bc90a3112e0adc0a486f70b5e0b4441840c9817201dc03340b98ef2032405c80770062156c2b880dd0652440c70283508193037c02380b906ee01dc16887b705b600c42ad8e410fe23c9c10184d922ca177a060c01b0daa0e9a05cc77900ee1364060837d013a04ac02382e10a4a02e426e90731f9a27e49a684e68173011c17082030a4a00c41e1860f01921cc41aa8581032e4aec16e83290c1a18d405c40c9808e14941a580c9069a086417085fb0e3a183408683f1020617240e581cd272e0ffc0108623045e0a0439d84e0819310d406486651be9043629282e1069a1c741a58219072e4d34386810d022a10d46fa80c8822b0e5c38685fb0bee0744347826b12010436170873b0cc2138419681d1039e3eba076c83902e20ffa060c37d0182037603b84d8818302742ef857100ee011c01881bb01da03042cf812b05c24bb416e80dd0786587c0f183e90f86147479187930e621224447871d1a520b7c0fb853704920fc206ec2e113f23f3483984dd23d24d3427740c1841201de060803100ee0eaa063c1fd0bbd01de06e80c70c1a01da063c61101b902d62b9938680ef03740fe85df008e052c03b818f0a2e065439892e50b3a04340fc85ff016a031c9ee8c3b0192040ca4b84ea8207172c24282ba816b011c0a58efd021a040c05a936917a21b5c93740c7831e145c0ca873125ca17fc61d80c9292e13ac06385cb090a1c3413484d30aaa0dfc2508ca6816b03740fe85df008e052c03b818f0a2e1cc42ce81950bfe07bc16584e50746161203bc1950e624b942ce842f0a42411c29f85c5016a452472481030d96053c03b833104461cec2b7410d81ba04340c781fd0bbe145c333410d8b9a1ea2075c683031d03a63ab82e88187063c29685de8183134404ec031099e1b541d7408d811a177a023c09d01860304167810d01d2063c023816b0bbd011e0238203018503a602380c301c20304061809d059e011c26c810d0062587c81683e90f8e17ac29388230f46217c08f83ab29ee393c0ac8c151fbd011e04e84d90182027408680470062046c05cd10306a1011e04e80c3018200c4023818f01721364194810d0062164408a8f9923060adc3bc96330ae205240d440b9818618041fa80ea808f030c023893f008e104404e820901d2011c7878f872a86030c20885270bd2027430080310ae2286c27d82cf10d202e41894047826e030c30081bd018617a4060809d026e18044348031059e04340a682030b2614e42fd80472c6605840a8812729a60acc15295330c360c6c26786d5065d05460618137013a03043008869059e04340a685930a7217ec0a886d5209e5cf40ac41518062030c04e82cf0182043472684cf074d053610483f502f904de3bc80c2822b1f1481684d8821b0f5c26c409d8186027406fc7790ae1027608685df018603042f3811502fe04dc04e818f0a2e10b4035803106a2077c0a8893307da037c1f487af080e17ac28e847f0f464154263409d826e04342ef81150bce030c06080310b3602741a883e9030a1a94685851103be1484217814d274621748869180813b04dc08685df022a030c0608527013a179c018835104ba05440a6896c813b1d5c30088690b36149c0be85eb0bce00c40e482dd06a2053441087a110ba047c0ef8e4f08fe514c0f681ef020a449c313809d073615242298415003d05360a8858b02fe3e6441681a707da404c0ac80612ec904de08a810d0186030409b81c9029a064420885f9034218f20c8c5930bd21d5c2fd8341030b177c01883e90d4a144497f414d8eae180443485df02fe00c40c78517029a05f438f963325aa05242038fa70f56441c1f4417d80620ada0a6c5df031e00c415b842d0b22145c035817f2c6617e40a484071f4e16cc3d787a1102224ac22680e5218e077a09bc0c3021a177c06081fb07a204dc0a6818f02d7145c3ca414d8eae180443484fb057904de018812b2d460fa2095c03104b9046e0188328822b00c419481f9018504360fe80c281d3001c42740c381860376018812a8187136406080c3091a0f5c0dd803104f60b742ed91710ce21f0480189e10bbe063ca0e8328818700c413d83e9205a3d7446740c180620fe205dc527031d02860508c8b022e323a050c119023632fa049cd0519de045465d4087800e140c22583b08103087c1904049a23a1c5c0248045010243ac42a4081a23a01143298de32876012474c8217000e0c6c04083b10b1219dc31940819d320124329821701d1012610b8653223a01146f18e990b2a012203ec7fd009704dc2ef4049800e))) (q (ReplayFast.packedGroup 6 0x8499881510cfe0afc25a873b004d014609e8172802b07f402d80d3045e06840288015007602ec0fe805b2b3e034c2f9822f088a053415f84b5004e08c40b7405b807608bc0d08299049204643a6805b0e9a001c0d08086802b07f401d822f000e068400a8299049204643a6805b010f08b4390405b8be608bc01d8073047a548c30a86cf0165014624f86d529a1005639d81fd0012000c2ba822f0daa13e2004c087029600243b1808703ae1de4003805b017a00540a2817d030256e4a4f94bf01ae1bbc10a81a105da1bd40a8838f03aa0b140288643004d051602d80d9845e0b0a00ac77900b602f40048763010e07f400381e30c9e12940de81ed0e6e0054a4f82c5297d005600180070dde02f410a85f303421afc06c8015071e49cc26f801b18e900562f9822f002a547c189806681b317448688d5480b7021c00485f3045e0684123825300b601cc2668295266206f40f685c3028a3a3492f833f0a6d016e12382530012194404381fd03ae1bbc0d085bf094a1204220814d0e6e1cec36a8585004e19ac02d80d9006e09bc04a429584a600243b1808703ae1de42f9826b83021742129c5f3045e171414584cc848f00243b1808703fa075c3bc822f000e05f439d81812b721b5413541818bfe018a0bec0d7019e06842e485c3028a497c37a87310669021e00485f3045e068404385cd028a3a3492f81cd07320e4405e8073266214dc12381d4810f0024043874f01a71d3415240878012021c38b80090c9e001c10d80450a9d021e0048717045e021c59b81c10585021e00487790be608bc0038715010e1714a4f94bf099a035406b82c504a6018a043c0090dde1de4b2d821f010e04d416480d9223d021e117800701aa0b0a004c0030be6001c0d08299033e0be417a8011001215d4069814b0302021c14e85a504fa159406a823d02260c52069c1a10532067c17c81430492170417a94bf0ef2034c0eb87310b0a05f4361815a81a717cc11785d51f12068414c819f05f2050c00482f5297e138c3bc80070302034c10d827d043e03520c0c0030aea002400b8011033e0a543238180852b001c14a822d0ca6056413e80d5013201b43398386852b09243a6819f052a02f2044cc3b18821b746214019811200620d7c581035e063a106c23104190b96077811285a70ce4190420b81a2082a166c4190bed09ce1f1866905e109660f492d4846b02540c7401980fe0082005c019001649c41284213845e1c6427141a78e32001c14c824917c21d3411a800d0e2504662dc85cb0761045e0c582fe814302841818119022e32b436e8cab23420b3464f4117875e028427886dd0dbe045c8d081a7042609cc1694213a342084a0d3d1a1034e084e1668d8e834f468494882d2822f045c0aa929111ed045e0aa827311ed028628b851101420fcc181811705ca1b7436f8cdd034e336c5f38be90c82383c49b41a784b2336c0b581a704ea335c1fe821319890b9608b8cde84270a3c10940a189e20b92049c0a101250df628b80ea86f3018c10483e30ada063a1b5c14d031d08767d0821c86bb193414782aa86b712cc676435386f613041fe434d82a23c4c0c7434b8c760d3a053c0a724e10d26789809a868b000c26f434380061d121a0c66903a6080a19fc7311dee2e7219ec1a305f90cde16e86692696025427485c51e250b1e05b82c68057083c015818e866b158417f41e580de33242898673108a203c7cc951503c90cce23f82ee865f00e410c41e78b2617a4030806b017607a40f38f7c865705342c2432783d2495a192cf130b0a02640e743198cd2074c27643138b4a40c2185c00701aa09e207cc0f900410c06327821a85ff05442c2424386da0f2cb2c82431c7205fa17ec14d041d0bee07582f7829619a40c7417f86c605fc034901e85e3063c45b820285df19a427441138226582a04cc11301310b860898f14843f044c10f40958226025216fc1130a61042e089810a85bb044c9bf40638226018a0adc11302b50826089820883af075c2ef41d383a6177a042c0850bbd024604885de80f701ec2ef4285850a177a06ac0d50bbd0b6e29585de85ab147c2ef42cb8a4a177a096c12d0bbd04ce09985de824f049c2ef4135826a177a03cc0790bbd03f607e85de81ff03fc2ef41018202177a07cc0f90bbd032e06585de81a303442ef412f825e177a0fac1f50bbd03ee07d85de825304a42ef42c78bc643ea162c38f09450b0600382d4857b15e43cf405f851a017a15dc31705dd0ade17e8860849f071412742b3800e18ca156c007128100be117802e854b1bb449c42a38c52153200ec01d0b590a7e117843a82f316dc0bc416d82da0aa214cc00705810a3e003828e851b001c3f54065800e0192045c007011509f6003857c84f7001c46c4279845e5aba134c007106d099e003844a84bb001c35e419f800e067a12ac0072c1d092600385768107001c041423f800e230a11dc0070fd108ce00386ae845f001c35c4227800e1ad204cc43d0131087e21e8532843b10f4210421b887a109a10cc43d0845063e23b818e841f11bc0c7420388e2063a0fec51b031d07c6230818e83db118c0c741e98822063a0f1c415031d075e294818e83a7148c0c74085810a063a0e8c45d031d073e22c818e837f115c0c741bd88aa063a048c091031d06ee33d818e8353) (q (ReplayFast.packedGroup 6 0x19c02286530106062c728404781aa011c025401f81aa228c02286530516085c02a8083025a007c29b8e431dee1ac4316401f806204b4976804501aa228c1458eb9057e014c00f4055825a035401888a3008a194c145821700aa16f40e481cb0a6e390c1de80590d62019c01e805d8c5a161202ac0311146011414582171d72014c02a839b0b4e0b9c07c817080ab0a1c00f8549059207bc70a405391460114329828b042e03f402a80ff08060a2423d865d0bed011e09a804711460114329821700ba14dc027805300dd017611480d511460d2c10b828b008a00c402385ef00ba3ae423d406f81aa085c72186b111f5017616a8f5508fe3e4c29b404781aa00c445180450ca60a2c10b821b24a2075c03d853700ba11ecbb9965b05d100c611488a3008a194c14582170b76173c24c804703d2053403780d503ae39dc1ae838507c603840ac857b034616140c7834d02ee0184094947f004215841738371078602fc0a2836d06c200c20a2c11b203e162c06c406f80de194c10b8499008e05342e785bb0452228c022828b070a0f8c2bd81a3069a16140d7823480df011c3a780bb05d1011e0f982290b9e194c022821b02b2085c3a8874f042a157cb1c82e9008e08b4184806d00de0b6c095814509fa37f2116c2170ea2194c022821b03e608542af85cf0e9e126417480470cc208a40ac801b195a09846c042158e9e173c10b85bb05d216742bd871f0e8107ce329804504361d3c0f9831d06363e7c17441f38452173c3298045043605641458217093219cc451822d050e0e5c10a804f009a07cc32e83451b8908b61148653008a086c116963905b908b62e78653042e12643a982290ca6011410d821701aa228c094947f042a10e402788fa842b026c010849b25cd075606d83e300cd06f612b8ca681e305b46e4801b0cd2423c08f4003800603c20ddc0032e1d067e00185a88307000c12240138006004a0c0c0030e8d05f600186a082db000c23e414580065ac209ec003150503ce00189c281b3000c54740bf80060bca05ec003152501ce325825c80b70e140c1405180aa041a01ec3e30b26086a01dc2d30cb6020200ac14b041d00263bc822f000e00240ad80d505920b0a004c03b007a014438a8fa100121de42f9822f03423d142d2805b0b8a16fc2e585cd08fe120424184450c5a00542f9822f000e08ac010818700e5016e7d085f3045e001c13c84c501ae1bd410d81870462447a028c0030aea00243bc822f000e068414c819f049204643a6830b0aaa056c46e805a807b000c01d85750ef217cc1178007034200f406a8051053209242ea874d02b6016e15d822d1a910146003803d01ae548401d80090be608bc38b87630e7a1cdc39d816f01e601447aa805b098a16fc039c585057a055202dc4ad067617441188579031d00f6004822f03420a7c14682791a5605bcb7f80430b8a16fc24081190b4a008424f87370676061c195403b800615d400485f3045e068401d803d053e0a348268d2b2dfe215402180210282021a01ec003007615d400485f3045e00f412485d500e6025a01ec0030076001c06b95210aea17cc38b876327162cdc0798f55010d00ee00181590aea00243bc85f3045e00ec146819d209a215422286d5007a02fc1b3801b06bd00ee004822f002a4e2c42a8097049100560018575001208bc05e836f0e7605549a680a48013000c1178009002a00ec2ba805b02b20364acf8ef30e7613e49a6825e81b3000c02d81590aea00ec004873b010e034c0fe40b3800615d4a90830480b7000c01d871700b615d400485f3000e1d8c39d877924ba05bc06c80d501ae03cca9082811eaa087c118408780361b5420b405b800615d401d8015001217cc117800703420aa432882530456016c0eb82d5010e1c5c10d84cd22a616fc240873d0e76127c13f905704963b5427c813d0041021e09a805b800e0054154803b001217cc1178087099a11fc02d87170ef2087c11880b280b708bc00a8007055217cc04384cd090200ec0d0814502da036c02d849e82db08bc00a8007055217cc04384cd08fe1de410f41458db2056a043c007045600ec3288087028a3e8410d4145817607b408ec15b224a018a043c4a5000e00541548253007617cc19d8edb017604fc3b1826a8107036c2cc821a8077005401d8083033e05b442a827c8107000c0048d490ae901ce42a8d4880771de400181a1053200242ba803b1a92075c124874d000e08b415d815a8077000c2ba82490e9a17042e3822f09c6067c0d08299002a00242f9803b0f06060c695811d2196106c15d403b84921d34117811903420a6400a85f3000e0aa4039822d04fa086c01d94910576432a01dc5f3045e005412485c10b8e138c0cf8182802b002400381a10076021c041829904921d3400a822d057602ca00ac5f3045e00ec041811900e60054a91815901a719cc09c4083802a00ec2f9822f01064e2c42a84cd02b211fc339873b00361b541d6408380061cf401d8651010e0054003822b0436020c00485f3045e06843b1873b0ef21cdc10f847f099a15d40598f450c0a1bd429f8f55079203cc27c40b3800615d40b784d6810f165c11787172cde12d415f4083845e001c06a82be802b0c9c00a405b829a06ec0134015829600ec00485f3045e068400a819f0106136c2e681cb00e6) (ReplayFast.packedGroup 6 0x2154145860d001e082400e803b23fe071400881e901d63aa4b638016802301ec0128031003a00ec8ff8011001e01143298ced0226145c65381e7023500ee00e800f00f60094022873b0e6e00ec28b811b00d60b94653403b803a01ec012800f041218343298045007a17ec018806f0516085c0f4834d076a3aa409a8585032a005a00ec07b004a003c104860d0ca6011401e85fb006201bc42a828b042e447410d816f01d6007439b94cb296e0d3484386ed076a3ff4010401d808a00c442a80250ca6086c075807b223a00f43898fa30d62005e0c18e72801f01ec3068653008a00f40188855001e09d4097809119da086c00b801d0c4a03e200ec7130e1604da00bc07b001e04a43298045006221540488ced002e39e413782750e5e24f200bc653008a00c442a807b001e024410d8ced00f204bc1378275018e183401e85fb004a0a2c10b85810afe1d04385803b0cb210d433183450036005c16782d106aa14dc1c98eb8802f0d5c0c18df8801f01ec063803110aa194c022803d004a003c13880eb03861ce439d91ff012600740c18345059e0c1a007c07b018e00c442a8653008a085c00782f719da086c06a9773002e10d40ab8ef904fd005e1a286590e165b1c16783a4801f01ec30680c7006221543298045007a17ec012806f0516085c061800f002e432c065804700fa4d6405585d1068a3a9c754862d0192040c1b5849905a20302081c5810516212476a827e819301ec063803110aa194c022803d0bf600941458217031e161410d809303321c2c18a8658818701ec30680c70062194c022803d0516085c061818f19da035403e80c90c5a1cb407cc6b10075030e03d80c70ca6011401e828b01f2030c03e40f98afe03262fd809e81870ad40404093808a194c6768f8b0435020e03185ff07b5009603d80930ca60114041803100de215414585fb0bd6038401281e9046202ec07581f905ee063c0d783790afe05cc014813f296e0af43768eb902a9009604980e10ca6011410d8611004a3f040d880c3056a0b8a061c0930c22194c022821b004a3f040d8808301c217ec10b815f0516020439c8ef70b5500960498653008a020c308821b0062215414585510e76020489e85eb0e761c2c2fd8033042e1ac432c80c30042009492f84d6804b06340128a6b05f20e4c7ff40c3830e23ec3318654807700ec2658481026d024e0188855008a43ac03d803110aa194c0228ced0462020c0498e67071615fc308818e812708c40db8611035d01ee01882e900df002402440318062007c0374031803e44741fa803080df01241744031803e0124174801f023e08a40ac803125ee13dc0ef801f223a08a42f4815900de085c329804519da01242b88031017e1a9406380c302c2228c145807b022a13649f381b911d206049b78d8280f719a445187310f1a38cc0d18561020603ec274406f803e08a40ac805525ee00c601880be80ab144408f401f803e08a40ac80bf06b200c61b6811a80531d040df8584803f085c0228031005201ec03f816b050a07b400f8653010608a4451828b00de0ad437a8155030e0c9402a862680df085c0228031005201ec03f828503da194c041822911460a2c0378189064a18b41da86b1090239dc2e8406f805201ec1428063003f194c022806f005200c4329801f11460a2c10b81ed039e05ac0fc81b503621cbc049826d0cb2110434881548127228c10b8737065a1bc432c84410902174426580cf1aa900a60188653008a020c00f8229019203e4014807b017606bc0c7857f223e567c1c54029808a194c0378653008a020c08b80e10516085c05d81f92062228c88f8343005201c40c5860501263a0c010411791460114145817681f308a4064815901c200c432980450106228c14580f9056a12d408b8145029a05de0d5865d0e720a6a0a6c653042e09b42af82d2828b173c0c7813582aa19a415e41178a2e24c207cc0c90ca6011403780e101760b8a064c0f900f6194c02280830452085c064959f0dda01c40db818b03121bd403181d71cee06bc0d18658819303e42e7807b003e085c06485830316061c37a82e9033a07c41c540c983d20ba432980450106228c145821705320a8c06481a681f3194c02280830452085c07c80d5096a01c40a286f481f301ec0188653008a020c114828b01f2062c0db959f04920ba207cc8a3042e01c401084830ba202ac0e3806303ae012a03dc653008a01beb1c821a80ab0ed40314047857e02b403e40318be617ac174401f808e085c02292ed0516228c01880f9004208a43298083003e04d4037828900f60154316811680f7085c02280210ca6020c451828b00f504d60ac92ed042e011401084b5028a06c400c834f0269051632980450106228c1458055022e054439c818e80df08a40ac8047042e0114976828b114600c407c80210ca6020c00f82bf0d6212cc0a2806f00f905164518019069604d628b80fd8ce6374a07cc1cd019e0a1c75c82be80f718b47894047808e007c018822911460114329828b042e015402c815b0bd600f47ff820903923d542e88481095a01f4085806f8c5a3bda02cc0bb02b501560ac805380da0dd2023c229003e0b740f68045012a0134199801b0daa02846eb401f803e00c445180450ca60a2c10b804703ae12c425282db026a086c2e881c90a6e)))) (q (q (ReplayFast.packedGroup 6 0x28467e402380121004011819701ce1ce40da40238062007e0068022803b00c40c885a505b900160188027003a001400f8519001a00b488c8eb7001e0d4a016d2730cb600343689119005a39940bc837a805b17ac05e401d803e001401885170a0a00341108109014249ec03781ef00be06140d18076800b009c018801f0a2e141428c800d091a01440178035005a0884050810b003a49ec0028151009e0f8c0fc820303d202ca01ac00d001e0aac264402f804e0144061801f055e3b1401885170a0a1464006848d04420224050804f021617ec1f187391ded00b601380c31d89009e00f800d004e13fc016875f05a500b601384ff0062145c00684c903d249440004027815e009c098837a804f00c411d8001107e028200fc00d062100661f1820e8013002438c8007001a08bc01e80cf0be600240ec83b1003e025a006c6db006200d401c80db02b212ec30f80530972033c00488a3003207f403680270e32022c2d2873903b20ec405d93dd0b8e003401b80c11949009e3088009042600d401c80db02b200640fe86730062014c25484b901ae009c61e870501c602640498763020a385c2d28fa3005d00660048611006200d401c80db02b212ec30f805301ae033c10f8019005a009a00cc0e3024a01fc00c804d092a0574127405381b600c402c82dd02b2014c0ad405980b200c2041c73b25aa020a06dc61105d200e40048229006a12ec25c80cf0e32076206ac1eb021903260fb810c81830ddc20f408b8116043205dc37702d902b6204810c81570ddc232409f955a043204ecefd0219026e201810c812b4bb40864093a5ae0432043c537021901ee7e8810c80f30ddc784407789320432039c1cb021901be0e4810c80bf0e6c086405b86ee0b42017c37703f500b60048719034606140174027801200c401c805302b6005c016867301b6009c2bf8719071500b60188039006a014c0ad84bb0c3e035c067801728aa036c01381510059014e0188053017500d636c8039002e00d41744037813e1cec0c581ad00d600dc04c4045a35a501a01cc0070db500c60188045000e00e2022c03105b60ba201cc01701aa00d613e8719001100c60558035019217ac037864b00621b5413d8ef92232244c007812902c900c601a80ab019217ac03784ab0c9617ec128803128e2423c07d81290ae610d401c83fd00ee033434790d109321cec1e640398002003a018c655019217ac055807b0c1e01bc06380e10bf600d412880310e761ce4022804b0072494429c834904ea0ff415b80930d1e01cc1438033094e2532022c64b0bf60944954821b0a723e7c03c853b02220274056800f07f900d60648035015617ac06384c7068a11fc06040358156032406382cf00621324b4980f100be17ec04a85eb05720ff407785cd08fe0e3c043873500361b540a980e10c1e011441a80790136016c01a873b00d5021e35b86b1059a021c019405f819202ac02f84c906ba5a4c06382d1059e0dcc1a382ed015617ac263848300be5a4c04a9715018e17ec128860f008a01e401b802081e302ac264803100e60ff402f82c10bd60322059c73b0105027e39f87a680bf16f402f86fc80e71a3c13480730d8901ee003822f007901be15f838d00790116055804b0c1e027a018c0ab008a094401e86b700de088403d800f06a6078c25e84ab019217ec063803100360d146e482d101de0b3c1c7853f03ee02ca018c0c9018e011403d800f06a601bc110801b068a00c46e440ef872a2f0203dc0c900f602ac04a806f0442011401e86b70d62094424685fb0bd60f8c26380c70c5a120c03c8111009602140cb80210b0a15840a182cf09ba03c203dc65500df0114055806f0bd60f8c0778095098e173423f80b900f60bf2077c6d50156011401e84ab03c6003c03783e30bd649cc35b86b104a20ccc33480ff025215640c785370cb61762037c045015600f403783330cd2040403380db050a44640c7406f808a02ac03d806f012208dc007928b06a501be055804502b203bc00784c900de39f2077c0ab008a01ec1fe905704b50326174830b001208bc38c811881870a24086407b82ea5d5c32d82a11cfa01ec26440458156030c32a80ab0186011411f8e7d00ca1a2419983fd01f63c92022c0ab09920b0c15f81550eba1e6402240c3800e15c435383210c820a3c05740ab81aa04bc00040a781b60a1410140958b6e1714263409380d60adc01a8033010603bc2f2408389aa01aa01ec03d099101ee007886c80f33c4c77b804a80df052c19e405b9ba2376c2218dd680a30a1c086404f840e0884051404d809e062404a40458122012a021c11b06c6045201dc60700a1009600780cc802f005c00781f103da033200bc00f004a04cc161803b0086153c00b40258c22003c02680250436187410c86450602449c10f803b096a21b425284b100c617fc0ad8045076a01bc05686cb0a7e016c041406f81ea4482012c043004a184408e404d8c220b84012861102b6018c0c488030099009601c803b004901ae1b783310065013600482e8802f0b0c325821d002d011e38c82e8808b0b8410f810526550096007854f004900f600782c28077192c1ad4031872e0b42012c2c306f600fc053401d809a042a00bcced007e1a12008c06b0235003e00784f10cce01ea007c65300f617ec012803100de) (q (ReplayFast.packedGroup 6 0x19c0168669001a07540c7862d00063b1c0088585035601aa016c05502b2142401395531aa10096161804b00ce06c4001806a8017001400580490ae1002e00285710ef200740ee8067001619a4053400b83ba019c005801d004a009c0ac808d0499009e02a850901f900960ee8067003a191c0128129011a02a4a03402580aa14240ee806704a2007403e80fb01fe00540ac831300610056003822b0042061c88f400b800a015405f8251003a07742fe80410ae20054284802300ce06c40d581b300fa03ec07f80210a7e05040ae8025049a09c48d6870909120fac13382cf001500960ac869701a5008e00280de802b00142b8801d03ba07541a08779001900462b98df48017015470e8e1f092e33ba002c0bf000203a4002800b05960c42005c0550eae1a94074800525fe00b473e801b004d001602a80bf01d200bc27b80e1000a0e24610812a800b015400a8757000a142427880e900220f8c33483410016029c0428082802b01540028757004a193401e80230d1a0f8400a84930036337a00ac015001e006c6e84031825204b460a81bd1b5500be05f80e90002031a00ec001017d00664678054802702a4368400b8cd2051c00c40038ed20132000c0010006037a002c1ff00a9000e003800b000608a400280550d4a1d5c28880010026009c2d892ff224e0072013c6111bad004e0038229002619b410680cd07ea014c16b80d88027001c11486a50eae1ba442d8e5f00261bdc163804c8027006c003888d018a57f40a480d90bba004a001c0550d4a1d5c2888001000a167c2fd80070642009c01886f729521c6c97d85390bd2000c017887d1102217c400909b0e6e17a429c80330342167c2fd801b006a04540c681f90326161421b808700f202aa01ac3cb22bd00c6019831f06b20c44310830f061a005c149838325aa0702009c231028e013a005c00b000200142cf85fb002600c41f583a480630564003805b059e11440c684c3006602540b880ed111e1c742e385c90192026a009c00103f20016002811a8023192c9ac802304210016002866d0022001c0098571006200d401b8045022a027402184d91052043c100404580020d8c97b40438f1a035406c4037aaca015201ac055002615c40ac836d006a3f5c8e3403582b200c401b871f01b2162c0218035013a0faa021c06906da05fc80f811502f6027426c403780020564002866d0b3a3e8c01ac243022900c60098571000200cc1b483f70ff2397c7a382250ae217ec01880d900aa0c843ad85e9238e00dc37b807323fd007e1f1814700c900160098011000a00c43744005823621944008005100a00ca002c01f0022001404e8208803f0004008804325ed004e3bc8000800b000402a92d901bd00061ac801f02b20004336815b0b4a0d9c01983610026011c3a0400182b6007c0ac85a506ce00cc1b08063031217fc05e8519000e00040d88005002605a461d81b51ba601140cb40138e620452002c0610a32016402f801703a2359401a884d108e1e9442f81210dce5b8c07286c70d3a13bc05a85b90b9606d41748737076100060ad801f02b216941b3803303360d840098063031217fc05e8519036e01c40b18167006a211c42f86e70d8e001402c805f000219a436580b5030a54fc02e400582b217fc653806d00a215fc2b98004803f02f400f85190621007e0ad8063031217fc02f801e800f001c00a85708003017c000805680df19b4406842b1d69007e2d280eb0462447c0008057031e08dc2bf8573003e00a202bc059002e19a402b40658cd200aa001c0032d19017e00182e080b3000c16f400b8006002a02ac003023d014e001832e8057000c015405180060bc2024c0030091013e0018272809b000c148403d8006081201dc003056100e60018f1c806f000c474403580060a0a018c00302f900be0018ea8805b000c9a9402780064cf2012c0032691008e0019258803f000c733401d80061aea00ac00304aa076a008c00300a90036142806680134444001c01100121b542f5801d2ee6003423f84c7002a003c0018ef90149007600a8003001a0074012824c803b0054004803100221b1c06780d7016e000c0068061003e145c6e9867302b21b5409183230f4a044c43281f90dca041c1a2962d034a39e400e8d5f00b602b200fc0090bd6004400a8003001a0f8c00f800f056a05e437e82fd205202e200fc00907c6004400a80cf01ae000c00680310b62008c09284e500320a9c0d4862d003d008e00885b10006003419986d30cca029200fc5fd00764bcc756401d8006003411c4015801a000c040801d001a000c260823f0d8a0c4409c860b002a19a473e40158006003400a401d80060034040800d0062004403283fd0f3214f2008c003001a1952002c13b04ad000e0018005002200240fc80bb00b61e52004c00905d1004600680310a2e141400e801102b2077c19982210446180a008c37d0061000e00e800d006200440ac801f065201a4184836507f2329c28b8003066608841048223029d007e008801d00620564821811a8023007407580310a2e00340088380803b00c400f80eb006205640048401003a008c16e819704121cec39c80270986039c019858506fe0132013c0310046056c00282dd0e76096439c801d001210042b8800d06a20ca443d803306fe4d2c19b8693033e) (ReplayFast.packedGroup 4 0x5627980548027177402a401180ea0152007d30b00a900362eb805480170db405f40098a1a0152001c3cf017d000605f800100aa000c284831080070014004800305de17143348571001609440258085080a052c31b87390055002e004800305de121c2e28669000e034401c82f702961cec39c83170d7d0026002800305de121418c85710012004c00f4009800a000c334857100ce0a14053804b007e002a001c00302021362001c00500aa02fc0048159003a000c00380d1019615c40ee85fd0ef2019c2d2800b0a12009c61d873b0e720c5c6d58367006604bc0388ca7004202c412b400b8b4a17f43348285014e00ac0288645034614e42f887170d82140c04786050051002600280df0012007404882fa8013001402a801d0006001c06581dd0a12019c01d953701a215c42fe81270012002c114800f2802093439f92571e8a008400a8187029201bc06c400b819a1cec002837b0ae2046476384ea8013001402a803b2a6e15c400385090bfa0ad4113823300121d943b4876f019a09dc3fa860500d602a40a481b3052e18b42aa806f056602c47b082eb166d000e002801d03ba094400582c307fa15c401180251cfe00340018067011a033413b8ecf0cc2027c133400d800a00740ee800b004600941618571044e0ff434782510bfa))) (q (ReplayFast.packedGroup 3 0x6c00180050e3200644218e5f0b1e003400481e10cda1e347d1814b002a004c09e4025804201ec05e8009003a0404096801b0daa375a005c0030012002c015402180ce00460cd80038236000c00e81f509b1003e0e9800080070084011800301e6009c0954003800600740ee802502b2023401781bb0146003c3668011104e19b43ec82d9048209fa012c00303ba0094017c02703bd009600e81bb01460094366801104c6099433982850611008600e80230002074c00180bd001a1634010402d83ca02fa015d559017d00a640280be800b00142b8402780aa03dc05f40258f960152010d14d017d007e05f8c8100a9) (q (ReplayFast.packedGroup 2 0xc00080bd003e0452000c007000a000c00e80bd003221344008021032a536c0048001001e005c016925702b2002c0148032801700440038005003a1c6411480dd106a0ab41054009800600140038025017a006442688010052002401981490e3222340ac80bb0015002600180bd0032213440080290066) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37935 : (runProg 6 (evenMask 217) (s37935,get4 s37935 0) p37935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h63 h64 h78 h80 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z820 80),Z5014,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6304 u24 24) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R Z7760 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z177,Z3879,Z177,Z177⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5171 u63 63) u78 78) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1924 109),Z6664,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2670⟩,⟨⟨Z335,(R (R Z4511 u63 63) u127 127),Z335,Z335⟩,⟨Z1310,(R (R Z5442 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u56 Z2057 56),(R (R Z7115 u24 24) u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2964⟩,⟨⟨(R u43 Z525 43),Z4838,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1493,(R (R Z5746 u63 63) u127 127),Z1493,Z1493⟩,⟨(R u107 Z2239 107),(R (R Z7509 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,(R (R Z5056 u63 63) u127 127),Z894,Z894⟩,⟨Z1778,Z6428,Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z7837,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4120 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5215,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1968,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1968,Z1968⟩,(R u56 Z2745 56)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4604,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1350,(R (R Z5597 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2080,(R (R Z7234 u24 24) u88 88),Z2080,Z2080⟩,Z2989⟩,⟨⟨(R Z587 u16 16),(R (R Z4875 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1515,Z5774,Z1515,Z1515⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7639 u24 24) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R (R Z5087 u63 63) u78 78) u127 127),Z936,Z936⟩,⟨Z1847,(R (R Z6478 u24 24) u88 88),Z1847,Z1847⟩,(R u113 Z2549 113)⟩,⟨⟨Z262,(R (R (R Z4188 u63 63) u78 78) u127 127),Z262,Z262⟩,⟨Z1146,Z5280,Z1146,Z1146⟩,⟨Z1988,(R (R Z6905 u24 24) u88 88),Z1988,Z1988⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z440 65),Z4704,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,(R (R Z5646 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2155,Z7281,Z2155,Z2155⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u45 Z628 45),(R Z4915 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1571 u78 78),Z5830,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2320 109),(R (R (R Z7658 u24 24) u30 30) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z997,(R Z5143 u78 78),Z997,Z997⟩,⟨Z1875,(R Z6564 u92 92),Z1875,Z1875⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z298 u78 78),Z4340,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1281,Z5357,Z1281,Z1281⟩,⟨Z2029,(R (R Z6980 u24 24) u88 88),Z2029,Z2029⟩,(R u56 Z2852 56)⟩,⟨⟨Z495,(R Z4761 u78 78),Z495,Z495⟩,⟨Z1418,Z5696,Z1418,Z1418⟩,⟨(R u43 Z2214 43),(R Z7447 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z747 u16 16),Z4960,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1619 u87 87),Z6012,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2336 45),(R (R Z7688 u30 30) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 (R Z824 u78 78) 80),Z5023,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1742,(R Z6312 u92 92),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7773 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z4012,Z182,Z182⟩,⟨Z1077,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1077,Z1077⟩,⟨(R u109 Z1936 109),(R (R Z6719 u24 24) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z348,(R (R Z4551 u63 63) u127 127),Z348,Z348⟩,⟨Z1317,(R (R Z5463 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u56 Z2061 56),(R (R Z7190 u24 24) u88 88),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u107 Z545 107),Z4849,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1498,Z5755,Z1498,Z1498⟩,⟨(R u43 Z2244 43),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R Z5066 u78 78),Z920,Z920⟩,⟨Z1782,(R (R Z6452 u24 24) u88 88),Z1782,Z1782⟩,(R u113 Z2517 113)⟩,⟨⟨(R u65 Z227 65),(R Z4142 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R (R Z5246 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1973,(R (R Z6824 u24 24) u88 88),Z1973,Z1973⟩,(R u56 Z2750 56)⟩,⟨⟨(R u80 Z384 80),(R (R Z4620 u63 63) u127 127),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1354 u92 92),Z5609,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2088,(R Z7239 u30 30),Z2088,Z2088⟩,Z2997⟩,⟨⟨(R Z591 u16 16),Z4884,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1546,(R (R Z5782 u63 63) u127 127),Z1546,Z1546⟩,⟨(R u45 Z2300 45),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z971,(R Z5117 u78 78),Z971,Z971⟩,⟨Z1856,(R (R Z6488 u24 24) u88 88),Z1856,Z1856⟩,(R u113 Z2553 113)⟩,⟨⟨Z270,Z4216,Z270,Z270⟩,⟨(R u23 Z1162 23),Z5293,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1992,(R (R Z6947 u24 24) u88 88),Z1992,Z1992⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨Z459,(R (R Z4708 u63 63) u127 127),Z459,Z459⟩,⟨Z1400,Z5661,Z1400,Z1400⟩,⟨Z2178,(R (R Z7423 u24 24) u88 88),Z2178,Z2178⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z660 109),Z4921,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,(R (R Z5842 u63 63) u127 127),Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R (R Z7664 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩⟩,⟨⟨⟨Z158,Z3848,Z158,Z158⟩,⟨Z1004,(R Z5150 u78 78),Z1004,Z1004⟩,⟨Z1879,(R Z6578 u30 30),Z1879,Z1879⟩,(R u113 Z2617 113)⟩,⟨⟨Z305,(R (R Z4465 u63 63) u127 127),Z305,Z305⟩,⟨Z1287,(R (R Z5372 u63 63) u127 127),Z1287,Z1287⟩,⟨Z2044,(R Z7002 u30 30),Z2044,Z2044⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z505,Z4769,Z505,Z505⟩,⟨Z1425,(R (R Z5707 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u107 Z2226 107),(R Z7455 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z752 80),(R (R Z4990 u63 63) u127 127),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z6056 u24 24) u88 88),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),(R Z7703 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 (R Z829 u78 78) 80),Z5029,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1768,Z6326,Z1768,Z1768⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7782 u30 30),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z186,(R (R Z4048 u63 63) u127 127),Z186,Z186⟩,⟨(R Z1091 u87 87),(R Z5185 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1955,(R (R Z6752 u24 24) u88 88),Z1955,Z1955⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z352 u87 87),Z4562,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1327,Z5483,Z1327,Z1327⟩,⟨(R u56 Z2065 56),Z7196,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2979⟩,⟨⟨(R u107 Z554 107),Z4859,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1504,Z5761,Z1504,Z1504⟩,⟨(R u43 Z2251 43),(R (R Z7574 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,(R (R (R Z5072 u63 63) u78 78) u127 127),Z924,Z924⟩,⟨(R u107 Z1818 107),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z237 65),(R Z4160 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,Z5258,Z1138,Z1138⟩,⟨Z1980,(R Z6840 u92 92),Z1980,Z1980⟩,Z2770⟩,⟨⟨Z392,Z4656,Z392,Z392⟩,⟨(R Z1359 u92 92),(R (R Z5616 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2099 u120 120),(R Z7255 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u80 Z602 80),(R Z4904 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1554,(R (R Z5795 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u45 Z2311 45),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z984 u87 87),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1862,Z6502,Z1862,Z1862⟩,(R u113 Z2557 113)⟩,⟨⟨Z285,Z4246,Z285,Z285⟩,⟨(R u23 Z1166 23),(R (R Z5302 u63 63) u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1996,(R (R Z6971 u24 24) u88 88),Z1996,Z1996⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨Z472,Z4739,Z472,Z472⟩,⟨(R Z1408 u92 92),Z5674,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2201,(R (R Z7428 u24 24) u88 88),Z2201,Z2201⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4940,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u23 Z1583 23),(R (R Z5862 u63 63) u127 127),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2328 109),(R (R Z7670 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨Z1019,(R Z5158 u78 78),Z1019,Z1019⟩,⟨Z1885,(R Z6592 u30 30),Z1885,Z1885⟩,(R u56 Z2640 56)⟩,⟨⟨(R u23 Z310 23),Z4476,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1296,Z5385,Z1296,Z1296⟩,⟨Z2049,Z7012,Z2049,Z2049⟩,(R u113 Z2934 113)⟩,⟨⟨Z509,Z4789,Z509,Z509⟩,⟨(R Z1436 u60 60),Z5718,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2230 107),Z7477,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3199 128)⟩,⟨⟨Z764,Z5000,Z764,Z764⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6148,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z7736 u30 30) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5041 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z6342,Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R Z7788 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,⟨Z1101,Z5206,Z1101,Z1101⟩,⟨Z1964,(R (R Z6781 u24 24) u88 88),Z1964,Z1964⟩,(R u113 Z2726 113)⟩,⟨⟨Z360,(R (R Z4586 u63 63) u127 127),Z360,Z360⟩,⟨Z1340,(R (R Z5498 u63 63) u127 127),Z1340,Z1340⟩,⟨(R u56 Z2069 56),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u124 Z2985 124)⟩,⟨⟨Z559,(R (R Z4867 u63 63) u127 127),Z559,Z559⟩,⟨Z1509,Z5768,Z1509,Z1509⟩,⟨(R u107 Z2272 107),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,(R Z5079 u78 78),Z931,Z931⟩,⟨(R u107 Z1830 107),(R (R Z6466 u24 24) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2529 49)⟩,⟨⟨Z249,(R Z4172 u78 78),Z249,Z249⟩,⟨(R Z1142 u88 88),Z5270,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,(R Z6851 u30 30),Z1984,Z1984⟩,Z2780⟩,⟨⟨Z406,(R (R Z4689 u63 63) u127 127),Z406,Z406⟩,⟨Z1365,(R (R Z5637 u63 63) u127 127),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7261 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z618,(R Z4911 u78 78),Z618,Z618⟩,⟨(R Z1566 u78 78),(R (R Z5816 u63 63) u127 127),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2315 109),(R (R (R Z7654 u24 24) u30 30) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R Z5136 u78 78),Z989,Z989⟩,⟨Z1867,(R Z6540 u92 92),Z1867,Z1867⟩,(R u49 Z2586 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4251 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5326 u63 63) u127 127),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2020,(R (R Z6976 u24 24) u88 88),Z2020,Z2020⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z478,(R Z4755 u78 78),Z478,Z478⟩,⟨Z1412,(R (R Z5686 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2205,(R Z7434 u92 92),Z2205,Z2205⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z696 u30 30),Z4947,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1599,(R (R Z5984 u24 24) u88 88),Z1599,Z1599⟩,⟨(R u45 Z2332 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3543⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5165 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1889,Z6624,Z1889,Z1889⟩,(R u124 Z2663 124)⟩,⟨⟨Z328,Z4492,Z328,Z328⟩,⟨Z1305,(R (R Z5396 u63 63) u127 127),Z1305,Z1305⟩,⟨Z2053,(R (R (R Z7109 u24 24) u30 30) u88 88),Z2053,Z2053⟩,Z2952⟩,⟨⟨(R u43 Z516 43),Z4811,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,Z5733,Z1477,Z1477⟩,⟨(R u107 Z2235 107),(R (R Z7504 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u80 Z810 80),Z5010,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u128 Z1655 128),(R Z6198 u30 30),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7745 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z821 80),Z5015,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6306,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R Z7763 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z1042,(R Z5172 u78 78),Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z6666,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u124 Z2674 124)⟩,⟨⟨Z341,(R (R Z4512 u63 63) u127 127),Z341,Z341⟩,⟨Z1311,Z5448,Z1311,Z1311⟩,⟨Z2058,(R (R Z7128 u30 30) u92 92),Z2058,Z2058⟩,Z2965⟩,⟨⟨(R u43 Z530 43),Z4843,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1494,(R (R Z5752 u63 63) u127 127),Z1494,Z1494⟩,⟨(R u107 Z2240 107),(R Z7527 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,(R Z5057 u78 78),Z904,Z904⟩,⟨Z1779,Z6436,Z1779,Z1779⟩,(R u113 Z2513 113)⟩,⟨⟨(R u65 Z221 65),(R Z4124 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5220,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1969,(R (R (R Z6820 u24 24) u30 30) u88 88),Z1969,Z1969⟩,(R u56 Z2747 56)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4617 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1351,Z5598,Z1351,Z1351⟩,⟨Z2082,(R (R Z7235 u24 24) u88 88),Z2082,Z2082⟩,Z2990⟩,⟨⟨(R Z588 u16 16),Z4876,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1516,Z5777,Z1516,Z1516⟩,⟨(R u107 Z2277 107),(R (R Z7640 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z941 23),(R Z5094 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1849,(R (R Z6482 u24 24) u88 88),Z1849,Z1849⟩,(R u113 Z2550 113)⟩,⟨⟨Z263,Z4204,Z263,Z263⟩,⟨(R Z1147 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1989,(R Z6908 u30 30),Z1989,Z1989⟩,Z2785⟩,⟨⟨(R u65 Z446 65),(R (R Z4705 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R (R Z5652 u63 63) u127 127),Z1397,Z1397⟩,⟨Z2175,(R (R Z7399 u24 24) u88 88),Z2175,Z2175⟩,Z3105⟩,⟨⟨(R u45 Z634 45),(R Z4916 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R (R Z5831 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R (R Z7661 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩⟩,⟨⟨⟨Z146,Z3831,Z146,Z146⟩,⟨Z998,(R (R (R Z5147 u63 63) u78 78) u127 127),Z998,Z998⟩,⟨Z1876,(R Z6570 u30 30),Z1876,Z1876⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z299 u78 78),Z4361,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1283,Z5358,Z1283,Z1283⟩,⟨Z2035,(R Z6983 u30 30),Z2035,Z2035⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z499,(R Z4763 u78 78),Z499,Z499⟩,⟨Z1419,(R (R Z5697 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u43 Z2221 43),(R Z7449 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z748 u16 16),Z4961,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6044,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),(R Z7695 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 (R Z825 u78 78) 80),Z5024,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1754,(R Z6314 u30 30),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7774 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z183,(R (R Z4045 u63 63) u127 127),Z183,Z183⟩,⟨Z1088,(R Z5178 u78 78),Z1088,Z1088⟩,⟨Z1939,Z6723,Z1939,Z1939⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z349 u87 87),(R (R Z4552 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1321,(R (R Z5472 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2062,Z7191,Z2062,Z2062⟩,(R u124 Z2975 124)⟩,⟨⟨(R u107 Z547 107),Z4850,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1499,Z5756,Z1499,Z1499⟩,⟨(R u43 Z2246 43),(R (R (R Z7569 u24 24) u30 30) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z5067 u78 78),Z921,Z921⟩,⟨Z1784,(R (R (R Z6454 u24 24) u88 88) u92 92),Z1784,Z1784⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z231 65),(R Z4144 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,Z5248,Z1128,Z1128⟩,⟨Z1975,(R (R Z6825 u24 24) u88 88),Z1975,Z1975⟩,Z2754⟩,⟨⟨Z386,Z4644,Z386,Z386⟩,⟨(R Z1355 u92 92),Z5610,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2090,Z7246,Z2090,Z2090⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u80 Z592 80),(R (R Z4893 u63 63) u127 127),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1547,(R (R Z5788 u63 63) u127 127),Z1547,Z1547⟩,⟨(R u45 Z2301 45),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z972,(R Z5121 u78 78),Z972,Z972⟩,⟨Z1858,(R Z6494 u92 92),Z1858,Z1858⟩,(R u113 Z2554 113)⟩,⟨⟨Z276,Z4224,Z276,Z276⟩,⟨(R u23 Z1163 23),(R (R Z5297 u63 63) u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1993,(R (R Z6959 u24 24) u88 88),Z1993,Z1993⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨Z465,(R (R Z4730 u63 63) u127 127),Z465,Z465⟩,⟨Z1403,(R (R Z5662 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2180,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2180,Z2180⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z663 109),Z4929,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1577 23),(R (R Z5846 u63 63) u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2325 109),(R (R Z7665 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3467⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1005,(R Z5151 u78 78),Z1005,Z1005⟩,⟨Z1880,(R Z6582 u30 30),Z1880,Z1880⟩,Z2626⟩,⟨⟨Z307,(R (R Z4466 u63 63) u127 127),Z307,Z307⟩,⟨Z1290,Z5373,Z1290,Z1290⟩,⟨Z2046,(R Z7005 u30 30),Z2046,Z2046⟩,Z2893⟩,⟨⟨(R Z506 u78 78),Z4773,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1427,Z5711,Z1427,Z1427⟩,⟨(R u107 Z2227 107),(R Z7456 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u80 Z753 80),Z4992,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1625,Z6088,Z1625,Z1625⟩,⟨(R u109 Z2357 109),Z7709,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5034,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z6328,Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R Z7783 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,(R Z4050 u78 78),Z187,Z187⟩,⟨Z1093,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1093,Z1093⟩,⟨Z1956,Z6757,Z1956,Z1956⟩,(R u113 Z2719 113)⟩,⟨⟨Z353,Z4568,Z353,Z353⟩,⟨(R Z1333 u30 30),(R (R Z5487 u63 63) u127 127),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u56 Z2066 56),Z7200,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2982⟩,⟨⟨(R u107 Z556 107),Z4860,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1505,Z5763,Z1505,Z1505⟩,⟨(R u107 Z2269 107),(R (R Z7576 u24 24) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5075 u78 78),Z926,Z926⟩,⟨(R u107 Z1819 107),(R (R (R Z6460 u24 24) u30 30) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z239 65),(R Z4162 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1139,Z5266,Z1139,Z1139⟩,⟨Z1981,(R Z6842 u92 92),Z1981,Z1981⟩,Z2777⟩,⟨⟨(R u80 Z394 80),(R (R Z4669 u63 63) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1360,(R (R Z5624 u63 63) u127 127),Z1360,Z1360⟩,⟨(R Z2100 u120 120),(R Z7257 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 Z604 80),(R Z4905 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1556,Z5797,Z1556,Z1556⟩,⟨(R u45 Z2312 45),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),(R Z5127 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1863,Z6526,Z1863,Z1863⟩,(R u113 Z2558 113)⟩,⟨⟨Z286,Z4248,Z286,Z286⟩,⟨(R u23 Z1167 23),Z5305,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2006,(R (R (R Z6972 u24 24) u88 88) u92 92),Z2006,Z2006⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z475,Z4741,Z475,Z475⟩,⟨(R Z1409 u92 92),(R (R Z5679 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2202,(R (R Z7429 u24 24) u88 88),Z2202,Z2202⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z693 u16 16),Z4942,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1584,(R (R Z5868 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2329,(R (R Z7673 u24 24) u88 88),Z2329,Z2329⟩,Z3531⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1025,(R Z5160 u78 78),Z1025,Z1025⟩,⟨Z1886,(R Z6594 u30 30),Z1886,Z1886⟩,(R u56 Z2647 56)⟩,⟨⟨(R u23 Z314 23),Z4480,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1301,(R (R Z5389 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2050,Z7024,Z2050,Z2050⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z510 u78 78),Z4791,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1437 u60 60),Z5720,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2232 107),(R (R Z7489 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3200 128)⟩,⟨⟨Z776,(R (R Z5001 u63 63) u127 127),Z776,Z776⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6156,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R (R Z7738 u30 30) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5042,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z6344,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R Z7791 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,(R (R Z4117 u63 63) u127 127),Z191,Z191⟩,⟨Z1102,(R (R Z5207 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1965,(R Z6784 u30 30),Z1965,Z1965⟩,Z2731⟩,⟨⟨Z366,(R (R Z4587 u63 63) u127 127),Z366,Z366⟩,⟨Z1341,(R (R Z5502 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2076,(R (R (R Z7229 u24 24) u30 30) u88 88),Z2076,Z2076⟩,(R u124 Z2986 124)⟩,⟨⟨Z565,Z4868,Z565,Z565⟩,⟨Z1510,Z5769,Z1510,Z1510⟩,⟨(R u107 Z2273 107),(R (R (R Z7634 u24 24) u30 30) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R Z5082 u78 78),Z932,Z932⟩,⟨Z1833,(R (R Z6470 u24 24) u88 88),Z1833,Z1833⟩,(R u49 Z2530 49)⟩,⟨⟨Z256,(R Z4182 u78 78),Z256,Z256⟩,⟨(R Z1143 u88 88),Z5271,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1985,Z6857,Z1985,Z1985⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4690 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5638,Z1366,Z1366⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7263 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u45 Z622 45),(R Z4912 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1568 u78 78),Z5818,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2316 109),(R (R (R Z7655 u24 24) u30 30) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R (R (R Z5137 u63 63) u78 78) u127 127),Z991,Z991⟩,⟨Z1869,(R Z6548 u92 92),Z1869,Z1869⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4252 u63 63) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R (R Z5351 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2021,(R (R Z6977 u24 24) u88 88),Z2021,Z2021⟩,(R u56 Z2841 56)⟩,⟨⟨Z483,(R Z4757 u78 78),Z483,Z483⟩,⟨Z1414,Z5687,Z1414,Z1414⟩,⟨Z2206,(R Z7435 u30 30),Z2206,Z2206⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4950,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1601,(R Z5992 u92 92),Z1601,Z1601⟩,⟨(R u45 Z2333 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3559⟩⟩,⟨⟨⟨Z174,Z3876,Z174,Z174⟩,⟨(R Z1038 u88 88),(R Z5166 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1890,Z6630,Z1890,Z1890⟩,Z2664⟩,⟨⟨Z330,Z4496,Z330,Z330⟩,⟨Z1306,(R (R Z5407 u63 63) u127 127),Z1306,Z1306⟩,⟨Z2054,(R (R Z7110 u24 24) u88 88),Z2054,Z2054⟩,Z2953⟩,⟨⟨(R u43 Z519 43),(R (R Z4812 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1489 u30 30),(R (R Z5737 u63 63) u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z7506 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u80 Z811 80),(R (R Z5011 u63 63) u127 127),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6210,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7755 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z822 80),(R (R Z5020 u63 63) u127 127),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6308,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),(R Z7770 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z180,(R Z3980 u78 78),Z180,Z180⟩,⟨(R u23 Z1044 23),(R Z5173 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1930 109),Z6692,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2677 u120 120)⟩,⟨⟨Z344,(R (R Z4549 u63 63) u127 127),Z344,Z344⟩,⟨Z1315,(R (R Z5453 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u56 Z2059 56),Z7146,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z2969 u60 60)⟩,⟨⟨(R u43 Z531 43),Z4847,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1495,Z5753,Z1495,Z1495⟩,⟨(R u107 Z2241 107),Z7543,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R Z5064 u78 78),Z906,Z906⟩,⟨Z1780,Z6444,Z1780,Z1780⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z225 65),(R Z4128 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5221 u63 63) u127 127),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1970,(R (R Z6821 u24 24) u88 88),Z1970,Z1970⟩,(R u56 Z2748 56)⟩,⟨⟨Z380,(R (R Z4618 u63 63) u127 127),Z380,Z380⟩,⟨Z1352,(R (R Z5607 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2084,(R (R Z7236 u24 24) u88 88),Z2084,Z2084⟩,Z2991⟩,⟨⟨Z589,Z4878,Z589,Z589⟩,⟨Z1517,(R (R Z5778 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7641 u24 24) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z953 23),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1850,(R (R Z6484 u24 24) u88 88),Z1850,Z1850⟩,(R u113 Z2551 113)⟩,⟨⟨Z265,Z4206,Z265,Z265⟩,⟨(R u23 Z1160 23),Z5287,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1990,(R (R Z6934 u24 24) u88 88),Z1990,Z1990⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z4706 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,Z5653,Z1398,Z1398⟩,⟨Z2176,(R (R Z7411 u24 24) u88 88),Z2176,Z2176⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 Z657 109),(R Z4919 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R (R Z5837 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R (R Z7662 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩⟩,⟨⟨⟨Z149,Z3832,Z149,Z149⟩,⟨Z999,(R Z5148 u78 78),Z999,Z999⟩,⟨Z1877,(R Z6574 u30 30),Z1877,Z1877⟩,(R u113 Z2614 113)⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨Z1284,Z5361,Z1284,Z1284⟩,⟨Z2041,(R (R Z6992 u30 30) u92 92),Z2041,Z2041⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z500,(R Z4766 u78 78),Z500,Z500⟩,⟨Z1421,Z5700,Z1421,Z1421⟩,⟨(R u43 Z2223 43),(R Z7451 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z4965 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1621 u127 127),Z6052,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2338 45),(R Z7697 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 (R Z826 u78 78) 80),Z5027,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1755,Z6318,Z1755,Z1755⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7776 u30 30),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z184,(R (R Z4046 u63 63) u127 127),Z184,Z184⟩,⟨(R Z1089 u87 87),(R Z5181 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1943,(R (R Z6736 u24 24) u88 88),Z1943,Z1943⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z350 u87 87),Z4556,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨(R u56 Z2063 56),(R Z7192 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u107 Z548 107),Z4854,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1500,Z5759,Z1500,Z1500⟩,⟨(R u43 Z2247 43),(R (R Z7571 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R Z5068 u78 78),Z922,Z922⟩,⟨(R u43 Z1789 43),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u65 Z232 65),(R Z4152 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5252,Z1129,Z1129⟩,⟨Z1976,(R (R Z6826 u24 24) u88 88),Z1976,Z1976⟩,Z2768⟩,⟨⟨(R u80 Z388 80),(R (R Z4646 u63 63) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1356 u92 92),Z5611,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2093,(R (R Z7248 u30 30) u92 92),Z2093,Z2093⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z593,(R (R Z4897 u63 63) u127 127),Z593,Z593⟩,⟨Z1550,Z5789,Z1550,Z1550⟩,⟨(R u45 Z2309 45),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R Z5122 u78 78),Z982,Z982⟩,⟨Z1859,(R Z6496 u92 92),Z1859,Z1859⟩,(R u113 Z2555 113)⟩,⟨⟨Z277,Z4232,Z277,Z277⟩,⟨(R u23 Z1164 23),Z5298,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1994,(R Z6961 u92 92),Z1994,Z1994⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z470,(R (R Z4732 u63 63) u127 127),Z470,Z470⟩,⟨Z1404,Z5666,Z1404,Z1404⟩,⟨Z2199,(R (R (R Z7425 u24 24) u30 30) u88 88),Z2199,Z2199⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z664 109),Z4931,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,(R (R Z5852 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R (R Z7667 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩⟩,⟨⟨⟨Z160,Z3855,Z160,Z160⟩,⟨Z1009,(R Z5152 u78 78),Z1009,Z1009⟩,⟨Z1883,(R Z6584 u30 30),Z1883,Z1883⟩,Z2628⟩,⟨⟨(R u23 Z308 23),(R (R Z4467 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1292,Z5377,Z1292,Z1292⟩,⟨Z2047,(R Z7007 u30 30),Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z507 u78 78),Z4774,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,Z5712,Z1430,Z1430⟩,⟨(R u107 Z2228 107),(R Z7458 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u80 Z755 80),Z4996,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z6122 u24 24) u88 88),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z7733 u30 30) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5035 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z6332,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z7784 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,(R Z4052 u78 78),Z188,Z188⟩,⟨(R Z1094 u87 87),(R (R (R Z5192 u63 63) u78 78) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1959,Z6758,Z1959,Z1959⟩,(R u113 Z2720 113)⟩,⟨⟨Z354,Z4572,Z354,Z354⟩,⟨Z1338,(R (R Z5493 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2067,(R (R Z7215 u24 24) u88 88),Z2067,Z2067⟩,(R u124 Z2983 124)⟩,⟨⟨(R u107 Z557 107),Z4861,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1506,Z5766,Z1506,Z1506⟩,⟨(R u107 Z2270 107),(R Z7593 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R Z5076 u78 78),Z927,Z927⟩,⟨(R u107 Z1827 107),(R (R Z6462 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2527 49)⟩,⟨⟨Z244,(R Z4166 u78 78),Z244,Z244⟩,⟨Z1140,(R (R Z5267 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1982,(R Z6849 u30 30),Z1982,Z1982⟩,Z2778⟩,⟨⟨(R u80 Z397 80),(R (R Z4672 u63 63) u127 127),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1361,(R (R Z5631 u63 63) u127 127),Z1361,Z1361⟩,⟨(R Z2101 u120 120),(R Z7258 u30 30),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z609 80),(R Z4908 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1558,(R (R Z5806 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u109 Z2313 109),(R (R (R Z7652 u24 24) u30 30) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z986,(R Z5128 u78 78),Z986,Z986⟩,⟨Z1864,Z6528,Z1864,Z1864⟩,Z2575⟩,⟨⟨Z289,(R (R Z4249 u63 63) u127 127),Z289,Z289⟩,⟨(R u23 Z1168 23),(R (R Z5306 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2017,(R (R (R Z6973 u24 24) u30 30) u88 88),Z2017,Z2017⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨Z476,(R (R Z4750 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1410 u92 92),Z5681,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2203,(R (R Z7430 u24 24) u88 88),Z2203,Z2203⟩,(R Z3153 u127 127)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4943,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u23 Z1586 23),Z5972,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2330 45),(R (R Z7674 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3536⟩⟩,⟨⟨⟨Z166,Z3873,Z166,Z166⟩,⟨Z1031,(R Z5163 u78 78),Z1031,Z1031⟩,⟨Z1887,Z6620,Z1887,Z1887⟩,(R Z2652 u60 60)⟩,⟨⟨(R u23 Z317 23),Z4489,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1302,Z5392,Z1302,Z1302⟩,⟨Z2051,(R (R Z7083 u24 24) u88 88),Z2051,Z2051⟩,Z2942⟩,⟨⟨(R Z511 u78 78),Z4794,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1438 u60 60),(R (R Z5724 u63 63) u127 127),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2233 107),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3202⟩,⟨⟨(R u80 Z808 80),Z5002,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6186 u24 24) u88 88),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7739 u30 30) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5046 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R (R Z6356 u24 24) u88 88),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z7797,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,(R (R Z4118 u63 63) u127 127),Z192,Z192⟩,⟨Z1105,Z5209,Z1105,Z1105⟩,⟨Z1966,(R (R Z6794 u24 24) u88 88),Z1966,Z1966⟩,Z2734⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4588 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1342,(R (R Z5508 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2077,(R (R Z7232 u24 24) u88 88),Z2077,Z2077⟩,(R u124 Z2987 124)⟩,⟨⟨Z579,Z4869,Z579,Z579⟩,⟨Z1513,Z5772,Z1513,Z1513⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7635 u24 24) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,(R Z5083 u78 78),Z933,Z933⟩,⟨Z1837,(R (R Z6474 u24 24) u88 88),Z1837,Z1837⟩,(R u49 Z2531 49)⟩,⟨⟨Z258,(R Z4184 u78 78),Z258,Z258⟩,⟨(R Z1144 u88 88),(R (R Z5276 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,(R (R Z6889 u24 24) u88 88),Z1986,Z1986⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4691 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,(R (R Z5642 u63 63) u127 127),Z1367,Z1367⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7279,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u45 Z625 45),(R Z4913 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1569 u78 78),(R (R Z5822 u63 63) u127 127),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2317 109),(R (R (R Z7656 u24 24) u30 30) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z5138 u78 78),Z992,Z992⟩,⟨Z1870,(R Z6552 u92 92),Z1870,Z1870⟩,(R u113 Z2603 113)⟩,⟨⟨Z296,Z4276,Z296,Z296⟩,⟨Z1255,Z5353,Z1255,Z1255⟩,⟨Z2023,(R (R Z6978 u24 24) u88 88),Z2023,Z2023⟩,(R u56 Z2843 56)⟩,⟨⟨Z488,(R Z4758 u78 78),Z488,Z488⟩,⟨Z1415,(R (R Z5692 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u43 Z2212 43),Z7442,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z724,(R (R Z4951 u63 63) u127 127),Z724,Z724⟩,⟨Z1604,(R Z5994 u30 30),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R (R Z7682 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3560⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨(R Z1039 u92 92),(R Z5167 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z1892 45),Z6660,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u124 Z2668 124)⟩,⟨⟨Z331,(R (R Z4509 u63 63) u127 127),Z331,Z331⟩,⟨Z1307,(R (R Z5411 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u56 Z2055 56),(R (R Z7112 u24 24) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2956⟩,⟨⟨(R u43 Z521 43),Z4828,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1490 u30 30),(R (R Z5742 u63 63) u127 127),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z7507 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u80 Z812 80),Z5012,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u128 (R u80 Z1667 80) 128),Z6300,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7756 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z823 80),Z5022,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1731,(R Z6310 u92 92),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7771 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z181,Z4004,Z181,Z181⟩,⟨Z1076,(R Z5176 u78 78),Z1076,Z1076⟩,⟨(R u109 Z1931 109),Z6696,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z347 u87 87),(R (R Z4550 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1316,Z5462,Z1316,Z1316⟩,⟨Z2060,Z7149,Z2060,Z2060⟩,(R Z2972 u60 60)⟩,⟨⟨(R u107 Z542 107),(R (R Z4848 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1497,Z5754,Z1497,Z1497⟩,⟨(R u43 Z2243 43),(R (R Z7567 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R Z5065 u78 78),Z907,Z907⟩,⟨Z1781,(R (R Z6450 u24 24) u88 88),Z1781,Z1781⟩,(R u113 Z2516 113)⟩,⟨⟨(R u65 Z226 65),(R Z4140 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1126,Z5242,Z1126,Z1126⟩,⟨Z1972,(R (R Z6823 u24 24) u88 88),Z1972,Z1972⟩,(R u56 Z2749 56)⟩,⟨⟨(R u80 Z381 80),(R (R Z4619 u63 63) u127 127),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1353,Z5608,Z1353,Z1353⟩,⟨Z2086,(R Z7238 u92 92),Z2086,Z2086⟩,Z2992⟩,⟨⟨(R Z590 u16 16),(R (R Z4882 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1518,Z5781,Z1518,Z1518⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z970,(R Z5115 u78 78),Z970,Z970⟩,⟨Z1853,(R (R Z6486 u24 24) u88 88),Z1853,Z1853⟩,(R u113 Z2552 113)⟩,⟨⟨Z267,Z4208,Z267,Z267⟩,⟨(R u23 Z1161 23),(R (R Z5291 u63 63) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1991,(R Z6936 u92 92),Z1991,Z1991⟩,Z2787⟩,⟨⟨Z455,(R (R Z4707 u63 63) u127 127),Z455,Z455⟩,⟨Z1399,Z5657,Z1399,Z1399⟩,⟨Z2177,(R Z7413 u92 92),Z2177,Z2177⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1574 23),Z5838,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2323 109),(R (R Z7663 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3464⟩⟩,⟨⟨⟨Z152,Z3847,Z152,Z152⟩,⟨Z1003,(R Z5149 u78 78),Z1003,Z1003⟩,⟨Z1878,(R Z6576 u30 30),Z1878,Z1878⟩,(R u113 Z2616 113)⟩,⟨⟨Z302,Z4432,Z302,Z302⟩,⟨Z1286,(R (R Z5362 u63 63) u127 127),Z1286,Z1286⟩,⟨Z2043,(R Z6997 u92 92),Z2043,Z2043⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z501,(R (R (R Z4767 u63 63) u78 78) u127 127),Z501,Z501⟩,⟨Z1424,(R (R Z5701 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u43 Z2225 43),(R Z7453 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u80 Z751 80),Z4982,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z6054 u24 24) u88 88),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2339 45),(R Z7702 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R Z5028 u63 63) u127 127),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1756,Z6320,Z1756,Z1756⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7777 u30 30),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z185,(R (R Z4047 u63 63) u127 127),Z185,Z185⟩,⟨(R Z1090 u87 87),(R (R (R Z5182 u63 63) u78 78) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1950,Z6740,Z1950,Z1950⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z351 u87 87),Z4560,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1323,(R (R Z5480 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2064,(R Z7193 u30 30),Z2064,Z2064⟩,Z2978⟩,⟨⟨(R u107 Z551 107),(R (R Z4858 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R (R Z5760 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R (R Z7573 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R Z5071 u78 78),Z923,Z923⟩,⟨(R u107 Z1815 107),(R (R (R Z6457 u24 24) u30 30) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z233 65),(R Z4156 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,(R (R Z5257 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1979,(R (R Z6839 u30 30) u92 92),Z1979,Z1979⟩,Z2769⟩,⟨⟨(R u80 Z390 80),(R (R Z4648 u63 63) u127 127),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1357 u92 92),Z5612,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2096 u120 120),(R Z7251 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u80 Z596 80),(R (R Z4903 u63 63) u127 127),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1552,Z5791,Z1552,Z1552⟩,⟨(R u45 Z2310 45),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z983 u87 87),(R Z5125 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1860,(R Z6498 u30 30),Z1860,Z1860⟩,(R u113 Z2556 113)⟩,⟨⟨Z283,Z4236,Z283,Z283⟩,⟨(R u23 Z1165 23),Z5301,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1995,Z6964,Z1995,Z1995⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z471,(R Z4733 u78 78),Z471,Z471⟩,⟨(R Z1407 u92 92),(R (R Z5671 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2200,(R (R Z7426 u24 24) u88 88),Z2200,Z2200⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z665 u78 78),(R (R Z4936 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1580 23),(R (R Z5856 u63 63) u127 127),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2327 109),(R (R Z7669 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3495⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1018,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1018,Z1018⟩,⟨Z1884,(R Z6590 u30 30),Z1884,Z1884⟩,(R u56 Z2634 56)⟩,⟨⟨Z309,(R (R Z4468 u63 63) u127 127),Z309,Z309⟩,⟨Z1293,(R (R Z5381 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2048,Z7010,Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z4783 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1435 u60 60),(R (R Z5716 u63 63) u127 127),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2229 107),(R Z7459 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 Z758 80),Z4997,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z6124 u24 24) u88 88),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z7735 u30 30) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5036,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z6336,Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z7787 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z4056,Z189,Z189⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨Z1962,Z6759,Z1962,Z1962⟩,(R u113 Z2725 113)⟩,⟨⟨Z357,(R (R Z4585 u63 63) u127 127),Z357,Z357⟩,⟨Z1339,Z5494,Z1339,Z1339⟩,⟨(R u56 Z2068 56),(R (R Z7227 u24 24) u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u107 Z558 107),Z4863,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1507,(R (R Z5767 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7599 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,(R Z5078 u78 78),Z930,Z930⟩,⟨(R u107 Z1828 107),(R (R Z6464 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2528 49)⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨Z1141,Z5269,Z1141,Z1141⟩,⟨Z1983,(R Z6850 u30 30),Z1983,Z1983⟩,Z2779⟩,⟨⟨(R Z402 u88 88),Z4676,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1362,Z5632,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7259 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z615 u92 92),(R Z4909 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1563,(R (R Z5810 u63 63) u127 127),Z1563,Z1563⟩,⟨(R u109 Z2314 109),(R (R (R Z7653 u24 24) u30 30) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R Z5130 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,(R (R Z6534 u30 30) u92 92),Z1866,Z1866⟩,(R u49 Z2576 49)⟩,⟨⟨Z292,(R (R Z4250 u63 63) u127 127),Z292,Z292⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R Z5312 u63 63) u127 127),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z2018,(R (R Z6975 u24 24) u88 88),Z2018,Z2018⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z477,(R Z4752 u78 78),Z477,Z477⟩,⟨(R Z1411 u92 92),Z5685,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2204,(R (R Z7432 u24 24) u88 88),Z2204,Z2204⟩,Z3158⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4945,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u23 Z1589 23),(R (R Z5982 u24 24) u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2331 45),(R (R Z7675 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3540⟩⟩,⟨⟨⟨Z167,Z3874,Z167,Z167⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5164 u63 63) u78 78) u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1888,Z6622,Z1888,Z1888⟩,(R u124 Z2662 124)⟩,⟨⟨(R u23 Z320 23),Z4491,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1304,Z5395,Z1304,Z1304⟩,⟨(R u56 Z2052 56),(R (R (R Z7108 u24 24) u88 88) u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2946⟩,⟨⟨Z512,(R (R Z4798 u63 63) u127 127),Z512,Z512⟩,⟨Z1466,(R (R Z5731 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R (R (R Z7503 u24 24) u30 30) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3209⟩,⟨⟨(R u80 Z809 80),Z5007,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z6188 u24 24) u88 88),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7742 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z5050 u63 63) u127 127),Z883,Z883⟩,⟨Z1777,(R (R Z6404 u24 24) u88 88),Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z7804,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,(R (R Z4119 u63 63) u127 127),Z193,Z193⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨Z1967,(R (R Z6806 u24 24) u88 88),Z1967,Z1967⟩,(R u56 Z2736 56)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4600,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1343,Z5592,Z1343,Z1343⟩,⟨Z2079,(R (R Z7233 u24 24) u88 88),Z2079,Z2079⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z586 u16 16),Z4871,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1514,(R (R Z5773 u63 63) u127 127),Z1514,Z1514⟩,⟨(R u107 Z2275 107),(R (R Z7638 u24 24) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R Z5086 u78 78),Z934,Z934⟩,⟨Z1841,(R (R Z6476 u24 24) u88 88),Z1841,Z1841⟩,(R u49 Z2532 49)⟩,⟨⟨Z261,(R (R (R Z4186 u63 63) u78 78) u127 127),Z261,Z261⟩,⟨(R Z1145 u88 88),Z5278,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,Z6893,Z1987,Z1987⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z437 65),(R (R Z4692 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z5645,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7280,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u45 Z627 45),(R Z4914 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1570 u78 78),(R (R Z5827 u63 63) u127 127),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2319 109),(R (R (R Z7657 u24 24) u30 30) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z993,(R Z5140 u78 78),Z993,Z993⟩,⟨Z1873,(R Z6562 u92 92),Z1873,Z1873⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4312 u63 63) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1275,Z5355,Z1275,Z1275⟩,⟨Z2028,(R (R Z6979 u24 24) u88 88),Z2028,Z2028⟩,(R u56 Z2846 56)⟩,⟨⟨Z489,(R Z4760 u78 78),Z489,Z489⟩,⟨Z1416,Z5693,Z1416,Z1416⟩,⟨(R u43 Z2213 43),(R (R Z7444 u30 30) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4959,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1610,(R Z5996 u30 30),Z1610,Z1610⟩,⟨(R u45 Z2335 45),(R (R Z7683 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3564⟩⟩,⟨⟨⟨Z176,Z3878,Z176,Z176⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5170 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1918 109),Z6662,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u124 Z2669 124)⟩,⟨⟨Z333,(R (R Z4510 u63 63) u127 127),Z333,Z333⟩,⟨Z1309,(R (R Z5417 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2056,(R (R Z7114 u24 24) u88 88),Z2056,Z2056⟩,Z2963⟩,⟨⟨(R u43 Z522 43),(R (R Z4837 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1491 u30 30),Z5745,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2238 107),(R (R Z7508 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R u80 Z813 80),Z5013,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6302 u24 24) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7757 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37935 ok37935)
