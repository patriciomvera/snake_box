import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055768) (lf 57349) (lf 57349)) (node (lf 31339772796967) (lf 9298239963929923944478) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 1004417077253636134) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360920) (lf 140751447654460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 43432789794823) (lf 1597524) (lf 43432789794823) (lf 43432789794823)) (node (lf 140750441808032) (lf 12214501430) (lf 140750441808032) (lf 140750441808032)) (node (lf 7449944167) (lf 7674476113383164837896) (lf 7449944167) (lf 7449944167)) (lf 141304224686305)) (node (node (lf 8191210140627843072142) (lf 1135030264486920288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893197963) (lf 7527172407557188288576) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 87970460139534) (lf 130307900154029) (lf 130307900154029)) (lf 3359031)) (node (node (lf 95119232770189) (lf 113255335444504) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579145) (lf 1004396184519131144) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 855774093315080228) (lf 141303419347177) (lf 141303419347177)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 107212987596830) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161174) (lf 13691617356) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345441441) (lf 1044957720505810986) (lf 141302345441441) (lf 141302345441441)) (node (lf 1144052860663513322) (lf 1153055658179723332) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 5435924489) (lf 16913031292) (lf 5435924489) (lf 5435924489)) (node (lf 112163609419970) (lf 9372026953419035902006) (lf 112163609419970) (lf 112163609419970)) (node (lf 66528037642343) (lf 747672308961034248) (lf 66528037642343) (lf 66528037642343)) (lf 3252619)) (node (node (lf 160531180961796) (lf 1144001175226662936) (lf 160531180961796) (lf 160531180961796)) (node (lf 1062963875027697860) (lf 8855365002464456196160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574827) (lf 140748495519780) (lf 69826572574827) (lf 69826572574827)) (lf 3408193)) (node (node (lf 12819243175) (lf 900814494077878302) (lf 12819243175) (lf 12819243175)) (node (lf 974919) (lf 950363984375562252) (lf 974919) (lf 974919)) (node (lf 16846348531) (lf 936842186350624810) (lf 16846348531) (lf 16846348531)) (lf 3342703))) (node (node (node (lf 1677795335) (lf 109964250415176) (lf 1677795335) (lf 1677795335)) (node (lf 35738356211743) (lf 1144024268058640456) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 1099000916437008432) (lf 1876163) (lf 1876163)) (lf 139105000128748)) (node (node (lf 3691241495) (lf 1144019869408149568) (lf 3691241495) (lf 3691241495)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 140746615652360) (lf 136904835899593) (lf 136904835899593)) (lf 3375385)) (node (node (lf 12282290311) (lf 100061195714584) (lf 12282290311) (lf 12282290311)) (node (lf 8191291231262545068174) (lf 9371873840927309676616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 104464342564920) (lf 17114734831) (lf 17114734831)) (lf 3490121)) (node (node (lf 855780697633505422) (lf 105563719991326) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1630359) (lf 1004407180038225934) (lf 1630359) (lf 1630359)) (node (lf 139104933028069) (lf 8707718983484380266544) (lf 139104933028069) (lf 139104933028069)) (lf 3539321))) (node (node (node (lf 13624500363) (lf 900827140072210486) (lf 13624500363) (lf 13624500363)) (node (lf 1581121) (lf 138550008840276) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1071979319612260414) (lf 7047258149) (lf 7047258149)) (lf 9445881521099197104318)) (node (node (lf 10671579275) (lf 1117004870861127756) (lf 10671579275) (lf 10671579275)) (node (lf 128106595131529) (lf 139651802185806) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 792721504743063564) (lf 16846282987) (lf 16846282987)) (lf 3326245)) (node (node (lf 127555161342116) (lf 105558753935384) (lf 127555161342116) (lf 127555161342116)) (node (lf 62127843418185) (lf 1117005965339295822) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 1044942876427747396) (lf 62129856716849) (lf 62129856716849)) (lf 3490133)) (node (node (lf 132504104607917) (lf 8265060166213724373022) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584825608356753915930) (lf 122608298491966) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 936853181466918968) (lf 16577880247) (lf 16577880247)) (lf 138551552344099)))) (node (node (node (node (lf 155655) (lf 94568940027934) (lf 155655) (lf 155655)) (node (lf 34638307680295) (lf 12215222326) (lf 34638307680295) (lf 34638307680295)) (node (lf 778271) (lf 950356289807319082) (lf 778271) (lf 778271)) (node (lf 1153058410315186392) (lf 1071986461069115452) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10671480967) (lf 15033983072) (lf 10671480967) (lf 10671480967)) (node (lf 1614019) (lf 138550679928886) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 7674485120582419595272) (lf 7449927751) (lf 7449927751)) (lf 141303956250817)) (node (node (lf 123708011454623) (lf 1144046259834699888) (lf 123708011454623) (lf 123708011454623)) (node (lf 59928820162629) (lf 8855337980866691924032) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 792711603769704462) (lf 139104396091565) (lf 139104396091565)) (lf 3211577)) (node (node (lf 130304007577765) (lf 131948912214040) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 1004417075240370184) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419347121) (lf 792724797909237798) (lf 141303419347121) (lf 141303419347121)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 1135014319085289502) (lf 2617368583) (lf 2617368583)) (node (lf 35737953558553) (lf 16107536496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564909216) (lf 1098994318964588586) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14020088513050675347548) (lf 8781713142954398154832) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10035389090457404407816) (lf 17047249022) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 792708305234821128) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 1417381) (lf 112161729380376) (lf 1417381) (lf 1417381)) (node (lf 1062963875027648652) (lf 1116998268757901376) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826572574799) (lf 140748629737510) (lf 69826572574799) (lf 69826572574799)) (lf 3522881)) (node (node (lf 16040583345) (lf 1008900885134966814) (lf 16040583345) (lf 16040583345)) (node (lf 1777875) (lf 1044957718492545036) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 8707800044979138199594) (lf 2007157) (lf 2007157)) (lf 3457393))) (node (node (node (lf 13490004103) (lf 123158389948512) (lf 13490004103) (lf 13490004103)) (node (lf 1432213955031851062) (lf 1080976072298594380) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1892547) (lf 122609505796152) (lf 1892547) (lf 1892547)) (lf 69826975227967)) (node (node (lf 100066162565254) (lf 109964249694280) (lf 100066162565254) (lf 100066162565254)) (node (lf 44535120437257) (lf 113263388508236) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081641) (lf 1153029265873731592) (lf 16712081641) (lf 16712081641)) (lf 3490073)) (node (node (lf 127005875298439) (lf 12885426200) (lf 127005875298439) (lf 127005875298439)) (node (lf 1712209) (lf 9298276015816687157320) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 129753110380600) (lf 16040943823) (lf 16040943823)) (lf 3440973)) (node (node (lf 1071961176731336846) (lf 10603888670) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 16711950553) (lf 1071979316391034894) (lf 16711950553) (lf 16711950553)) (node (lf 1135043461982863588) (lf 8707800048277673082928) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3391869))) (node (node (node (lf 5167489029) (lf 12885450816) (lf 5167489029) (lf 5167489029)) (node (lf 35738222010417) (lf 1135030262943416416) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 140751649931332) (lf 7852564517) (lf 7852564517)) (lf 141304359002353)) (node (node (lf 1319053) (lf 1080977167783411747) (lf 1319053) (lf 1319053)) (node (lf 8560226109437932765320) (lf 16912449620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 140748226920460) (lf 1941613) (lf 1941613)) (lf 3326247)) (node (node (lf 127555161325704) (lf 1144019866924613656) (lf 127555161325704) (lf 127555161325704)) (node (lf 7583965261) (lf 9298276019115222040654) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 1044949473497514064) (lf 62129454063665) (lf 62129454063665)) (lf 3424599)) (node (node (lf 1378164161762451490) (lf 9371864810638310735902) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 2056403) (lf 130856044986478) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 140751447654456) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 13087637528)))) (node (node (node (node (lf 1335431) (lf 878301993499017246) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407757334) (lf 100067101540406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826975) (lf 122606955462698) (lf 1826975) (lf 1826975)) (node (lf 8389615731) (lf 9002947961154144174142) (lf 8389615731) (lf 8389615731))) (node (node (lf 927828394254614662) (lf 16107724912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 46734412161093) (lf 9298059833138968330294) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 87970057519112) (lf 16577798375) (lf 16577798375)) (lf 9482770506747171700928)) (node (node (lf 319523) (lf 819741997224149016) (lf 319523) (lf 319523)) (node (lf 100344827885064449117683724) (lf 7600977398250670227520) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 1062927584633257998) (lf 130307497500845) (lf 130307497500845)) (lf 3244349)) (node (node (lf 1062946280693907620) (lf 1144037459110920216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898653896) (lf 1099000913752653832) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 936839987327369254) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 100067102187574) (lf 11208302727) (lf 11208302727)) (node (lf 1405158271937331224) (lf 1080969475228827712) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942181) (lf 1004407182319927344) (lf 942181) (lf 942181)) (node (lf 14020088509751603462204) (lf 1153055660595642472) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3422740499) (lf 105564055699520) (lf 3422740499) (lf 3422740499)) (node (lf 5302181895) (lf 131954281152576) (lf 5302181895) (lf 5302181895)) (node (lf 132506789404873) (lf 7674647250169005228040) (lf 132506789404873) (lf 132506789404873)) (lf 3178765)) (node (node (lf 1368103) (lf 131952938975256) (lf 1368103) (lf 1368103)) (node (lf 100948774286038799349235726) (lf 9298276011418640646208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 96767761154096) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3293509)) (node (node (lf 16040419495) (lf 1144008873956327454) (lf 16040419495) (lf 16040419495)) (node (lf 1777815) (lf 122606285078542) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 1098975073886732336) (lf 68727597867109) (lf 68727597867109)) (lf 3342709))) (node (node (node (lf 2885787659) (lf 136350985551939) (lf 2885787659) (lf 2885787659)) (node (lf 12953575583) (lf 1008919577772163150) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 122608297689148) (lf 1990851) (lf 1990851)) (lf 14093884494345342271550)) (node (node (lf 1261038683667218440) (lf 1117002671837872200) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12101424440460528091144) (lf 136353133035596) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227)) (lf 3473695)) (node (node (lf 11879637129) (lf 688152) (lf 11879637129) (lf 11879637129)) (node (lf 5436465229) (lf 9150512914241415659596) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 107762877497404) (lf 17114718415) (lf 17114718415)) (lf 3408207)) (node (node (lf 1450157) (lf 138549069316126) (lf 1450157) (lf 1450157)) (node (lf 1007709) (lf 116009618112550) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 8707908134668730171440) (lf 8523800691) (lf 8523800691)) (lf 3359103))) (node (node (node (lf 13758734477) (lf 13422362691) (lf 13758734477) (lf 13758734477)) (node (lf 1441187618913452080) (lf 1144046258291196016) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 1098994321514725456) (lf 15638241477) (lf 15638241477)) (lf 141304358969569)) (node (node (lf 10551960965571011592206) (lf 131954482479188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 936825693676208140) (lf 68727060930637) (lf 68727060930637)) (lf 3326251)) (node (node (lf 1342130965958639626) (lf 1117002666804314136) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7584096337) (lf 1135043453861691476) (lf 7584096337) (lf 7584096337)) (node (lf 13577312604388730732592) (lf 140753058922600) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3318163)) (node (node (lf 133053122240674) (lf 1008893184392724510) (lf 133053122240674) (lf 133053122240674)) (node (lf 2056347) (lf 17181696160) (lf 2056347) (lf 2056347)) (node (lf 1693419988264583272) (lf 140753863868472) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 548888)))) (node (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 105015642742935) (lf 1135007173199233078) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818524) (lf 950367284923760682) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980599027) (lf 8560226106682844512324) (lf 16980599027) (lf 16980599027))) (node (node (lf 3288457225) (lf 16644595832) (lf 3288457225) (lf 3288457225)) (node (lf 46734412128261) (lf 9371864823832450269238) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781927) (lf 1062937482117349384) (lf 16577781927) (lf 16577781927)) (lf 9482761497348356702400)) (node (node (lf 1368227) (lf 86867055984664) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 9298077853035035983936) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1153035863346249742) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211583)) (node (node (lf 11879669927) (lf 1144050653250650136) (lf 11879669927) (lf 11879669927)) (node (lf 12544308438262509879364) (lf 950352989259120652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679219) (lf 1153029267886997542) (lf 7852679219) (lf 7852679219)) (lf 3162479))) (node (node (node (lf 13355835527) (lf 1409187) (lf 13355835527) (lf 13355835527)) (node (lf 173731159212093) (lf 1008916279237279816) (lf 173731159212093) (lf 173731159212093)) (node (lf 106994141370981130044981282) (lf 1004417077924724784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224719085)) (node (node (lf 1677910023) (lf 1116998271643877440) (lf 1677910023) (lf 1677910023)) (node (lf 13490512007) (lf 112163608428616) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 936823494652952584) (lf 15638257865) (lf 15638257865)) (lf 3440913)) (node (node (lf 10847144912192639614982) (lf 12214255640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967755) (lf 9298077857433082495048) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735783) (lf 1071953479075741744) (lf 140203907735783) (lf 140203907735783)) (lf 3375433)) (node (node (lf 12819161231) (lf 819741999237611550) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 1004396184921784334) (lf 1827015) (lf 1827015)) (node (lf 13724936103172250681444) (lf 1062946276330930224) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 17114325175) (lf 1144027566593523790) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 129757338239036) (lf 1876069) (lf 1876069)) (lf 141304358887615)) (node (node (lf 2080595987) (lf 1008918479804039244) (lf 2080595987) (lf 2080595987)) (node (lf 128107132035269) (lf 123159127523406) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1153055654153191432) (lf 16040960235) (lf 16040960235)) (lf 3195173)) (node (node (lf 15637815461) (lf 16912449560) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192783) (lf 9298239989218691383372) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 17181179964) (lf 62129856946257) (lf 62129856946257)) (lf 3375445)) (node (node (lf 1974449) (lf 9150485867354883948574) (lf 1974449) (lf 1974449)) (node (lf 679963) (lf 116010289201200) (lf 679963) (lf 679963)) (node (lf 17114800375) (lf 1153051258790969392) (lf 17114800375) (lf 17114800375)) (lf 3473791))) (node (node (node (lf 2080497671) (lf 13825761358) (lf 2080497671) (lf 2080497671)) (node (lf 106115624206496) (lf 105565330604086) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547845) (lf 1099005867393450088) (lf 16443547845) (lf 16443547845)) (lf 141304358772929)) (node (node (lf 105014166282383) (lf 139651063988308) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893214411) (lf 139654083887216) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091627) (lf 1153035863212032012) (lf 139104396091627) (lf 139104396091627)) (lf 3326257)) (node (node (lf 1053936882281627786) (lf 1080976068271767576) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573321) (lf 1004379691844468744) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 1099009161700474990) (lf 132507192107185) (lf 132507192107185)) (lf 3473761)) (node (node (lf 2007205) (lf 1144001175227105310) (lf 2007205) (lf 2007205)) (node (lf 8389402717) (lf 1004396186532397094) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988130267192) (lf 1062957271447273532) (lf 1693419988130267192) (lf 1693419988130267192)) (lf 112161125400600))))) (node (node (node (node (node (lf 90117) (lf 138549404860440) (lf 90117) (lf 90117)) (node (lf 34638441930791) (lf 9372026940224896368670) (lf 34638441930791) (lf 34638441930791)) (node (lf 794719) (lf 1044957720237375526) (lf 794719) (lf 794719)) (node (lf 1153058410315284712) (lf 1062977062656868412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671480971) (lf 15033172003) (lf 10671480971) (lf 10671480971)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1152998479547695112) (lf 7047274567) (lf 7047274567)) (lf 141304224686273)) (node (node (lf 8191210140077751713934) (lf 1117024659922944112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8634004080183119200394) (lf 7600959383852160712768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091621) (lf 936836692953399310) (lf 139104396091621) (lf 139104396091621)) (lf 3424567)) (node (node (lf 130303739125925) (lf 1117005965339246616) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 1004399483054063624) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1062939679261163556) (lf 132507057856721) (lf 132507057856721)) (lf 3195235))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1105927) (lf 1105927)) (node (lf 1107986125593821334) (lf 13825835086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345375905) (lf 1062965521945559082) (lf 141302345375905) (lf 141302345375905)) (node (lf 2072701) (lf 8707908152260916215888) (lf 2072701) (lf 2072701))) (node (node (lf 5436219405) (lf 17046683683) (lf 5436219405) (lf 5436219405)) (node (lf 1026932878649893058) (lf 9372062982216054931510) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454243913) (lf 7674593206973476683784) (lf 62129454243913) (lf 62129454243913)) (lf 3260675)) (node (node (lf 160535408844834) (lf 100067101294616) (lf 160535408844834) (lf 160535408844834)) (node (lf 936861435992506508) (lf 9150512907644345892928) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929871) (lf 792724804620124198) (lf 62129856929871) (lf 62129856929871)) (lf 3440961)) (node (node (lf 11879637135) (lf 918828892587393054) (lf 11879637135) (lf 11879637135)) (node (lf 581655) (lf 1004407179904008204) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 1044928579018129450) (lf 16577880243) (lf 16577880243)) (lf 3375473))) (node (node (node (lf 1677795333) (lf 11544059988) (lf 1677795333) (lf 1677795333)) (node (lf 69823350956087) (lf 927853684967718988) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 1004410480989077554) (lf 1876131) (lf 1876131)) (lf 140754468897004)) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 7674701293364533772296) (lf 16712016101) (lf 16712016101)) (lf 3408153)) (node (node (lf 15503646887) (lf 1116992771199516696) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297806) (lf 1080973869248577608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 107762877497400) (lf 16175194319) (lf 16175194319)) (lf 3539273)) (node (node (lf 1071961176731369638) (lf 109961766567966) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023575) (lf 1004417075643023374) (lf 2023575) (lf 2023575)) (node (lf 16980582645) (lf 1153025970023153712) (lf 16980582645) (lf 16980582645)) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 1144021519950659638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738356260921) (lf 139649520484436) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 140752455188542) (lf 7315693637) (lf 7315693637)) (lf 9445881518900173848766)) (node (node (lf 1319067) (lf 1135019267223158860) (lf 1319067) (lf 1319067)) (node (lf 128107132035209) (lf 15033172052) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 87970325921804) (lf 16040943819) (lf 16040943819)) (lf 3162407)) (node (node (lf 1044931881714614408) (lf 1080969471201902616) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436448841) (lf 1135020364117213262) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 1062957274937262148) (lf 62129722695761) (lf 62129722695761)) (lf 3539285)) (node (node (lf 16174817457) (lf 8855355976573503766558) (lf 16174817457) (lf 16174817457)) (node (lf 2056415) (lf 116011631378500) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 140750642249784) (lf 17114783975) (lf 17114783975)) (lf 11543011352)))) (node (node (node (node (lf 155659) (lf 94568603738142) (lf 155659) (lf 155659)) (node (lf 93696104730989123407855654) (lf 900819992575541302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 1004399485335765034) (lf 1843423) (lf 1843423)) (node (lf 1153058410180968664) (lf 140753326932028) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 113810124955783) (lf 16107044899) (lf 113810124955783) (lf 113810124955783)) (node (lf 1630403) (lf 139650191573046) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1152999579059339272) (lf 7449927719) (lf 7449927719)) (lf 141303956119745)) (node (node (lf 15101075617) (lf 1135043458626453624) (lf 15101075617) (lf 15101075617)) (node (lf 59928551661581) (lf 9150485886046581620800) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 7674638246268285353998) (lf 132507057627309) (lf 132507057627309)) (lf 3227961)) (node (node (lf 130304007577741) (lf 136347495596056) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360118984) (lf 1044957718224109576) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 7674638259462424887334) (lf 141303419314385) (lf 141303419314385)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 1144003926154002462) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 16644407416) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564843680) (lf 140751649718314) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14020088513050675347516) (lf 1153052360450097232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1225023082331226124) (lf 900827140743299136) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 5302198343) (lf 113262583201856) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040712) (lf 7231916385199915925512) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3482023)) (node (node (lf 15369347237) (lf 113261241024536) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 1135012667535818816) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 1062942981286101034) (lf 69826438324303) (lf 69826438324303)) (lf 3547567)) (node (node (lf 16040468623) (lf 1080958479173025822) (lf 16040468623) (lf 16040468623)) (node (lf 1827033) (lf 1071979316256817164) (lf 1827033) (lf 1827033)) (node (lf 68727597867123) (lf 1153049059365027882) (lf 68727597867123) (lf 68727597867123)) (lf 3482023))) (node (node (node (lf 13422895238) (lf 131952939393136) (lf 13422895238) (lf 13422895238)) (node (lf 12953575607) (lf 1117004869317623884) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 127558314950712) (lf 1990891) (lf 1990891)) (lf 14093884496544902529118)) (node (node (lf 31337759301641) (lf 1008916280780783688) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259970569) (lf 13690896460) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 8560226073697495678984) (lf 16175145161) (lf 16175145161)) (lf 3522841)) (node (node (lf 11879637157) (lf 13422362648) (lf 11879637157) (lf 11879637157)) (node (lf 44535523156041) (lf 9372081006510169096264) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 130852622024760) (lf 140203773452495) (lf 140203773452495)) (lf 3457357)) (node (node (lf 1450033) (lf 123155906297886) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 140752454795278) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543)) (lf 3416479))) (node (node (node (lf 1207006482449645572) (lf 13087801408) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1441187619047702584) (lf 1144037462198173792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 1062965524495695952) (lf 6778560549) (lf 6778560549)) (lf 141304359002337)) (node (node (lf 10738679948) (lf 1080977171206242382) (lf 10738679948) (lf 10738679948)) (node (lf 8560262138234951729288) (lf 17046683732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712141) (lf 747674507984289804) (lf 62129722712141) (lf 62129722712141)) (lf 3162411)) (node (node (lf 1400875) (lf 918844280247222296) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9372081009808703979598) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1098992669026058320) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490135)) (node (node (lf 11289920813158002606098) (lf 927828390294700062) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728667) (lf 130856850292846) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 140753058463800) (lf 2039929) (lf 2039929)) (lf 107214597963800)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (node (lf 105015642841255) (lf 1008906383632629814) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 116009885728810) (lf 1843297) (lf 1843297)) (node (lf 8389615723) (lf 1153035866567475262) (lf 8389615723) (lf 8389615723))) (node (node (lf 1006739465) (lf 16643981347) (lf 1006739465) (lf 1006739465)) (node (lf 55531042054213) (lf 9371846809433940754486) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257863) (lf 855771899257929736) (lf 15638257863) (lf 15638257863)) (lf 9482770506747171569856)) (node (node (lf 352291) (lf 10603446296) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947084) (lf 8265060184905422045248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 7674728318260832927758) (lf 139104127393965) (lf 139104127393965)) (lf 3277117)) (node (node (lf 1062946280693907596) (lf 1117024657037197336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 696403) (lf 1004380791624548364) (lf 696403) (lf 696403)) (node (lf 9445818464106941382832) (lf 1044926379994873894) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 100067101401142) (lf 13355786375) (lf 13355786375)) (node (lf 1405189058732695606) (lf 918844286689706056) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876647) (lf 950367285326413872) (lf 876647) (lf 876647)) (node (lf 141304224768245) (lf 1153055660864077932) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1237015) (lf 107215269298240) (lf 1237015) (lf 1237015)) (node (lf 98531217785703672605851654) (lf 136352327729216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 936823494652919816) (lf 16175145191) (lf 16175145191)) (lf 3244301)) (node (node (lf 1324087979878400006) (lf 136350985551896) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100949364644900102929465358) (lf 9372081002112122585152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538450182222) (lf 855780696961564720) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342661)) (node (node (lf 12819193999) (lf 100066161770526) (lf 12819193999) (lf 12819193999)) (node (lf 1728711) (lf 1004392886386851854) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 140749299974192) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))) (node (node (node (lf 2885804043) (lf 139649520787582) (lf 2885804043) (lf 2885804043)) (node (lf 17114341567) (lf 1080977171810222158) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 116012436029500) (lf 1990819) (lf 1990819)) (lf 115457101795695841518534718)) (node (node (lf 1261038683667218440) (lf 1135017068199903304) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12101532530700077023240) (lf 138552156323916) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939)) (lf 3490079)) (node (node (lf 15637815463) (lf 15033171992) (lf 15637815463) (lf 15637815463)) (node (lf 53331750412361) (lf 9298086866831360507980) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 114359947362364) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3440975)) (node (node (lf 12953460909) (lf 139648580960286) (lf 12953460909) (lf 12953460909)) (node (lf 761883) (lf 122606687879206) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 8781695110963702595632) (lf 8523800679) (lf 8523800679)) (lf 3383707))) (node (node (node (lf 112161729912970) (lf 13423370312) (lf 112161729912970) (lf 112161729912970)) (node (lf 141300197744817) (lf 1135043457082949752) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 140751650029648) (lf 16443613413) (lf 16443613413)) (lf 141304358969537)) (node (node (lf 10551960982613777399830) (lf 136350381572180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302231115) (lf 139653010145376) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429645) (lf 1044912086343712780) (lf 68726792429645) (lf 68726792429645)) (lf 3178801)) (node (node (lf 1342130965958639626) (lf 1135017065582231576) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858317001) (lf 9298276037806919712880) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 1071986464424575084) (lf 132507192107241) (lf 132507192107241)) (lf 3375457)) (node (node (lf 1466533) (lf 1080950779504394270) (lf 1466533) (lf 1466533)) (node (lf 1126021966727823514) (lf 950352990869733412) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 1693419988264583224) (lf 1062953972912341052) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 1597464)))) (node (node (node (node (lf 4630585349) (lf 900809546275553310) (lf 4630585349) (lf 4630585349)) (node (lf 135802505322663) (lf 1144014372453990454) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818512) (lf 1004410480452206634) (lf 193520556818512) (lf 193520556818512)) (node (lf 16980599019) (lf 1153035866970128452) (lf 16980599019) (lf 16980599019))) (node (node (lf 5435940873) (lf 16912449571) (lf 5435940873) (lf 5435940873)) (node (lf 97926681079912863791333380) (lf 9298086854736732602422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1098966279136378888) (lf 15503777959) (lf 15503777959)) (lf 3162371)) (node (node (lf 1400995) (lf 1080950779503951896) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 9371864829330008408128) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 1153055654555844622) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244351)) (node (node (lf 12819243179) (lf 1144052852273938456) (lf 12819243179) (lf 12819243179)) (node (lf 1531274456545771588) (lf 1004399483322499084) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 7986896947) (lf 8707800042780114944038) (lf 7986896947) (lf 7986896947)) (lf 3211631))) (node (node (node (lf 13356032135) (lf 1409091) (lf 13356032135) (lf 13356032135)) (node (lf 173731159212093) (lf 1080973873275338824) (lf 173731159212093) (lf 173731159212093)) (node (lf 1892581) (lf 1044957720908464176) (lf 1892581) (lf 1892581)) (lf 1153060609606975724)) (node (node (lf 3691192343) (lf 1116999922857476160) (lf 3691192343) (lf 3691192343)) (node (lf 15503843527) (lf 113263120072776) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 1044909887320457224) (lf 136905372803301) (lf 136905372803301)) (lf 3457297)) (node (node (lf 1499303) (lf 900819985864507416) (lf 1499303) (lf 1499303)) (node (lf 131405666967695) (lf 8265069196502723313736) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 140749300826160) (lf 132507192058063) (lf 132507192058063)) (lf 3408201)) (node (node (lf 16040583335) (lf 9150404802561591132190) (lf 16040583335) (lf 16040583335)) (node (lf 2023647) (lf 1004399483456716814) (lf 2023647) (lf 2023647)) (node (lf 139104933028083) (lf 1071953475719888944) (lf 139104933028083) (lf 139104933028083)) (lf 3449251))) (node (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (node (lf 140200551833759) (lf 123156845822036) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315726437) (lf 130856849883196) (lf 7315726437) (lf 7315726437)) (lf 140204578824383)) (node (node (lf 2080595979) (lf 1080976071694614604) (lf 2080595979) (lf 2080595979)) (node (lf 114912455598217) (lf 131955220676686) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 720654015100207116) (lf 16846266603) (lf 16846266603)) (lf 3227941)) (node (node (lf 15637717129) (lf 17046683672) (lf 15637717129) (lf 15637717129)) (node (lf 6510223439) (lf 9372026965513663807564) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 1062953976402378814) (lf 62129856946225) (lf 62129856946225)) (lf 3391829)) (node (node (lf 16174817457) (lf 9298059819944828796958) (lf 16174817457) (lf 16174817457)) (node (lf 1007691) (lf 122607358967856) (lf 1007691) (lf 1007691)) (node (lf 16712130791) (lf 1153052358302613552) (lf 16712130791) (lf 16712130791)) (lf 3506559))) (node (node (node (lf 5301723143) (lf 13826023502) (lf 5301723143) (lf 5301723143)) (node (lf 140750441922736) (lf 109963377180726) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443547813) (lf 1071986468652433516) (lf 16443547813) (lf 16443547813)) (lf 141304224751857)) (node (node (lf 8191075032088930599054) (lf 1080987066810892384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15772262603) (lf 138555109113976) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1153049057351761932) (lf 132507057873069) (lf 132507057873069)) (lf 3162419)) (node (node (lf 97318390292645) (lf 1117004865827602456) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 1004380791356112904) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 140753864228980) (lf 141303419363561) (lf 141303419363561)) (lf 3490145)) (node (node (lf 16376021156) (lf 8855446048566051340318) (lf 16376021156) (lf 16376021156)) (node (lf 6241820749) (lf 1004399485067329574) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 1071964470836232252) (lf 141303956283625) (lf 141303956283625)) (lf 10939432984))))) (node (node (node (node (node (lf 155653) (lf 138551552344088) (lf 155653) (lf 155653)) (node (lf 34638441930775) (lf 9372062969021915398174) (lf 34638441930775) (lf 34638441930775)) (node (lf 778319) (lf 1062972118746890278) (lf 778319) (lf 778319)) (node (lf 1153058410315284696) (lf 1071984262045827132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 113810124955787) (lf 15033720928) (lf 113810124955787) (lf 113810124955787)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 720654014831771656) (lf 7047274535) (lf 7047274535)) (lf 141304224555201)) (node (node (lf 12953329823) (lf 1117024662070427760) (lf 12953329823) (lf 12953329823)) (node (lf 1679437) (lf 900825484228100160) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 1062937482520002574) (lf 132507057823917) (lf 132507057823917)) (lf 3506487)) (node (node (lf 130303739125901) (lf 1135020364117164056) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 122604673794056) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 1153055656032239652) (lf 132507057856689) (lf 132507057856689)) (lf 3228003))) (node (node (node (lf 1006706695) (lf 1080971123556745246) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974220062870) (lf 1409108) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564909264) (lf 1071972721200316458) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 68727732084797) (lf 8781695128555888640080) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5436219401) (lf 17046986878) (lf 5436219401) (lf 5436219401)) (node (lf 125357748953282) (lf 9372080996614564446262) (lf 125357748953282) (lf 125357748953282)) (node (lf 66528037642341) (lf 765686707470549000) (lf 66528037642341) (lf 66528037642341)) (lf 3293443)) (node (node (lf 1315106069256880132) (lf 1409048) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062963875027697804) (lf 9298086860234290741312) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574823) (lf 91270203015206) (lf 69826572574823) (lf 69826572574823)) (lf 3473729)) (node (node (lf 16040468647) (lf 927836091842150430) (lf 16040468647) (lf 16040468647)) (node (lf 974871) (lf 1004410478438940684) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 1062942977796046890) (lf 16846315699) (lf 16846315699)) (lf 3408241))) (node (node (node (lf 40133852209157) (lf 13087637588) (lf 40133852209157) (lf 40133852209157)) (node (lf 69823350956063) (lf 112161729445964) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 14965768248) (lf 1925351) (lf 1925351)) (lf 2089087)) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 40136939708425) (lf 138551887888456) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1153025967338799112) (lf 15638241481) (lf 15638241481)) (lf 3424537)) (node (node (lf 12282290311) (lf 1135007169977434136) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092566125265038) (lf 1117002666804412488) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 114359947362360) (lf 140203773485263) (lf 140203773485263)) (lf 3375437)) (node (node (lf 1071953479747289230) (lf 112160789856286) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076798002143725928598) (lf 1044957718626762766) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114405) (lf 1153029268558086192) (lf 16712114405) (lf 16712114405)) (lf 3219847))) (node (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (node (lf 35738356260913) (lf 1080987067414872160) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 1062972120760156228) (lf 7315693605) (lf 7315693605)) (lf 9408965512754617893054)) (node (node (lf 10805797005) (lf 1135019269370642508) (lf 10805797005) (lf 10805797005)) (node (lf 8560262142083443769540) (lf 16107044948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 87970325954572) (lf 16040943787) (lf 16040943787)) (lf 3211559)) (node (node (lf 127554490237064) (lf 1116998268757737496) (lf 127554490237064) (lf 127554490237064)) (node (lf 62128917192781) (lf 8855446074954330406990) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 1071964474192019524) (lf 62129722695729) (lf 62129722695729)) (lf 3359063)) (node (node (lf 1466419) (lf 9150503881753393463326) (lf 1466419) (lf 1466419)) (node (lf 1826971) (lf 116012436684880) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 1062963868517138488) (lf 17114783927) (lf 17114783927)) (lf 11544059928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927727134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 918834391085056054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 950357389318963242) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 1153029269497610302) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 7527136373262611120182) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 792721504474628104) (lf 6912794663) (lf 6912794663)) (lf 141303419248833)) (node (node (lf 123158188531870) (lf 1144052856904466556) (lf 123158188531870) (lf 123158188531870)) (node (lf 100344827939109294114947140) (lf 9298059838636526469184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 1153018271159943182) (lf 139104127590605) (lf 139104127590605)) (lf 3178813)) (node (node (lf 130303739076749) (lf 138546787287064) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670284) (lf 1062972116733624328) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419117745) (lf 1153018272770555942) (lf 141303419117745) (lf 141303419117745)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136281) (lf 16912842876) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 122607358115888) (lf 843877) (lf 843877)) (node (lf 14020088513050675216444) (lf 8781713156148537688168) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1225023082331226120) (lf 918839888039215168) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 6912811079) (lf 12885590080) (lf 6912811079) (lf 6912811079)) (node (lf 13282196222757368004680) (lf 7674638242969750470664) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3514795)) (node (node (lf 1876133) (lf 11543412760) (lf 1876133) (lf 1876133)) (node (lf 61028197523471) (lf 1144019866924777536) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291535) (lf 140748898172970) (lf 69826438291535) (lf 69826438291535)) (lf 3178821)) (node (node (lf 12819194023) (lf 1116987276192055326) (lf 12819194023) (lf 12819194023)) (node (lf 1777863) (lf 1099000914021089292) (lf 1777863) (lf 1777863)) (node (lf 66528306159701) (lf 1153055656434892842) (lf 66528306159701) (lf 66528306159701)) (lf 3506545))) (node (node (node (lf 1138699) (lf 131954482970736) (lf 1138699) (lf 1138699)) (node (lf 106115691372703) (lf 1135019267827138636) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925315) (lf 130856849883192) (lf 1925315) (lf 1925315)) (lf 14093884496544902398014)) (node (node (lf 153933305790472) (lf 1080973874818842696) (lf 153933305790472) (lf 153933305790472)) (node (lf 57729796874249) (lf 123158993305676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 8707800026287440527368) (lf 16712016073) (lf 16712016073)) (lf 3359007)) (node (node (lf 11208532105) (lf 13690830872) (lf 11208532105) (lf 11208532105)) (node (lf 53331750412365) (lf 8265069198701746569292) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 17181179960) (lf 17114718439) (lf 17114718439)) (lf 3490125)) (node (node (lf 7583834161) (lf 131951999451166) (lf 7583834161) (lf 7583834161)) (node (lf 136354476007624) (lf 116009483894820) (lf 136354476007624) (lf 136354476007624)) (node (lf 8523817079) (lf 9002947953457562779696) (lf 8523817079) (lf 8523817079)) (lf 3441021))) (node (node (node (lf 11610988683) (lf 13422362659) (lf 11610988683) (lf 11610988683)) (node (lf 1441187619047702576) (lf 1117024660526923888) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 1062972121565462608) (lf 15906709733) (lf 15906709733)) (lf 141304359002305)) (node (node (lf 1302559) (lf 1080977173353726030) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 792710504258076684) (lf 68726792478797) (lf 68726792478797)) (lf 3195179)) (node (node (lf 163830118498314) (lf 927851479636181016) (lf 163830118498314) (lf 163830118498314)) (node (lf 6510223433) (lf 1117024657037197396) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510795824) (lf 140751448309840) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539287)) (node (node (lf 1378164161560985618) (lf 9150512888952648220702) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2056395) (lf 17181179987) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 140753326932024) (lf 66528440295481) (lf 66528440295481)) (lf 286744)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (node (lf 105015642841239) (lf 1080963977670688822) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457348688) (lf 122606955495466) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523833459) (lf 1153049060707205182) (lf 8523833459) (lf 8523833459))) (node (node (lf 3288457229) (lf 16644333688) (lf 3288457229) (lf 3288457229)) (node (lf 46734143692805) (lf 9150503894947532996662) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257831) (lf 882793497022201864) (lf 15638257831) (lf 15638257831)) (lf 9482770506746634698944)) (node (node (lf 417827) (lf 900806791724777496) (lf 417827) (lf 417827)) (node (lf 100344827939109294114897932) (lf 8855355995265201438784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 8707800029585975410702) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3326269)) (node (node (lf 1062944631225090188) (lf 1144046255204073496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 1004392886252634124) (lf 1728707) (lf 1728707)) (node (lf 9445818463007429755056) (lf 1062940778772791334) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3244397))) (node (node (node (lf 10134610055) (lf 107214598930486) (lf 10134610055) (lf 10134610055)) (node (lf 11511308769138242404376) (lf 927851485944463432) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 942183) (lf 1004410480854859824) (lf 942183) (lf 942183)) (lf 141304224768237)) (node (node (lf 1677910035) (lf 1008913531800387648) (lf 1677910035) (lf 1677910035)) (node (lf 13893181639) (lf 138551351017536) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 855758700152324104) (lf 136904835915977) (lf 136904835915977)) (lf 3293453)) (node (node (lf 1324114369164140578) (lf 138550008840216) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100949364644900102929432590) (lf 7600977402648716738632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 936845490254381104) (lf 140203907735787) (lf 140203907735787)) (lf 3211591)) (node (node (lf 16040583339) (lf 7084369466302363254814) (lf 16040583339) (lf 16040583339)) (node (lf 2023635) (lf 1004393985898496014) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 936845484885508144) (lf 66528306045013) (lf 66528306045013)) (lf 3375481))) (node (node (node (lf 9597722763) (lf 139651064365182) (lf 9597722763) (lf 9597722763)) (node (lf 140200686117023) (lf 1117005968829251662) (lf 140200686117023) (lf 140200686117023)) (node (lf 1597603) (lf 122609505796156) (lf 1597603) (lf 1597603)) (lf 141304358985975)) (node (node (lf 153935386189832) (lf 1135017070347386952) (lf 153935386189832) (lf 153935386189832)) (node (lf 12101532530700077006856) (lf 139651667968076) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742763) (lf 1153049057083326472) (lf 7315742763) (lf 7315742763)) (lf 3522847)) (node (node (lf 15637733513) (lf 16107044888) (lf 15637733513) (lf 15637733513)) (node (lf 62127843434569) (lf 8855446073854818779212) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 127554087092284) (lf 1974385) (lf 1974385)) (lf 3457359)) (node (node (lf 16174686381) (lf 900806792530427934) (lf 16174686381) (lf 16174686381)) (node (lf 680011) (lf 116009886548010) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 1153049059767681072) (lf 8523800631) (lf 8523800631)) (lf 3408255))) (node (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 141300197744801) (lf 1144050656337707128) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676933) (lf 1062977070374420584) (lf 15906676933) (lf 15906676933)) (lf 141304358904033)) (node (node (lf 10551960982613777399822) (lf 136352529055828) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7181279307) (lf 136355548954736) (lf 7181279307) (lf 7181279307)) (node (lf 13429788193594314408036) (lf 1062926485121630220) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211569)) (node (node (lf 11611234443) (lf 1144024264971190296) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573325) (lf 9372063014101892137072) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363565) (lf 1099008062188847212) (lf 141303419363565) (lf 141303419363565)) (lf 3408225)) (node (node (lf 16443138213) (lf 1116979577060229150) (lf 16443138213) (lf 16443138213)) (node (lf 6510321749) (lf 1004399484933111844) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164280) (lf 936856480001851452) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 109962102112280)))) (node (node (node (node (lf 2483134469) (lf 900827138461597726) (lf 2483134469) (lf 2483134469)) (node (lf 855784546461073558) (lf 12886310976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 141302345441489) (lf 1004417077522071594) (lf 141302345441489) (lf 141302345441489)) (node (lf 17114816755) (lf 1153049061109858372) (lf 17114816755) (lf 17114816755))) (node (node (lf 5436219407) (lf 16912769148) (lf 5436219407) (lf 5436219407)) (node (lf 97926681115941660810297348) (lf 1080963973643927606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 140748226887688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 1466531) (lf 1116979577059786776) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 927847081992372288) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 90170691387428) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3350935)) (node (node (lf 11879669903) (lf 819749700785061918) (lf 11879669903) (lf 11879669903)) (node (lf 1531287651155091538) (lf 122604942196748) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 111830139851395719213236274) (lf 792726996932493354) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 1597612) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 21207416893) (lf 1117002670294368328) (lf 21207416893) (lf 21207416893)) (node (lf 1925349) (lf 1062972119417978928) (lf 1925349) (lf 1925349)) (lf 140754468946164)) (node (node (lf 2080563219) (lf 1135012670153392192) (lf 2080563219) (lf 2080563219)) (node (lf 13893165191) (lf 13422461000) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 1062924286098374664) (lf 132506789388489) (lf 132506789388489)) (lf 3490065)) (node (node (lf 1368199) (lf 918834384642424856) (lf 1368199) (lf 1368199)) (node (lf 131405532717199) (lf 8855365006862502707272) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1062947379332612146) (lf 16175194343) (lf 16175194343)) (lf 3424585)) (node (node (lf 16040386703) (lf 9297978755151535980574) (lf 16040386703) (lf 16040386703)) (node (lf 1826967) (lf 122605076414478) (lf 1826967) (lf 1826967)) (node (lf 16712114419) (lf 140749300006960) (lf 16712114419) (lf 16712114419)) (lf 3473785))) (node (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 17114325151) (lf 131952938975316) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 950373883335802942) (lf 7852597349) (lf 7852597349)) (lf 9445881521099734106334)) (node (node (lf 1302683) (lf 1080976073842098252) (lf 1302683) (lf 1302683)) (node (lf 128107668906181) (lf 136353267253326) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 639588116927201292) (lf 15906726091) (lf 15906726091)) (lf 3260709)) (node (node (lf 15637815433) (lf 918839882200645656) (lf 15637815433) (lf 15637815433)) (node (lf 7583965263) (lf 9298276018015710412876) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 1071961175657136190) (lf 62129856913489) (lf 62129856913489)) (lf 3424597)) (node (node (lf 12953460909) (lf 9371846796239801221150) (lf 12953460909) (lf 12953460909)) (node (lf 614427) (lf 14966587448) (lf 614427) (lf 614427)) (node (lf 16712130743) (lf 1153055656837546032) (lf 16712130743) (lf 16712130743)) (lf 3539327))) (node (node (node (lf 5301854223) (lf 688163) (lf 5301854223) (lf 5301854223)) (node (lf 140750441922720) (lf 112162400469046) (lf 140750441922720) (lf 140750441922720)) (node (lf 15369543845) (lf 720652915320127496) (lf 15369543845) (lf 15369543845)) (lf 141304224751841)) (node (node (lf 8191210140627843104918) (lf 1080987068958376032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980235) (lf 139654620758136) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1153055654421626892) (lf 139104127639757) (lf 139104127639757)) (lf 3195187)) (node (node (lf 97318390292621) (lf 1135019264605519896) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 116009215262728) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 1153012775078117412) (lf 132507192074449) (lf 132507192074449)) (lf 3514795)) (node (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 122606687027238) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283609) (lf 1044949469739221052) (lf 141303956283609) (lf 141303956283609)) (lf 13086916632))))) (node (node (node (node (node (lf 90119) (lf 94568603475998) (lf 90119) (lf 90119)) (node (lf 65425170178103) (lf 9372080983420424912926) (lf 65425170178103) (lf 65425170178103)) (node (lf 1040479) (lf 1071979318001647654) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933528) (lf 140753058463804) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13892706443) (lf 15033172035) (lf 13892706443) (lf 13892706443)) (node (lf 581699) (lf 136351656640566) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 639585917903945736) (lf 7986864231) (lf 7986864231)) (lf 141303956250849)) (node (node (lf 15100813471) (lf 1135039060579942512) (lf 15100813471) (lf 15100813471)) (node (lf 59928551710789) (lf 8265042170506912530496) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 140748226936846) (lf 139104396091597) (lf 139104396091597)) (lf 3522871)) (node (node (lf 97318390243469) (lf 1144027563506122776) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966728) (lf 1004407179635572744) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347153) (lf 765703200144965670) (lf 141303419347153) (lf 141303419347153)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1134996726899245086) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 15033794656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976446263456) (lf 1071979318270083114) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 68727329366077) (lf 1153049061915164752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1225023080049508360) (lf 17046683715) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 125358017388738) (lf 109964048269376) (lf 125358017388738) (lf 125358017388738)) (node (lf 66528037642313) (lf 7674611221371986198536) (lf 66528037642313) (lf 66528037642313)) (lf 3326211)) (node (node (lf 1315106069256880132) (lf 109962706092056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062962225558880396) (lf 9371873836529263165504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897103) (lf 1062940782262845478) (lf 62129856897103) (lf 62129856897103)) (lf 3506497)) (node (node (lf 12819243151) (lf 94568603877406) (lf 12819243151) (lf 12819243151)) (node (lf 12618104422855913029654) (lf 1004417075508805644) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 9224480056519836713138) (lf 1071950177185005610) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441009))) (node (node (node (lf 4899151881) (lf 123156846370912) (lf 4899151881) (lf 4899151881)) (node (lf 69823216672799) (lf 1008918478260535372) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 122608297689144) (lf 1990887) (lf 1990887)) (lf 69827243663423)) (node (node (lf 12282159239) (lf 109962102210632) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874309) (lf 139651399532616) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 7674728314962298044424) (lf 136905372803273) (lf 136905372803273)) (lf 3473689)) (node (node (lf 15503646887) (lf 1144014369366392856) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 1144024264971288648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 127554087092280) (lf 17114718443) (lf 17114718443)) (lf 3391821)) (node (node (lf 1071961176731369614) (lf 113260301500446) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15101272265) (lf 1062972117136277518) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 8560226095687728234544) (lf 16980549861) (lf 16980549861)) (lf 3375485))) (node (node (node (lf 5167489035) (lf 12886237248) (lf 5167489035) (lf 5167489035)) (node (lf 35738356228145) (lf 1117015864433901664) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 1099000917779185732) (lf 7852564549) (lf 7852564549)) (lf 141304359002361)) (node (node (lf 1269901) (lf 1144026468625399884) (lf 1269901) (lf 1269901)) (node (lf 7969930299079227113608) (lf 16643981396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 936836692819181580) (lf 15772246187) (lf 15772246187)) (lf 3227943)) (node (node (lf 127555161342088) (lf 1135012667535654936) (lf 127555161342088) (lf 127555161342088)) (node (lf 6510223437) (lf 9150666037728258162766) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 140750643003460) (lf 62129722499121) (lf 62129722499121)) (lf 3408215)) (node (node (lf 1378131176212152338) (lf 9298077834343338311710) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1728715) (lf 122609506451536) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 1098992666072973368) (lf 16577781943) (lf 16577781943)) (lf 11543273496)))) (node (node (node (node (lf 1138823) (lf 819744752982736926) (lf 1138823) (lf 1138823)) (node (lf 93696104703966975552176150) (lf 927841590339813430) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2089183) (lf 116009885696042) (lf 2089183) (lf 2089183)) (node (lf 8523849851) (lf 8781587032269226901566) (lf 8523849851) (lf 8523849851))) (node (node (lf 13892837519) (lf 16107044931) (lf 13892837519) (lf 13892837519)) (node (lf 1613893) (lf 900819986669961270) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 87970057486344) (lf 16040927463) (lf 16040927463)) (lf 9482770506747171700960)) (node (node (lf 303139) (lf 94568603435032) (lf 303139) (lf 303139)) (node (lf 100344237589254090412032012) (lf 9371846814931498893376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 936826793187803150) (lf 139104127590573) (lf 139104127590573)) (lf 3195197)) (node (node (lf 792728653582860428) (lf 139646433132568) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670280) (lf 1071979315988381704) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107210014896) (lf 882796790993616934) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 100067101294627) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023577) (lf 17047060606) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 122607358148656) (lf 876645) (lf 876645)) (node (lf 14020088513050138345532) (lf 1153052362060709992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1225023082331209736) (lf 918841539252813888) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 6912860231) (lf 123158187999296) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803303) (lf 1153018270757289992) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 15369347237) (lf 123156845821976) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644900102929465414) (lf 8855446067257749012544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 96767761121328) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3227973)) (node (node (lf 11476983951) (lf 1135001674701570078) (lf 11476983951) (lf 11476983951)) (node (lf 2023641) (lf 140752454778892) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 936845484885475376) (lf 68727329415253) (lf 68727329415253)) (lf 3391859))) (node (node (node (lf 1006739467) (lf 136350985551907) (lf 1006739467) (lf 1006739467)) (node (lf 140200686117047) (lf 1144026467081896012) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925283) (lf 134154579509304) (lf 1925283) (lf 1925283)) (lf 14093884496544365527102)) (node (node (lf 153935386189846) (lf 1117002669690388552) (lf 153935386189846) (lf 153935386189846)) (node (lf 12101532530700077023300) (lf 131955086458956) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9150666052579048063176) (lf 8781587002582412951560) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440927)) (node (node (lf 15637733541) (lf 13825064984) (lf 15637733541) (lf 15637733541)) (node (lf 62127843434573) (lf 8855365009061525962828) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 104464342564924) (lf 16040911055) (lf 16040911055)) (lf 3359055)) (node (node (lf 167133284139057) (lf 136350046027806) (lf 167133284139057) (lf 167133284139057)) (node (lf 761931) (lf 122606553661476) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 1153035865627951152) (lf 8121147447) (lf 8121147447)) (lf 3506557))) (node (node (node (lf 13758472331) (lf 13423108168) (lf 13758472331) (lf 13758472331)) (node (lf 1441187619047669808) (lf 1135039059036438640) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 1071979320820219984) (lf 16443580645) (lf 16443580645)) (lf 141304358969585)) (node (node (lf 34636696870927) (lf 123158389325908) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443753096) (lf 136354475212896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722662989) (lf 1153018271025725452) (lf 62129722662989) (lf 62129722662989)) (lf 3244331)) (node (node (lf 163834346430498) (lf 109956800512024) (lf 163834346430498) (lf 163834346430498)) (node (lf 7583965257) (lf 1144046255204073556) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 1062977066146562152) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3391835)) (node (node (lf 16308953267) (lf 9371873817837565493278) (lf 16308953267) (lf 16308953267)) (node (lf 1663131) (lf 17181179999) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 1099009158747635768) (lf 66528306077753) (lf 66528306077753)) (lf 1335320)))) (node (node (node (node (lf 106663500660870) (lf 13087522846) (lf 106663500660870) (lf 106663500660870)) (node (lf 135802505322675) (lf 1116992774689718326) (lf 135802505322675) (lf 135802505322675)) (node (lf 1585320401457348688) (lf 950363986388828202) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833147) (lf 1153052359242137662) (lf 17114833147) (lf 17114833147))) (node (node (lf 5435940877) (lf 16643981379) (lf 5435940877) (lf 5435940877)) (node (lf 55531042086981) (lf 9298077847537477845046) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 936836692550746120) (lf 16040911015) (lf 16040911015)) (lf 9482770504547611443392)) (node (node (lf 1351843) (lf 918821190502694936) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 8781587005880947834894) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162431)) (node (node (lf 1062946280693858444) (lf 1135043453861691416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1990867) (lf 1004393985764278284) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 1071947978161750054) (lf 1990771) (lf 1990771)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1409059) (lf 11208351879) (lf 11208351879)) (node (lf 21206925373) (lf 109962706190408) (lf 21206925373) (lf 21206925373)) (node (lf 942187) (lf 950373882396278832) (lf 942187) (lf 942187)) (lf 139105067245805)) (node (node (lf 2080579607) (lf 1080971125838446656) (lf 2080579607) (lf 2080579607)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 882780298319200264) (lf 16712016103) (lf 16712016103)) (lf 3375377)) (node (node (lf 1324114368157466630) (lf 139649520484376) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100949364644899552838074382) (lf 8855355999663247949896) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 1062946279820984368) (lf 16175194347) (lf 16175194347)) (lf 3342663)) (node (node (lf 16040419471) (lf 7379517371482252951582) (lf 16040419471) (lf 16040419471)) (node (lf 1728663) (lf 950352989393338382) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 1044931877553012784) (lf 68727329300565) (lf 68727329300565)) (lf 3408249))) (node (node (node (lf 10403029131) (lf 12214255651) (lf 10403029131) (lf 10403029131)) (node (lf 12819292319) (lf 1135020367338766414) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 129756532932668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304358985967)) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 128106595147973) (lf 13825114190) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 1153051256106614792) (lf 7449960491) (lf 7449960491)) (lf 3178789)) (node (node (lf 11879620745) (lf 16643981336) (lf 11879620745) (lf 11879620745)) (node (lf 5436465225) (lf 9371954907919625748556) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 129753110380604) (lf 62129856946281) (lf 62129856946281)) (lf 3539279)) (node (node (lf 1581233) (lf 8265042151815214858270) (lf 1581233) (lf 1581233)) (node (lf 1007699) (lf 122606956314666) (lf 1007699) (lf 1007699)) (node (lf 16712130803) (lf 8781713125362212110384) (lf 16712130803) (lf 16712130803)) (lf 3441023))) (node (node (node (lf 2080497675) (lf 13691805772) (lf 2080497675) (lf 2080497675)) (node (lf 141300197630113) (lf 1144052855360962684) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676901) (lf 1071984269629177960) (lf 15906676901) (lf 15906676901)) (lf 141304358904001)) (node (node (lf 10551960982613777367054) (lf 138551552344148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7181295691) (lf 138554572243056) (lf 7181295691) (lf 7181295691)) (node (lf 13429734148749317144652) (lf 1071933684510588940) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3244337)) (node (node (lf 15772000427) (lf 927853678659469336) (lf 15772000427) (lf 15772000427)) (node (lf 132505178595533) (lf 122607358337072) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 140753327358060) (lf 132507192107217) (lf 132507192107217)) (lf 3440993)) (node (node (lf 2007219) (lf 1134993975838146590) (lf 2007219) (lf 2007219)) (node (lf 6510321741) (lf 950352991003951142) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264484920) (lf 1044942872669356092) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 109964249595928)))) (node (node (node (node (lf 4630618117) (lf 918841536971112478) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974220161190) (lf 13423181896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622460577) (lf 1044951123436044330) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 1153051260133146692) (lf 17114816747) (lf 17114816747))) (node (node (lf 3288440841) (lf 16912449603) (lf 3288440841) (lf 3288440841)) (node (lf 125907840344261) (lf 1144014369366638646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7674584199774221926408) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 1351717) (lf 1134993975837704216) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 8265069192104676802624) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1062939682751217700) (lf 1957999) (lf 1957999)) (lf 3375425)) (node (node (lf 16040468651) (lf 11544018974) (lf 16040468651) (lf 16040468651)) (node (lf 778263) (lf 122604942229516) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 882798990016872490) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 1122313) (lf 109962706837576) (lf 1122313) (lf 1122313)) (node (lf 1564735) (lf 1135017068803883080) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1071979318672736304) (lf 1990885) (lf 1990885)) (lf 140754468946156)) (node (node (lf 2080563207) (lf 1135014321366990912) (lf 2080563207) (lf 2080563207)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 1071931485487333384) (lf 16175145189) (lf 16175145189)) (lf 3522833)) (node (node (lf 1892519) (lf 927841584031383576) (lf 1892519) (lf 1892519)) (node (lf 8781650092566125297862) (lf 9298086864632337252424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 10737909816) (lf 140203907735759) (lf 140203907735759)) (lf 3457353)) (node (node (lf 16040583311) (lf 9371765731446508404766) (lf 16040583311) (lf 16040583311)) (node (lf 2023623) (lf 122605076447246) (lf 2023623) (lf 2023623)) (node (lf 16980549875) (lf 7674701315354766327856) (lf 16980549875) (lf 16980549875)) (lf 3506553))) (node (node (node (lf 13624270987) (lf 878307492667850806) (lf 13624270987) (lf 13624270987)) (node (lf 1144019871287656606) (lf 136350985551956) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258181) (lf 1004417078864248894) (lf 7047258181) (lf 7047258181)) (lf 9445881521099733975230)) (node (node (lf 1269899) (lf 1117004868713644108) (lf 1269899) (lf 1269899)) (node (lf 119310502109321) (lf 138552290541646) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 1152999579327774732) (lf 15906726059) (lf 15906726059)) (lf 3309861)) (node (node (lf 96768164659336) (lf 927847081589604376) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750395977) (lf 9372081008709192351820) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 936856485370658884) (lf 62129856913457) (lf 62129856913457)) (lf 3473749)) (node (node (lf 16174686381) (lf 7600977379558972555294) (lf 16174686381) (lf 16174686381)) (node (lf 1007643) (lf 14966587452) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 129749620326456) (lf 17114783987) (lf 17114783987)) (lf 1597475))) (node (node (node (lf 43432789794827) (lf 1335380) (lf 43432789794827) (lf 43432789794827)) (node (lf 1153027620231053472) (lf 113261912113206) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892455) (lf 630578718649188360) (lf 1892455) (lf 1892455)) (lf 141304224751809)) (node (node (lf 8191210140627843104910) (lf 1117015865977405536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772278987) (lf 139654889193596) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 792721504877281294) (lf 139104127639725) (lf 139104127639725)) (lf 3227955)) (node (node (lf 130304007577771) (lf 1144026463994478616) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 950352988990685192) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363537) (lf 1153018272636338212) (lf 141303419363537) (lf 141303419363537)) (lf 3539297)) (node (node (lf 34638441930803) (lf 9150666011339979096094) (lf 34638441930803) (lf 34638441930803)) (node (lf 8389369933) (lf 122606687060006) (lf 8389369933) (lf 8389369933)) (node (lf 141303956185305) (lf 1062963868517138492) (lf 141303956185305) (lf 141303956185305)) (lf 131954482479128))))))
set_option maxRecDepth 524288 in
private def p28379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x329c21986a082e305c466181210dae1f0c375814f193e043c0d681bb03721e7c653417182421b5c3e186eb029e327c0a98cad021e07ac6408095191206f40d78ccf194e135c0b841eb82a632b4659826702421b5c36c87c30f8a1bac37a81cf03d61e3465341eb82a604740d88e3b09be01640c2817882db053c64f810f1462048436b87c30dd6182c0b68ca300a607aa518c14f193e043c66784d702de1b6e37787b30db604820a9c14f193e043c6668ca702a6328c668860a82a73334653814f193e043c0a98ccb08c206945188cce82e301440b84cd18f861b5c0904ccd82421b5c3e186e31d8632ca3cfcccf19121c5626b8eca8243053c64f810f02411bb6014810f0dda04dc216843302463aec76546ed821e1b8c37287c30f8a1b5c3768123085e3b2a090c1230dfa04842328cd10e2a3332356c3ad075e1ab2389c79f0e253b2e02981709d8f1774762c3cb099a181a761c1990336328c75f8cc29d773a4c36b47318ee21cc2759cea90dad3abe24884568d3b155c34e4eab8aae3aca748c2b9002d28c626b8a3102dd3a1602985b894631bbc3d986db02451e363c68053191206f466787b189ae38da3c6c14f0b72327a38ac473029e327c010801d198e0a9c64046fd821e11a409146a9999e122c26b8a308d3b134c27a460b8dd61b8c0b7816d0866001c09b45b9821e05b228ec01d09a3043c0904127821e118409341eb837a32220a7c12919721474653860b09aa333423b84d7199e134421b842f03d6053c6658cb31d2232b41348ea50a2e334c31186390472334438a85ef0b721aa43d8460b8d3a32e2301c603075e182a34fc7b30f191a760968e91195a07ac6598269029e332c28e8ca7022605bc375869d0de61c340e782390aaa157c2b28623199e333426c851683d714746518ca7022632cc0f581f31962080409a86e50d3e1bb437e8ecb086e05ba518c1130dc61bac09b86a1800e05c20f5c4330a3a329c089816f0d42328c28e8ca702261bb434f86e50266001c0f581f319611a8628e8cb30866328c2458ccf0406330c65381130d421a74375817100a63aaa350ccb319721c347488eaf19591a6e089816c83d714746518ca7022610cc21a81710dda1bbc34f86a119661b9437f820103d604ca2c8c69b001914767488cad196614741348cb88a3b14746618ebb1d2232b474281110a3a330c6598e91195a06d40d98c891d6e1b8c34e86f3039e3b1471d451d99663b3434e86e30a3a3afc651451d8b2214740948a31029e332c7488ec3195928c609d8a148a3b053c6658591047e04a46598e91195a07fc65881f5197233442f781af0a3a3b1c66685650c4e28c45368a6f0cfe09ea28ecc811d2214746564ec38362157c66745919d2232b47428ecd0d3a1b8c7618cb31d22137c2728ccf0b22053c65181110406122c09a4ecd9d9a3a446568e8580b201747424ecd8de63a446568ec51d86139471d81ce9d8704a47614ec582523b12765c111040207a275bcebf0052330c75b81369d93044409a8137041200a466181b319113ade2458eb69d8f0164762c4df1d87045c0bc4ec1851a0fca75fc111040604d4099848b0052333c0db8c889d7b12042af84a89d7706b465142a785120c7c1534eb98f861bea365c0d30d5f1abc3654eb7836a333a75ac3ed06493ace269848109ea10e43c887c30f0100e601c83c49d630a24153403b80760f12757c269046d3ab621c86e50f8a1e0a755c1bf19111e5e35487969d531f0c3714ea7860a01aa752c57519a51b9e35086e69d47136c26e83f29d431b8c3e186f28293115c00b814908ae005c2f38e9f818e089274ec6e51d371f1437646b19d261ac274cc28908fa0a8a74bc28908fa0a9274ac11102693a4e3e186ea9d2332cc0a5815903e607e46518ccb1962334408884850402166409a81e90dca1f1437e4e8f990203a464b41eb801207aa35ac7710d693a36359872f8f661cba745c7b30db53a26273806102f13a1e358806a8f0b1a843c284389d0b320428ec0951911146e28d843d0a393a0e0898029026d3a0635b8b378fa61b3259ace81166a2cdc1a88b3c966b0da41ae8b349c2738041318e129d030dbc1b18357169d39fe0138485026d39f6267815908da065273dc10b050139e62e685f71cef09bc73ac7b90f761c8a356c40b0842107c32e83ed067d1aae3de87bf0d561ab439f86c91ce70b4c1d180d09ce31eac39f4e5788160f2434384289867102c1ba82f906812e8e06e80fa85bb103472b42d785ba0b5c1e24ba1986a30cc1e245e997422e8c1e245a1878a0fcc2d084570c3e17a2737c10305df038400b42e985de0eb417444e3851211e415344e189c613841f94e6d81be005a735c7751cd31f2c3ad4e6781c2018a732c7cb0ee9398e179830e9cc3045c08c81649cbf09745634e5d84ba2baa1cfc3a5073e193272dc40d056a0be41b983409cb3102c1bc8e57856a0d1272ac2b508160de41a04e5388160dfc2124e5185f20c82727c409016e08bc07b80d31c9b1b343e986c09c971934724c6d30efa1f6a095c12b098a0582286c46f099d13f627e850d08ad391e27f850f08ad391611685f29c87090471e4e4188060fd420c4e3f81ba03f271ec0c101e538ee6678ccd0ab632b271cc40306e2106a02dc3f708060d9c20a405780ae016c1f94e37822605ba71ac10f0249) (q (ReplayFast.packedGroup 6 0x198e20786628f9f0f1c3e7424d820a093279dc6171e753cae1278f2a9d13046c7444e53878e394a7c1c61f0c3a14e42e08ec30c053e0606282570207104408144bb8b8612ec3014f7f85220b427bec0f107ba0cc220ac40301a63b7c20a4f7b8d9639027bcc2f906491b2e365877e9e7b19ec2e18f3d0c7a3dbc7b04f779e3217ca7bac0bb04211aa62f186a89ee73dbc31f8f7189f23c527b7c5030b8e190a7b6c40d056a0f127b5c03f051e0b9a3e7c40b06fe109a3a6c77d0e991cae39587ce9dd7102c775478d8556398c168878d0e8d1cfe3d583a10e7e0b4a20cc40308313da606981eb0bed3d9e1ba83209ecb102405b80f28f53103c39187250f761eac3dc87a90bee15bc2e5851f0cb93d8e36280d282df05bc1374f618c36186422b473d8f761cf27afcedf01a93d7633486171d7d3d0e30b825d1e8510a6205868108511f4e2fb87b50fa31f4c20387d10c993afe2078ebe8dff1ecc37f4f5b8bba170c3024f598b9e17da7abc4111ead002e208825b00153d5e12e80fc87370e4c1cd4f2788123c9a7aac4d91e293d4e3a786b69ea315c43dc87bb0f4d1dc62ec86048d4b00343b886a49dcb10247724f4f88da115a7a6c0b7019d38f620482471c790e761c9839c9daf0ad476b4f419ce21b1a3b0c5f70a523d043de472b8efa1d8235fc72b0d7d3d2e06a86b98d8a1ae23a7c7d30e9d3d263408f0e9e87103c7a14f478d8a1c8a7a2c77f0e5209c27a1c6690a8219827a0c56f1e7f1eac3d44f3d8bb612bc3004f3b881e199c2ec865e8e031c043e987c98e3e09ba16ec37b05b908c62048230843f087c3e44e4b880e392a79ccf230be5329e2038ca69e6f129c1694f358d063cce0ed827a9e630be41f94f2f80ca029a105c40307f2183c105475b87fa1d6a796c0cf03d617ca10fc7cb0f6d087610e83c3043d1d6e30785cd072616cc3ad4ef59dea17c2725ce4b01e53cae2f28f09881e19b47844f29872616cc1ce4f2781e6079e0f3826e8eb70e743ad87610f961df43db87d50f9e17c43258f258aae18a2791ce690f6d1a8620183f90d413c861c9829107313c7e3e987009e3b1edc2f94f1b8a8e3c5278ccccb0f693c5e15587658fa61d941d34f158bbe178c22b4f139c7609ba788c3df19593c3e2058385078e1092394c72b0e513c363ec87558f561d52785c047191d3c2630b865e9e0f011c069477b8812091c3bd420b8c9a333420c40b18416084405881ec9e0b1a142144f038cd610a2780c4a70bed3be620581071df1093606e824c9dff0dac20a4efd86da3bee02380089df3031412b8e3e897712bc25d8ef78c3218f277ac3a105a53bce2ee86049de3183c6564eeb8706109225dc4bb1dd6115a777c3a301993bb602380cc9dd713e430d863a8ef7183c3bd8e3c9dd30db420b4ee78fa61f446594ee5883202dc3bf80f30dab1cac36a4ee387e218f2381c7bb0e053b860678edf8eee1b163dd86c49dbb13c47194edb8bb6175c22b46c98fa61b223bdce49195908c611880f28d9b1c7c39387d30efa1b343bd80f307a61062651c243194632ca0b7c16f0fa13b6636080ce9daf14fc19f4ed5881e095407e83f10cbd3ade75b86cc9da7187c30e84569a6735041348d329da31df43bd4e4d9c9a033a767c40f04ba15043314ecd881e097432f45c189761702765c49f0c113b262a3854d08ad3b0e2de85c508ad3afe2a0865c9d7714d429c84569d1f101c7474eb78fa61dca364c4070d910936208824d018a03f2747c4190ee61f4c364c6cd0fa21b2236dc3930db51c1e39587069ccb39041358e3b8ef61df43934cd18796131c30446e38dc61d6a345c40b07921a2a667c60f1c8232b4666c77319971f4c3e84cc38a0e18fa659c4070baa090c3264cb18ee63902656c4070baa091c326468b82161a2a653c64d19471f443e9871f04d5126e205849a993f102c2144c89856a0bb2640c7cb0f911a2e345842894630b543cfc75b0f1b1f2c39d475d8f761d7237dc393073a1bae7358e408dc71f2c3ea46db873a033c369c75b0f961b0a364c0f3074a193224dc3c909351aa6247865c8d4318b420c860b9cca1f222e0c5d9081e12bc22b861f0a6a19722ddc07d015916e62dd85c108ad166e3be86d2893719f421444998be610de3bd877d0f7d08c613581e78d9a05be3e9871e82db183c3164125804204920a9c22f01a5048624d84990789002e2f2865e8013054c65681351962053c64f810f0012328c09086d70f861bac37d816d03da002c2dc823082db054c656814f193e079c66581210db21f1437a86d70f861bac0048ca302da330c087843702de329c0d88ccf0abe073c1328cb88463329c0d78c89012a3a3a0f3c1e7196508260bb845683cf05b46618153195a32e4132849f026a32c40a78c9f021e07fc09086d70db21f0c3e286fb0e1207a40f382310466166c2cc80b10be203340f5c7bf02e31df43644009829e327c09a8cb102da330c104810f02421b5c3e186e30df604cc00481e682db053c64f810f02da328c0d681bb0372329c6678c890db61c520b6c16d194e053c64f81210dda1b5c64487c3037e1aa20b6c135196206d4667848b1d9233443714135829e327c0878cb302421b5c3e186e302e2328c09a8cc302da329c0d98eb7191104d60b88ca302421b5c3e186eb0dc632cc0a78c9f021e080c75f81350266) (ReplayFast.packedGroup 6 0x19cc26686070b9642cc50d882f1066183c32581050a521484292899d0ed202dc069876500820aca859c7770d8a42c605d80cea15f075c13d50ad9cd20ff41ce50ab849609ea854c09f0132418c18947338e661b82853c4c90c05152e2a5854508ad429623a82a281c3038404280fa857f0afc1e250a38f9a18a2850c07d1fa13ece1fd8e631f660e623a6c74d0fb53c8e79185f0a13f1cdc3df509d851e0c9a836d06d01e1426e15e808d1865426659b80f4a12f1e1438850958ce21dc2849ced10831424609d8164a11f0ad419f4f7187b60c4a281c5031ee142361f78324a11711e4152508989921822843c3f506be0a447d85085854a11d41925083820642060418089002d41fe155901ea0fb40b43204e5186ee394283dc66f0bb2182283cceb7082d41de333861720eb176432e50738baa3eb2838c4c308ad41a6834839aa0df1d543bc506d87460cc2835c34d0f7541a614782eaa0cf14a4832c33506660e8c831c3dd01e1418626682eca0bf0ad41c645b9851e0e6a2a3c54d0a8e16e282ec03102c1416e1df8346a0b3185c33490009fc3011c7f0505784b603f282ac3ed0c8128c614883fb14620e6a829cf390739414635284a10ed5413e7708416a09b147c325504b873241263958628a08f101c05d85d50e6e1f6c3255045865e3c3432550438d8a3faa820c08b174540fe39e82d4a07b0f0c07e503b870a0f1c213503981ba40de062825701f940d6155807d206a3faa369c6d3073940d639e82d2a0670c4c1ed8628a06308dc351c7130d453d8e7b18feaa05f0b4439e8feaa05b0fb4193502b8286179c24e50298bca096c3325027807e0baa766c6171d994096016804aa047183c808c5cd2021408605b901f80fa1e3a70fc2910542387a80ec65f0cba08fc28f80f70666406e3aa86d0a03316a41ce50178c1e192a80ac3a50be5404e2668602a02314a4325500f8a0e330c7b7900d87da0a94190500b84ae3e322d3c5e103de169a804c3db0c95401e1ef864ca00b015c0394f11966e332c71ecf111c79400e33586172003179412c865e9fff13dc7fec7830f153fee3aa83329ff30a8470d4ff78c1e3fd62e6864a9fe732b478c8e449fe33f540f58f589fdf0f7c3144fed8d5e1f727ebc46f0a1a111c2e4479f85aa1e7c1cc406f80de3f5a7f5c6cf0ea61e3a7f4cfd503d639127e3c2471f8e32b27f3c70f046d3f961d182d09fc701cc007c00f00953f862538fdf9dde0b4a7eec5cd0c993f6e270833d06053d661168f589fb306f40b04fd785fa0c8a7eac0bb045a034a7e9c5cd04153f4615583309f9f12747694fcd8ed21e2a7e5c4a71de93f2606380169f8f1f6c2cd80f69f8b3ee43ac4fc387921a1c2124fc1879219f42124fbf87ea16cc7dece411cd739ac1cc4fbb8ee63ee659b80f09f6f0e6c734877508313ed6148839b061a3ece3a5875e9f630e6c7348775082d3cde1558f369f5f17347d6c60f0c993eae278856c9f530ec45d14fa7879613343dc82ea9f4b13c41488d629f4700fc0664fa1893e181a7cfc47905453e7679183989f370be419f4f1d8b660ff41ce86db1cd20e9478e4f998792109a162c5cf072616cc1fe8e450f6a1edc3b28e69058a0e627cbc2f306613e561ee83309f270fd42d98f91882e39ac1ce4f8f8c2e19820a7c6a50ed504d609a814f03f51b4e36980cc9f1b04ec1124e9f82823a7a76bced70be13e2e2d48e449f1304ec0b34f7d8b663912737c0d30d8a39ba774c6170cbd3b5e1d082ce9cdf1ddc0f647cb966e1f163b981ec8f87185c32e47bb85e60cba3dcc3bf0c0d1ece09d821c8f5f11c415147ab825a3ac23d0c2b505c91e66063879380660f123c7c4051ef912ee33d84ba8d9b100c3664787882239ba2e0c66f0b811bee1fa86fa8efb0dec76b469d88063ba2092c46b0249106e22d869c81eb102407a4133822204ca0f6c403083507a608a81e882e704540f64137822204da089c11302e50a6e142829a853b0a1414e4123821e048a198c40506610e661c983988c9b101c32640f1881203c207bc40901ed193e203864e8c97101c3254653880e194a19bc405066d0cd62028334865f10141974333880a0cca39bc77d0e6d1af63be86bc8e831df43a0470b8f661c2a3b4c7c50ed11c3e3e2870e8db31f1436c47838f8a1e4a3a5c7ab0e951aee3d586ba8ecf1eec3b347478f761ee22cec7cb0b390f863e583e08e3b1f2c3a346a78e3a1a9a3c0c71d0f411dbe38e878e8e671c7439944398f8610e22c8c7c30b211db63e187988e2f1f0c38b459d8f5e167221cc78108711dae3c384388ed31e0c21c43e18ede0f821d3c76d074d1d9e3b483a68e6f1dac1d347358ece0e9a159c73505651a9e39b82b2801b1a9c00646a38d4600327c3c4850273044409c4eff88063bfa7c2c0c101e7102407944178806105a328c4070ca139162e78e449c87102472146a9881e1aa2781c40f1e053c162058f048e2b044c38a4ba388222e8a152c2890549169e1cb85a68857102c21544278816109a212c40b08490c0e146830285430a2415042a385120a8a1a0c40d06810afe14582be82f3046c0bc4343881a0d0a19fc40d067d0d162068344868f10341a34665881e199232ec40f0cb91986207866083e304740f841018822040271fc4111c7d03ee20880fa81fb104407e40ff882203fa32fc40f0cbd))) (q (q (ReplayFast.packedGroup 6 0x3cee05b86631e761dca51aca3b0a7e28d279dc74f166e287c514907f105f14fc51147718bb219cc1e58cd1109621343b8480b943a0414149880b105e26a44d3883313420fd405d80470d3a3ade3bb86c5019920be4178a249c7b0fd420b482f94a220ba6e0c53f067d294650f836d144d20be50e86730bb2287c5138e410ee62cdc3a790d8901719cc2ec880799a228a2353ceb71c810a4e50e810b0526289a2a2c4b71ec10a4e49286a7052638e43bb86c50e7a287c7f08a2a8527287435382930a8a19fc8344545924a201c082880b0a8a42fc71c45459c821dcc3bb8b371996370439e86c51fc215144d0480ba18616a44058a5f146e28440238fe8901729447204807820a0f34863899e8a8b282c71e8a40879b094c79d42ad8986180a149ca27124a28742a2829307620ebc86b4293944a287408286a70a8a0f341d7840307260fd472087730eea1ddc6658c810e7a1b1486e837121be011c87189af100e202c419882f0176183c2ea8f7b0eca082c32582ad03fe148414985af0b6e3f7c21c85570e1a439611b862ea1c728743538545075e0f3486e90e19eaa390286fc9a1141628fc6678a40a1bb39043bb86c50ee61d3c59b867306e2287c02390d91066436e05d80cca1b302dc83f8a2321ab094c2a886628ee317743398771049e432e304865f0cc617142478ed2a1730f0c08145458a8a249451286a71c821ddc39e86c51fc228fc1b88f929fc30dc47f05097808e129c7f845458d4e15144924809828a005a2a5c48f08de115a2a2c545212e289450e810507ea39043ba87771cd21cf4362837110123e9c4d085dd008e152c1ce4809945639043ba87770d8a02dc1b8873d19020fd40fe85dd145e287c4048a2ca12f287486390b885270e4c6408e69073218b42ce8293212e08da863ce391eab1dcc504880d99962cdc71e8a2e9013183c0238f7b0a9618b411b87110e1608ca2a5c5a91f423f7a2a2ca1d145604141b88e390ee61ddc59b874f0e7a176433986050c12127c237854b101220344d0804705a612dc1558ec31da626942a2865c8a9702dc23785d90ce6287c41e883920fe16f4511854b096e24be769865c8d4f2874353892f144e24941e58a2b1eaa289285fc77319962cdc0828a5121953d561e58f551c821dd4734877307ea0ec41d790191e56332c85f82751f193d567208f5514a31ddc3a390c30b52431a497c6a707960ec41d78a1d21aa24bc52d8a6914ce04144d48a511426435e1258f8c94a302dc2d983fd14a1435635383cb145628948578a2c9b83370450b4a6ba17a38e2353c6a7144d210e38287030b361c263eb8e3c8d4f28743848843124a1a9c5358a24a1a717342f94a6b9c721dd473483f50739211609d81608d4f28743538a1d0b5221145158a6b1c721ddc3628773199616a486990bf8c7a183485f8a2ea1a702dc13b827521a304ec10e81f3219f033401f815ea19b04b40b050c58972131422b46a7820a38e43b98775166e332c73490cb07ea43141ce400d8d4e0032865ca63142238f44d350c9845a033a862ce390b5221147aacf551411404e09e815e9eab1dcc85e8dc199962cdc53a8e3d1f4d211633f90129087210c42488471ea9210e42187e50fd23d52421d0c51b8221144218f549b8319b472087770e8e3704863cf2b1456391441888351eab094c784d0c30c2e19b431f84731e123d5433050c58b52430e33686170c791c263848a248ee319cc3b850c18c1e42fe2e68e870c991c263848a2ca17b08b485947098e12249285dc551039142d63b58731053542be72087750b6642b2384c709144d42a6262829f05c941a612590ae9fdb183c2e686290be2155c3254e87847e42ba535d0b914391c2672087751cd21c241fe8a6b1fda0e722c8c5911d0d418e03e906306653fb62d98a2a94d739043ba8e6907fa0e74427c5a91d8d1c261fe8709109e284c05d8fed14d629445334a6b943a04144d48fed10a217645358ef1215a1f527f6c5a90b66404c5334a479fda034a427c709143a39043ba87770e8e213c4198f7d1f4e291c8564dc18bb221462668608909f39043ba8e690e120ff4428839d016e39043bb86c50b6616bc2db80cd06e239043b98b370e9e42ec05b87751cd20ff4834849f109d21464288a478b52404a384c3fd143a09dc13a87091426041405d89a9148e29ac3398a670b66294611686da948f15543078ef1048e1dec7e387d507ba01d403e871d14a2396c28d8a4706d213c418980951b811c2638488509f4f04144d648519c8242b43ba4833820a2672417c10513611c2672087731996100c1c98a1d0b5216cc2d785b7216a214450b882f106608cc33984cd020a1c2450d8607133a183c2e580b70eca192c24485210ed121462db85af0b6639043bb86c50eea39a43b9874f166e0dc405d8fa7020a26b485d90bd093e0334427c3711c821dcc59b874f21761de479f87751cd21c741fe803f00860e6c14782e7109e292c27890a90ae1213e428884f05820c141b9829b14aa1cc403e9021055e03c43b583dd0a460cca85ec0bb07fa0334834c03f20d142ee15482b5204229527d3c0bb0b5239043bb86c50eea39a41fe8fa7019942e6082899e94b301f452c50b780fa03c27d3c03f0b723e9a85ac5b70b5e16cc2d48e410eee1b142018393216a42c450b50b58eee1b143b98ccb0582) (ReplayFast.packedGroup 6 0x167439a4c4180fa10342078ae1048e29fa029cb95025207445cd819118162e8436b8ea91d261ec461f8e370d3610cc0038053026e2eec0de8bfa9743043c1dc83bb077a0eac09286fd1742310418f84e2a30707843474c65971a0b8463251819d261ec28bfd17717fd45f60148136a2f7123c206840f09b215cc2a9517980aa00dc0485177891604da5cac129172a03a45e751758a02115a8b9c5090d2d3a0e7418e9d0e2945c602a916aa2df0d6c0f64bb981322ee28b6c76f0dd145ae0168090a2d312048b3c461225a459600e8e34a2c701f41ad87cb01e914ee26c8514857714ec15d833e85c30b8423882a48c0311b423986009d57116c755515f8986181a8a9c47105c20a8a89ac4df08ee060c28c50ff8b9a44d2784c66d22b2457c33691531e1243fc226844122a214628afc51322bd44e689c81eca2c33cfc3bc5139a2721de28afd153107a3c228a9d1531071457623a84790c85456e42c885d1e29456630b863ea2af04b42e381faa2ab23fc25388caa2a719b48a8c1dd04f5453e35f877ea29b0dd4212514b812a028c83c80f0a1ff19b430b8482a1d343a42fb427f83ae09fa873c64521ce43fa8a4c36706e225e28a3c10505dd45161999143879e105a8a0c3af1d9d44fe1fb8365082d02160458085002d44f61b6804703da3b7c7ea4fcd9f9a12aa89dc119022e058a86fc0c10b9e091c86f882f905e1062107cf1508ae153432e41158222045410751399e7e15b289bc3f9082d3d0636887550d9e102489b42d5894e011c0698f4105a944de03e82ab0ece0f54198432f87b60cba3a6c2f30a520c4c3a6864aa26b17cc78c864aa267185c1f951318602005a897c4dd06050bbe06e80ea8187040407f80c305dd3c6e78a866294730da451c472d8cbe3c6c33042f586260c5417a872d053944b6255876f0dc11a9e3538f84a2573acc09b51298baa082a893c5d50419413e1fa904e8e671ccc14d449989321062892c5130c7d0cee19d838ca09f0d9c8275123869a44861798332a23f142431f511d87da19824ddc0bb1375446e06180169dab19e476a511983ba146a76acc9f075e0ec476a509fa13e17da88bc51f0cb93c5e2028f169e7316cc79c51158a82163a889c4a71ae144461488d669e733ce41cc510f8a3e443612986629c9b03047268f84a217173c86c510982f206dc883c61f0cc944162848196a20714240c85101816e39347b250ff8baa250a87ec3d1083133363288ccd082d43ee2898196a1f30fec1ce50f7892612441e250f5868206fc19f50f386e60c8a878c5070a1201ca7c1cf83082d43be770805aa1db173486c472b85220e6a0b6c72b02d93dde3078f770c9943ae2f990e9886e105a873c5cd0b9e251a829c5b320a5438e3a386c50bee0e9406749bb816e26ea7d9c2911f6543861be842aa1bf0f4c1e88e4aa1bb07740cb47078e0e1f7286cc5b307fa414a67fc3830855336e1e38c9e990b336c642809f19fd435e1b88416a18f090406086cd04d542fe10e81f302bd40be1a283ad0849403675882e49fc31e5c27b4fbf9e920e0c283900d19853ef62838e509f4f147c2c74f898bba20327c1c7d10ee53d5636287771c813cee2d985f294df0f2c26382e494d3176432f8f830cc5299e4948e53124d29960eb8f8894c3017400b4a5d8092005a528c51f05f228fe0478346947313c4189472d88721cb251bc1b10cc90a4e50e810b0525284e1be85430b25284603e82ab205d15e62f28806890715043304293852628742bc84828b83170432145798af228a44d4c24b1e6915e62bc8a27144a0414870899e906716a43a38e44905f3c443b945f586ee0d0a2e0c5850c0515e612985788a07140c75d865c8af319b430b863f0cc217042bc827a8b83212c4268f0889070a4c2e085f5124a289c50e8105133e289451683f5072602dc2018e410ee61dd43bb8c810e8e28ac2d98fbf145e17340b687650be208dc22f8483058612ac34f87108beb170450e82930bea28742f2824f145219dc403c5410cc517d649281050bea26a44d389af1f4e1dc441945f5881202dc403882f14b629a45098a3914ce0e4c1fe822d0b9e011c2d980d30d821b0c0b887651cd21efc1cc82c30be920be40380b7105e298452f8a3714220fe4528482f816e0fd44178a3f143229cc528c36d008e08b420a482f94a22972403ca27144a201c516867714ba0d241ad81e3099620bc2c94a5d9c7a1ddc3a38a2b1efa2822424c23f04f5201e5378a1514da1dc67be84371c8117064928a1d052617043b88849100d28d61478322909328a4344884783b642aa405c77f0d7e02b2403ca1d020a267c4058a27143a04141fa90df1eaa1a723b8ca1d0526201c3b8480d8d123342403c5dd100e1a245144771943a04144cf85c10ee2202e5308a5b1422298c2ea824704151dc62e08a2707960a4c50e83f50ee21a24263880b0692334430183bf0b520b941478fbc9017131c50e868907ea0f2c71e8cd10c061dcc3ba877f077e16a47348c810d7e0e6414782eb05ca00fc1bd8381101a286450d8a0f141a183c03e86290616029a3b8ca7114de333c50a45c1943a041414985d90ce6202c12786630ee217042a089aa8b83176433986630b82150452e45c18bb219cc32f861d0cc61704423836d06b628d2423cf3b1c7917064248a65108e3aec2e085c50c05)) (q (ReplayFast.packedGroup 6 0x10be0d98275085d125e13c8bcf036606b40da851d17622f4c23f8bea885f02545e54097847e05d419681d3000604a4217809717ea02545d9442f881a10440d7916b02bd025e001851d0db21bd436f86b5003a0cb40e991510252019486e8261092e06c42bb8583012a30fc04b8c3b0902155428585050b0e459c21782c10545025e027840d0816025c61c8ea70719160e5dd8bc51792157c0e7457782aa15dc5dd809f16f515de04a80931705125e0b0917b039111fe759840088d3098c5ee4459827e0582196c3e5065910c620884310867091412189b28863103c545840f082209044e9442f97ea30e461d8c35058e45a21f2c40b08220432196c00307ca08e603280ea830b2f7c5ed826917b9014e12389c0809b009c8bb400584063a52001cb950252014c0e58003000a006426886d70db23aa474986f5065a01340cb8bab22f608e45d4404d82522e540298003000a006426886d71d523a4c36c86f5065a061402c804c87730f8c207840b0d2a1a5c2e18640809b10342088099009a02440db81af0366008c6038c610266080c626404d97922efc02681cf04d22ef2196c1cb021e06440c7832d077210bc8bd843101322f1473f8bb4886302940df84310aaa15dc0e78c5f04ca3152218c411081a0154048802309b2103c205855308fe04dc2188c00885f301c0138137086638da1dcc40d082245e41dc809917910ee6206840f09b2125c2a98577013202945e1432d984e45ec6108e7f17f206f45dc40058006014c0e58b95025200140c8818f065a309c5c783b917921bb4603815518ee1184091842f0dad0ee6206841122e10cb6206841122f60ee46108b8b065a45c45e2432da2f61bb4601832d0de610be7498e848773118409186d70db23a4c37a83b917022e142178e8516f510be205842f0aaa15a40048431863a0cea217c1cf04ca06fc5c343b988c2048c36c86f5081a1044196843122e2118409186d90dea10bc1dc81ce88631034205831d0aee0e321dcc569183a2f0c3768c00865b1364206840f037a125c2a985550aee10bc0e7400580062e540028185175645ec5d4846102461b5c7548239847206c45cb4239890a04dc01481b7172500160018053172a10c436c86f5081a102c00281cf0aaa10c436b8ea9009a2e3c63d85650ace31dc63782e3071d01362aa840d081e13940d88553036e11fc247804d0aca2f1c8be8c04809b300c8be8bc4800b0ee4130840f0822001421882690dae11a46238ea90366097c0da8bc903fa0cb2002cc5b036a3142001c053172a103420882390dba000c0c28059000a01340e78459012206cc0168b8704ca2e1222ccb9500a608e436e8003030a001402681cf08b20ee402681cf0b0609a4234404d8ab601345c6458397fe06b4628445988b23acc2184469988e06b45fe44598a3e072c20784110262122c2008e9503922f1c0fe855b04be09840e74431821e0494091846108ca17a2217c42f177e027462a442f84d2312404e8bbc809b103420585550ab6157c026838f05c631d21dcc26504ce3112002c1850dba001402681cf013202945e18c5504ca06cc62f404d8ac2156c636400580b21b7400282c1085e01c400c84d10dae3aa4206840b08220e342aa81cf013201345df8091035e008c8bf404d84ca09a4026858b189501365e581b318c50016038840d08160e22001cb9500a608e40e581290322000c36b86df1d523a4c39882a7000a0134206841108d202640528bc300aa0244011803722ee30021c3c4d70225013601f840d0772102c1d582e705d60c742c1838c800b0014010846b0dba0134160842f0861013622c829b0c9215841c3831d0099192622c840d081611a4026835706da2d942858b4c88d31034205831d07110136206841100991166206840b08220c141c4804d081a102c1b3835106c62cea1c3c40d081610442aa8561070e013660e8b8909ae1c540898bc3009a45aa218c7b1182a2e0461082e3183a15840e7826918210a9e23a82a6800713440018122885f11842af8481225a048a18fc55f02e7120425540058f62306a001c46908c211ac218842f08b2000c00280190c92044c37786ff063e319c0fb817318850c7e18f84e318f2454c5c846dd821e1bdc3798e8b1d26049426881230006006422c842f08c211942f48185022619261538c1a8bd3319463a423980a6072c5ca8129032e2e7c2f485550c921bdc74584d10472048a324c6dd039d17a65cf85e902461b7c36c87310dea192436ec26917391926206840b039e15845d3838f071a0c641608305174a008414d45e9881e102c230846917522eb45d785fb0c721a3a11cc461175211ac5d2801905c22de2029c3b907760ef41d582390c92014c0be819b0bd1192611c8b9502522e6c61886490322302c5d086d71d523a4c36e8c3f037606fc5fd86ed17751b7626b871502262eec00381b922ee2fea324c23918622e6c5ca8185187a1194091859d8dae3aa40d981ad036a2eec5fd8c3f080300a48bb423983a208e2196c029026508e60298b951736061461e846502461b5c754823917f60cb41018c2c865b3a54099848b005230fc0db8bba847330bc0c28c3d036206bc61f8bbb0276134c23281230dba1c4c36b8b77021e1034200840f082231044e98815138e26cc3248647048614b419682390872189c61681ff040a) (ReplayFast.packedGroup 6 0x3ca473f4f3992a623ec7a883ff016e2a0c57185b30da63ce40238abe9f1b3ebc7b8c6e31e513dbe23985c88e131b3c3844f69857a0d1a7b3c13118cd3d4654189a915e13ce6444888503c6132c125884514ca04ec0968049043a005c0f783bd038601740e44f33811a005a77fce3707ee203c417895a80e706440394ea79d4e05a2774c04714f53b5663a87c69d9b36f44a84ebb899629925cecb9d100d2e7e1278b9e9d6713ec22b4ead91f204a4753d05d009507d642281f504393a1612988069cff15e45754e7983b609e22bbc24b04f1071e0e48577038d39ae09488449c9b04ec265812902c1316e02c80728af3093c33b857897c3094c13e4ba184a619dc8a84811847e3cca407c2531741140e33b880f102226f486186171ede16fc281863e953b04a4149437b86f62f8247dcc5b15622a7447d88fd1c4b04148a382511c452a767128a9d131238de11680bb21dd2a761268a9c9c4b38944aa822d0176413a712c24d1509388e06e8e3f01fe015488d4de185d6417c1744dbd87ee10643ba8d379cd23ca2699ce471439316e62d8ab0999f0a4470d4cad86be0a44735841698b7316c4e644998b9a126262dcc5b15d9329e2a8866507da32261a18347056a0e4263dc4730a7714ec883851498eb332c7d74c5b98ea316c1ff86230bd610643b987750eee332c73486c51e52262405b80cd007e31ec34790c116dd31ee12781d718f304ec85f4c7783ba09e263acc5b07fe10643bb86c506ce3e4c4c48a9d045a3d3262dcc5b15ed31be09d81d72175316e4e6895518b6255457680b71e56016c3b9877719961b1457c85cd18c208fc636c1d721a1319e06985f7007e127c0b34c5b98b62bb2419c8332185316e02d8c6515f2430c2d48c5a98cb437c5424c638eee1b1462f4c618862193262fc0b71dd9316e3bb87471c8a2a1262acf4d18a33b7c20c4c4d807e28c2414c5b31051312e1208a8a886710cc4e94c49a1f22e2c3ac83df2131311e1e383791911079e0f380f68e4b1c8c39287471e7e17cc2b685cb222d31166a084231bc1310e1228e7898830bcc03e80f120360cc261fcf510bed30f66168dd89877302c6974c1d966e332c60e4c31848202dc1178fe91c8a1ed43e08b370e5230c261cc0b7045e09146108faf0fae1f6c362859b186b054c04c80f68463091411883df194d1c1605b822f0e0a3c7c0b8859b0e3e054c618c0f7013209ba107c66b0c2e18fc31e84ff0a1e16fc1074c2f8176033c72686c107be332c6564c2d9a6e108c6e44c07980e3522608cc111aad309e1e88f7098431734122826f1e4e1c7c1ef87d0983b091460dcfdd07be3d92277c4ef09d61da260acd311b7a108c6da4c119c16108c6ff4c0b9b5e108c6d94c079bda108c6f24c05966e332c07a83df1fb9300e11785f6980304ec0e8812917f20b8c4224a5994b226c25ffc66b1dd1087e10f862897fb074409d8fc902ea07025fdc0df00da03aa5fcc12902bd2fd614583950789018e06f830100c52fc608e811904452fae1f880ea88e30bb417384711d611d862e6876094630d842538a3097c3150c8474bdf8b9a2f7629486511e1a4482414c3fb094e0a447ce85f8904f209c414801697b7327c1d78ecc97af0f1c1bc842697a713c44d54bcf87fe0a4479c4bcb875a109a5e4c529069e15b22ccc5991d5a04da5e3c40719961d941eb8fdc978b0fec3954bc38176173c3a386c50e063d640688211093e00fc098812902c52f062f2915a977f01748844bbd8d023efa5ddc0c11f8d2cee26f8b3a80a7090c0294bb987ea3e425dac46102450ace14382b29767183c6594bb1879242523bec0c520ad0496207877c821f043c092475b880e1d6a5d7c3f51f612eb60848ed4975714a4197864e9753183c1228e8e974f0d141a182bd22612e9677f836b0ef23cfc2b84ba183c62e7e33b827a973b178c2ef8ed31d76198202fc3f300be3f6a5cdcd3304c609946974b9784a63c225cac5c30c852e4e3ea8b91990218a23a6c34f0e992e3e144828d1ecd2e3631083f2971716cc37a4b899c46371c2ad8e24970f455447e4b8583a642aa5c1c3a501e52e060f1828096f7185c2078b79851a0e5406e83f296ef14243214a6f85120a2c5374b3b82fe146247cc12903ba05a240ac8e711ae0a4447c47cb845e033a3d0c12903f51cd633790748e2714ec28a84db0cb91bd61fe904907391bce1b48faa8d6b0dec3d04631896e41c2315c3c90ce2176486590948a7b18ac1e886308a6f16cc51244698f9603da218c3d107be3b921f2c6d50fba193a1dec53d0a6e115a1ddc03f015d06160c2800314390ee60888e7e8757044400c84611cfe3acc71a41858822103c13083bd04be102c09d83bb030a069c0ec83e517e20ee434a83ab02b22ec45e98bd70dda2f3a1ddc3bd033606161f2818487570eec207840b0756162431c86b4877b09841dd83bd08d231447c6843088d30f942348be08dbb3d1472046b58c0e1a5a324c24513890f9613083e48bd325444898ccf12b516760f980e9031d160e03680168aef05d440444978c7a45cc3204431881e1044218849700a62ada24bc43114f10cb626a8112812f02dc7b440038006019419681d3012e10be094818e812f0cb40e9800302ea025c094842f17ea30c42ce851c885f15dc21784968aef103420880951782027c048802d170d)))) (q (q (q (ReplayFast.packedGroup 6 0x183c55b4fb18b9e08ac2f94bc39786254a6bac46d099d340e25290509787340c7e38fb1045e02dc6ba8a27178637c457681cd20b309bc803c7231fb71b143e54bc3845e02dc5e181cb200d2f0e6ba822f15062bcc5e187089a073f1c7d881ad01da0c145138fdb0c2e096482c85e50cca1544086838d15da2b641b481cd00fa34d40d58d02a0bb19042d38e469fb708bc05b8fdb200f30845794fdb839608bc57985cd14b52fe609d8bf89f8f3ec41178f728c5b16cc3164f739e322bc2334c6691ee63d727dac5c70b7e3b227d8c1ad155d3c6678e8ae29dab08bc05b8e7b848a3b6460dcb371996306a6f8c6170cd2447a6f7c0df07e536f63aa875e9b632abc1228af29aeb09045414d4b87ce0d1a5c6c451089a0a345c64d43888211242674d01a1ee133a617c3470afe0d022bbc7590ebe332c3a58fdd062b0f6c18741ad8aee2dac0d6857712b20c545b5c1d713210c560eb8e7b0cf230bc0858d43078e2f5c213834904f208fc5b5822d062a35d25b5c23f02162dac18ac31515bd2dae11f80b716d601f461d8d0101ee35d40df86cf1a961d1c2af8f589a870c141508279158a2ba41488d43045a092c5444d7584962a92617c1d7185d34f614889509a3f011c64e4c4fa2ba0a8a617c99102162bdc34682809323042c34282808d731ae4056457783ae15dc4a9459d8be61ed459b8ccb200e3d922bbc59d172e15dc4c88ed504962224442859d144e04ec10e81ef02522fe44228c2f189303a423b4c2f89fe0f3c8628a5d9d3e012a4c8ca5d0426264252ecaf30b9a289c52dc13b02522fe44228a07807e127c04b45778b3a0a043368a070aee3b52503c279047e092c4c8caf3185e2a0a32cc6e321f116760d68af08a6f07c40fd443d887a10fc31043cf8bce178472340499d4e01240b4403d811a00f218ac07d17bd0c4607383f284eb045c08d818e842f0c441e7831484272bcc1238a82835b06b413a810b0b66085c27882130a6e077413c8d4912a216cc116824b15010b6678c8f008427042c2d482170aaa188c18285eb0a362e040ee8bfb042609e213ac1ad0b52085c130830505b209d4074865884eb0c1410b81ad0b5216cc16c84f10aaa188c2f58d491daa296c0ee827485b3155431185eb0a362e040ee812903f607c413a859d09be313c28a4275850209e4127868e84e70b643d741ad84e6042c10b84f1035a35d418282170aaa06b408586230a36077413c8555060a188c28d8bfb170217ac109c12903f604740f8821302be05842368515088a113452e84ce835b085c2aa8623060a17ac2718f6f03ee07e40858fdb021613c477a8fc709e2042c77a823f04ea06446a48d631a7a347c0d981ad021e341469386d700520804754813284eb0ffc2788b9301da09d41608bd71ac6347c36f8a59189109d627882751716298a13ac4f107fe0f6c5758ac706c23ed2139c27301d2098413a8659852611de09490dc84eb085c139865909e215541ff8623060a17ac28d81dd13221a3c13a8555060a188c5038ed50bca14ec23b8c4f88da2112503c3050c4615545c0851b189e04a46de81fb08da21140f8499183ba26446f8465981d215543118261060a17ac7b781f921ba0a4a139c21709e215541ff8623060a09cc7d88a070bd6188c2aa868f03ba09e412786591daa36c46f7855f0bf21edc7348f2915c53ec63118281223238ca139c21709e2155431183050bd63dbc82e8ef5049e3b546f682731f61417631185eb0d1e35da77ac1d704f1281e28d8d748e63129c1b08ef48dbf0084235829d0e621b7c71a450389be145210bc26101da140c0858a07042e415e33c898983ba0a0210bca0707fe098407685030216412410b84e903ba04a44c450498d1a3e360f08280940f281c514498984f2064411f81ad2092415c4c48f8d1329415e05b90cea09f074c2bb4217842e2e2c57250498d821b0c6658e691f5e3ca45b74a0784c203b45034b938c1e2e4a7edc67917c13f1e1398d769f7f17345e74991932209ea7d8c4f107fe09e44c88d489edf2e047b74fab816e42da10bc60f15f1085610b821507893e762f28662932308fc4c8824f1dab254c1168a82932326441ef86291daa2bca4c8c9910f8e18a43078af293232cdc6658f651f5e26425c9cb931f5d38de09d81c09b7b103c311851b0a2a187c26e84df07e603942174b81887e112c28a4a078a06042c3468b808a0723ec73f89cb122636f471b8503140e1a0c1fb84190ee61dd46658e691e6a08fc7ee860d0c7a27242d490f8940f26f44fb908713b6076c72689ae8a073e7450385030d063cac1b38bb90b522ddc4d845038a0626fa503ca0713793e764fb89b91e5627e2503c579140d36f66de89c89f23127c796c03f11f13bfe2d48bb89cff23ec73f8eff1e593d46060805b045a3b82796c9531cfe08b47a88f2d1e722bca796c22d0182173c79685a921862bc27a8cecd12a53ce61238c2e9d9b173c11690d915c539fe47d8f391cfe24e447d8ecd1e71087e10f85f29d9b39fc76689a912b13b367668e7f80b61dcc6658e7f1ea23e4411f84311fba094c5454f919e6a2a227a8c0b700b61ddc36280cd007e1dcc6658f510af2076c125827b0d062bfa73fc05b0eea39a41fb8f291502016c05b87770d8a033401f8773199639fc7a8c5cd18c208fc0ed8c789cff016c3ba8e6907ee) (ReplayFast.packedGroup 6 0x25541a881cd043e1c144aa4b9396ee284439883c7016217ac1bc84250d222e4c1158379078e0c142f587f30fde255449c836909e23db46388f6f18d52e4e2f58b770e620f1c1bc84250d2202c45c94bc19cee17ca5c9c9510aa2423c1f690cb043f087c2e7893896ef1cc46208a1101621e964a887a512b5139e27383028e632844058873112951e961ff8f7116691cc639887a707fe25444a78291105236f41cc47318f4a1e9c3988954966b09147d747a58d5a1e943d3c5b312a11e961ff895112b60a4459a4731839a0d8c27884a70ae21e9c3a387ad0e821e94640871d0f462cdc1ff853d0c521cc42fc83df184e024c13180f4966b09147d786e30731296e2d98b9294630d441984a1181622522414c36305e642823a4c03f02c51c961e382b506f20b9a382c30509e2379237fc28b1d21153e362823f220d13e61b180ae88e71a0488f43b99fb61c2216ac71d190240ca118c36900fa28c210fc3fb20a507ae0948c5a8163087c2a780b103d60f1c118866b0c2e109431e863f069216a423984e90c2e19ac11781cd18621c94137823f17fe198426c8bc0846308bc05b81cd184228bc11781cd06d2074461d41eb816208c433586170c7a16a411780b703d630c48018a7a846302c411780b7046207346104231958e0b5457540b18c4613e47a48ae501622be43358617200618f454285a9186102c611780b7111617341228c210b3a08c460d8705039616b43da86c1047a28a460181530e22296c37f86e7150a0ee405844f9905219ac30b863d0c7e16a42e38c310e9230c427c8bc11eb920a605b8829048a167460d85a90d82054c0238ac1143e1a045bb4829816e0c1457c8ac715d61a041b180470522313c0a98e1b0d820df459b874f20fe2b823a4d003150908c62e682308a9f087c05b854f045a29e4556874915620da44148aa714222aac179807d14622adc33586170bca4072518c52922421d5c3aa86d50fb203c41ef8ff494230f1c556822d14f2219c4358305056a0de4212866b156e17345088a310c82169c7b58a07218a137426c908e94630de4433886b07da186430d8b351caa423c862812d03563f62508c3050b52171c503849f0be21edc73490f8940f0de415a83c720191d2655680b7060a3d243408aa7189e0d8c02382911c360df45088aaa8a9f219c435821f016e2ab46998ab106d20b5455383c70a9e2adc3358617084a18f431f83790b7e28c4555454f86d202dc2e6854f155614a403e91210eae1d5436a87d901e20f7c325454f8b9a02dc16a8aa7078e0da41fd82b506f2311c36787d70e921c2453c8e7b1ec616a432085a709d2153c1ee830d051e0b9450382e68a9f219c43580f100ea287472c854f1c8d3dae23a846d05c93d8e2f987b70f7e39a40b883991ed6034a73dc60d07da3fd428f908e988f1d1c36285f701a6127c01f8c4685ab0da416a4d33955a0c147a48681154e313c1b182911ec60df470d4b3590ce21ac1f68f610a9e423a518c2f300fa40742f18d329053011c51842d585220b52238c29106c6359c20f8e1a843f11c4117821f10522cd457b81cd06d230ec0e88a2c9bcf08bc05b9108966b02dc62086ad158a3efc84c8ade9053087c238822f016e39ec57f421f88e208bc05b830510523f1485d8b35043e16cc5728369039a13c488b8de5a0e237948608dae843f2cd411783050bd63c8427883691862087c53f8de720e3301c600851a9e4308bc78e8ae4966b08bc05b8305166a3c8455e8ac1157616cc83850bb9f8a08bc05b90bb06f243742d98ae50aa2073484783ed2196445e540910984824162883c72304dd43761178379060a17ac6188551211e0fb48658a8509e20da46f350cb8bca096433250bb9f8a08bc05b830521763c8456084f1039a301c61d90c183a2146a790c3ff045e011c0a986c30d8e39a479f8f210b662b9427881cd094e15c2790c1eb1e422b9285dc36906c62b027e2c3ff016e310433a86ad1f7e3f142d98abd15ae4266023807d0556410c0a94fc59f7e30c47e28a7b100f179412c88069f8b02dc02381530d821b0c59b874f1cd241fc7908ad69f7f0d8c1a88aba90533b5411785eb15d616cc7df869115f213c44148ac7078e3f142124fbf8b6642646188fbf1515426656385b307fe02dc14883990ec61abc84ac04702a5167611785cd048a1672838c4f1043d3efe7df8a2e9fe719d44034fc586d20de410f8ae088e311c455a4e4d80ea147c72c4de79bce3dbc6f24471816e0ffc7268ff318822ab455884f108e22aac03e8b8b1e520f7c7e244719c9a3fcc05b8aad0b660ffc1828471007e1b4a238c2b506f20f1c2384ff387fe02dc5568aa70b66011c1b1829107321e7c3ac84a7166e1d3c558907f0d5a2aaa39fc1d11cd5025e06980970e7e1b1a7dcc1d117f11ab633a853f06fa438435684249c9b17ac7e38fb9078e2ab455b85b31fe629e450e81d11802393434884249f730ffc50e8aad1f722a9c2d9822d008e0d8c1488a790f3e074482fc49f1cd53efe0ef8e4c9f732ab455b8fbf154d3db62f2840b1eda0ad41bc80c71f921094736830107e6195c19f4c418cea3c3a10fc3ff016e01f462083a1043e17cc1ef8fb90f69310603e82f307fe310419883df17221d420f5c047094e034c0f585f89ec702dc5538aab008e01f41558f62a0a3179412c86629f8f)) (q (ReplayFast.packedGroup 6 0xdc40f687770e8e1dd464087730e9e0e8c1d280c106620cd41ee83db05ee149c8b18f25049216ac2d887850e3511f60388511032e11f41934f259e4a17c27becf7d06b60db456d8ac1214315448474f7d83da1ddc3628f7d12aa02dc4aa8551211e3bb4560508f85f20dcc8474f7d83da1dcc3a78b37172e3df42f2824f112222344aa8adb016e408483f906305522b0428f86630cca09dc30f861d218a40ac769909f8bca04ec0e4812b177e070a7bec7770e8e255457b8a851efa2b92793c2f90a2601c431f8643064a0dcc7935099808e02b2728c50705f20ddc72882bb198645747b050958da22cdc3aa877322860cc2849c3ed064a0e04793c3ed1e4d42161ad83f7082e1dcc59b874f20e30bcc03e906ca0ab03c483183d320a71d3c3b98416a03b37041df901ca0671b4459b87550ee64512424cae900fa38f43b98b3703c6212407b501d8a7e44326e0c2f906ee3702092c2f90249406e1f690caa01b129c5d24ff38c2e432a791cf2307393f6624f856a9aeb16a47d8463b85863532286cd750a1a18ea793d08b064d356634b8d5885870b0c69d47bf8be61ed63da8f270f7d3f5e8808f4d07a631427e2c7810dd13efe84987268fa717343e94f978f061e6a27ec4fd0c8134f669e894c9ee7030412080f69e4f332c7688f269ee31b6471a4f6f823a04641134c4b848a312a7b6d1610add25ae0d6896a9a63098c1338d309ed707bc8624f639736353a7aac2ab06960b4273bce770f7d3b961fc8e7f09e20d9420b82d50ee91b8e7d786e318e139de7688c3a9a8f0fbc0754d3787f23b92633ca7d0ee22b2a382c5b30e0909c61388d371ced307605b80c112890b0e1348d5884e3351c138864504c217ac6a686910586076469742c3839609c4161813b12b2173405b8c1d0f6a1b046334f27a1fa3f72785d085064509c61388d47845e0b0c4ac4d418482030479342719cee09c469bc2c304c22a244ac80b115a60b0c69b86cf1c86035c0758071145909c673b82c315fe09c412c8d4084e308fc2f282c304c2256405b80b11fe62b4c57b87cf158a129c0e68f550e4609c45cd8d4702ba3c2a7aac6c521293b5e1618af09cef0b0c73b8af09d231ddc621cc431ec93a0674080ac9cef0b0c73b82c312b22ba47aa8f4c9cf702940f64e77845e2562726c36d015d34de05b8fda858734dc72682c29ce31a4c6a64e4d845e35ee61d87771a8b1b147a642c3845e0b0c7b94d378586254c62dc3f918761dd469b8950987308bc6a64c31835a2b2a616cacb15ae20a455e4bdd8e5209b2161c2c318720b0c59a87d51cd231c44a845f9835a2532161cbdd0f9e0b0c1c18cff0cea256c11780b715d62b1c1fe85b3008e054c36186af1cd21f046a28399058e17e2161cbdd0f9e09842f582c30d2210ac1a4837512b62b1c6168ae0858730c41618c5b1ad308bc78e4c5b845e1f3c55e836f1af50b0e11780b70f9e2b04572804707fa16cc0a986c10d861abc59b874f1cd21f041cc85f905860b1c8108c5b15b530c63e789510b6625547268d6906920dd44a589391862253a726c9510b6625543e78e4d1ad317ac6b4894a9c9b1f3c1a483750bca0ff44a5894f00fa0aac12c813b044a02cc7f5875d1e5135ee6168d4506ea2b5a62dc55118b535ae7a382709ad30dbc2538d6b1fae35a2181c4f10b6635dc7b78d7a80af015c1814e13839a09ba5eecbdd1c2608bc4a64e1397ba253478e8aca9c233b248654de58276179412c82249b9b09142e680b7183a10c4699c7731886392a638c3fd1e5131ae25382ab0726427a62dc37517963e6a626c375084d311e1b681ec98870f4c20c4c4180e203aa61dc3f9083130c603e85cf048203047a080f6985b02dc84c4c058e9e418a600c55121952f7620981ac978702dc078470586c21c125bbc34d1f2d28c611590c694230aac10a47f7848e29e2395c2910e551ea62d98ab48e0b0fec14884a70e091e961798a308e570fec1cc46698c2e19a218ac7590ebe332c3a583150c99087e6778caf0126343210ac07d05e61e920b3c1d902cd06b60d68bc30162087c50882150e561ea480187f7045624e23fbcc2d0cd6185c49c8b770c791ea630b8f490fee1fd4334472b843e085450880b10e561ea4115900312711ea661683630cd6185c8018955094e1ea4137824112712dde2e782410b522f023a8c5c70b7e115a10aca11043e02c45bb8c01180a08ac4ad8245185a25541b485cd060a252c3a8893917ba0de410a87b50f4615bc2f885710a3e16a42749055211d30b60e68954980b256c1228955039a09bc38f8bdd8b9a252c5ee8750980302c410f8b771e92252a10ac2b506f20f1c205849f0bde281c60085c722ae0fa410a8e1096ef2844058872b16ee08ac4a88955127224940e88c4d17f12dde4ad8955039a129c621472b843e02c45bb89510e56253a5bbc68106c60df4160830512a20a446278e1a8ea325545bb894e8e570fec41487511cd21caa600c2b506f20f1c50382e508f23dac3204bff8276058a5eec5cd19963014726865097270f1c1bc842496ef0da403e8bdc843f02c410f89588f4b03dc80d8a308e63179412c8ff28e0b0e643af8e691ce21edc76b421f81621e9c508873101622ddc5c9821f04561e9418285eb129e255449c8351039a13c44928259180207447098c2d1ede373210fc951129e) (ReplayFast.packedGroup 6 0x76c38780b715fe14cc61d470f901e0032118c579001b00341188954801b08c4006870f18ca2a841168b6f21663902387c231016e2b941258e410eee1b1463645ab86da011c73742f580fa419a159d0df133508c600682310e3624e411882f5229207b43b9895104961dd4734874f166e1fcc13081d70b561fbc4a6813b043a2f140f7894b056601d483384ef129d16ae006823112b50ace09d81c103922a7427290c5108908c600685ab06e20bd43098bb91c721dcc59b86130b5a0fd41c980b70eee1b143bc8f3f0eea39a438e8ccb06e2102438785cd21be1d9453e885b10ae08c47a680cd178a17bc02082b28e1f38e43bb86c51e9a08b454545338eee1b1486844ef810e3cca159c5330ade15c429284ef056514ce04c809f01e20f741ef83130ab63fd217ac00d0bd6104c17a86230d1e14cc38d8939049609ec0e989248a670bd461d87770e8e1dcc2f58413001a188c34785330e1e391474387188e1f16cc309453385ea17ac209800d0c4614ca17ac00d05ea1c3c49c871ba1be256a387c2f512b2075c12580e9027608740f990fb0b610bd600682f506e216ac387471998362a2a387cbb90c2516ae71c853b8eee1b1429d453d8a3e15b229dc24b016e31b217ac00d0a7638e43b9837104c214f417a83ed0c2616ac14946139502437c57542f58b52098417a453d8bd6104c34781d704f608fc60d8afe8a77092c006853d07da14ec30d86190b62144c03881d3032e0c9c0c9847d022e0a24308c175029116ae28985aa8b63098414945ab81d242745d7453d8b52098417a800d0a7717ac20985338d1e41a217bc0e9146a0e6a17ac6410a260a4a14ec89f050f0d6c831412b8e1e1b9208ac07d20c902f67e48224801b04ac195889b0c8a104c14e800d017a2e5c4ac40bd86e207b43bc8f3f0eee1d1c3ba8c81129a0fdc3f887ed04c2104c27887a71dca18a4033806907be184c30880bd229615c437984a1094a1e143ce8532817b0e9405f80bd1a0617c2006c41311360a740958e39022a1dcc3bb8b370e8e1b140068e4505ea01d41438b9715110bd672280b701ee08fc7848a89145a17947848c4918f60bd2006c41311360a7409581150b52430c569800d00ea094c2a881d7039204ec7a88a88801b226c0958413053a04542d490c31c721ddc36280b70ee62cdc195840901ee03c411f83d901b603640068a2d15120bd62f290c3189214ec2368f2d01990a7613082f6822b30ec3bb87470eea32041fc832b0c8a098414e8075022a391417a84f10c5214f47f3843085eb29f4143c24f18dd04561b880b718761ddc36287470eea320438e87731e3e2cdc1fc85b30b5616c414381fd227a173c7ac822d1faa128408a80430126319c2788217050a0bd2143c5b300ea098456582871eca08fc6378a80850f0f742d885b306e20fe42788313012a01a48068286853b02dc61d877519021dcc59b83f90c8a102407b80f107b20f7c06d80d9001a0a7431484e909e23124510429d8b661c62143c3dd09e21c6c18687110e5e0a72006c7770d8a1d1c3b98f1f227a173c7ac822d1faa1d9425081150082010c143800c8e33098412487190e1e2b2c38dc3df09e24392095c89b04c2104c09582f79cfe2b3a095c37103da1ddc36287470ee61d3c59b864504c2094c784812b15be2564569807d210a0bcc8108333016e03dc06d80d907420ac41578523145a075c38d8e450be2417c544412b86e207b43ba8c810e3a1dcc3a78b370c8a09841fc812b0fda1fc44a6894f09e2421417982f7203e418c1ef80db01b20c4c15882af0a4618a403485ab0b62053a095c3f906e207b43bb873d0e8e1dd464087730e9e104c1c6812b10fa2efc55c8abb09e23fbc842487d8b6630b2095c37103da1ddc36280b707f2094c78487470eea32043b9874f166e1914130841310fa01f456484f103ae437472286291dca29fc1ef8a232296179409d8dc9025614ea43ec0b701e20f7c43e862909e22b24810906307423c9243ec0b701e2036406d80f70b6616ac2d88ad72042418c14382b1055e148c43e4bbf808e3f2a44fc3a30669226e7be837103da1ddc3a38b97113615448478bbf12b2252c253889f1272173c3d385f0977f2e5c7be889b0aa2423c5df8ac5227a227c5444bbf9efa0dc40f687770d8a02dc5cb889b0aa2423c17c8bbf00ea0d1c1e08d7b019a08b46f28ee8977f0dc40f68777016e1d1c3b98b370c8a098407880f707be2efc7229108977f0dc42d9889f03da2efc89e8a80977f42f453d489f83ae094c2f2813b1d3e07240e18bbf00962fe244dc25306e207b43bb86c50e8e1dcc3a78b370c8a098485d80b717fa2b7c450889d00fa408483f906303ae03c407b82a907420ac41578ac50a3e148c06d80d90e3639142f88a89093e179409d90cb213e3f3a38dc89b113e2ba42da85ad0e352ff61b881ed0eee1b1413086450ee62cdc3a7877519021d1c1fc90c110f621e412990dd1c8a29fc6f2911700ea2ff451151179c8a02dc07880f707be44263508fe784923f9c38c50dd8b662b5a860c0b700fa408483180f101ee0a1c1d082b1055e148c1ef80db01b23c942d985ab0b6221f643e871b8f0a053c38d80431faa092285dc37103da1ddc3a3877519021dcc3a78b3712b21fb43f8894f07f201f417b80f1203e418c1ef83a10f4e3c9217bc07d07f2))) (q (q (ReplayFast.packedGroup 6 0x176433982530cc6197c1f6861d05620d241b888ed11d63b2414f860106410a1e2ec8673050d076e0e08b370ee609ec06f81d70bb203b4209810d0ce60a1c0ed82b1882e38f41fc8b62850f01f41ad910f2065070613d80df03ae17640768413021a19cc0e041db86e20db459e41c1882607040ed825310f221ec331865f0a9a0fb47698bb9144509ee0768413021a037c0eb81f58bb219cc74241db816e01f407880f707a608fc20b86630ee6147c60241d781be14cc57d83f903ae076c8508add03ea0d6c83c41f59132225405b840f08262b7403e835b01e203dc20b80d7047e1dcc3a7902120c60aa428f86610cc60fa41f683af078617942f185a121520e045dc8a2a83b714cc57d83f903ae037c0768413021a19dc5b68af503b6428456e41db8eea1dcc3a78b3706e22bec44b8893016e01f4810906301e2316c15882af0a46036c06c80430d4a319457341d78a663cb20e4d05b0cc5037e0ed872f01da104c08680df0392256c57c8e390eea39a457583f503ae2b8417c837305ed075e3b98ee1047e1d3c1b88b3720420ac43ba8e691146229c1e58c5b007e010c26681d7050e09ec33f8afe839303b4209810d039225444aa83f51c820dc4417877312722cdc3a782f5129e31bc1258e5b211e06f426681f51d8d07263b581c906e20704448888d150a2b9472d908f0bba390428f8773170608fc04381bd017907260768413021a07b40e48373056a0f2c62d803f20c107263b581ed0ee60efc62d803f14c907061b8835b15b5037e0ed871903da1ddc36280df12b6317c56340df83b61c640f687730e9e2cdc39780ed0826043413081c112aa0bd44a781c90382076c38c81ed0ee61d3c59b895505ea253c78889390eee1cf4665872f01da104c08689590c1e252c3f787f31022092c2ee81d70276037c11280871f91072633f8f27052507060768413021a076c38c853b03d905e615483a1209a0d1a06fc13b043a08940e081c903de0edc28f85490c9618841d0879d05a6037c24f8e6b02f114ee3b98f110a762032408c1d7049600fc63c480d816e1ddc3628ee901991c661b8836d15810efe3a78b37150a0bd453f41db83b61dcc720872f01da104c0868c631f122bac4a8876b1501076e39788470e32076c720916f15ad076e1c080ed082604340ed80ed0826204408641db898e1d3c59b8689016e0efc7888ae106b6076c83143bf8eea39a41e584c70d12203430183bf0bba16a41728c7b1501211e4238c639c82311c55e484781da104c086872f18c6256c3448f11108e24e2631c0ed082604343978c63158e3c44344884714f52046344894f10223b82397c5330e5e1dcc7208ae68e5f14cc3978ebb0e9e2cdc5738b6d1e620fd43ba82f906e639a417b4ebb9e4a2db2397c0ed082604343978eba9e632bf457a8add06e20bd275dc5331d763c24209868f01da41a40864ebb8a663aec17c837b18ce3cb620c8f2592ae3cb462d4ebb81da104c08685331e4a2b741ad81ed12ae316c01f8ebb1e5b2b0c02389569e4b14cc784c957150e1dac57e4593848a14a45c145278182149a14ec07d06b6164c20b823f0ee6199459b874f0a3e0a725eecbdd0efd3b9628583268d9309143644ee186b630b2760c0f501ee0f7c1cf459386b6105c616877283b7147c0ed85928f1f0d6c03e869d05561dcc84a874f0f1d3a4677081ec8fa31f4438f4b83966e332c327865107be2e0a743c2450e3e1c9c3668ccb1da243f41cf4e7f8bb618225b6ce4103da0dc45b64e6f851a0a241934a65899a2992728c60f0c5d39162648168975719441d08baa9a6708a48634d038c1e193a661c6c10d8a2cdc7484c7b851e2122637ce5b0356423a636c2f91ed1319e1fc83f516e1120e33b848298873b442cd8c428ed702dc12385d5105e10c41e98e4a8037119c00d814e8a4f1754725428786e202dc03e8287204203c429385230552036c06c82eb0d4a0a3c3b58848808b01140664c65a15a1dae2d785b70ed5316e05b8eb688f311e41904c4980fa2eea616c74f166e01f407b80f507463e5260ec0b701ed306e344827a97fb179412c8f6f1c212fe621880b70b9a306c69944bd8c2e432c7da854d20b901fe03f852d029d12c625e84b108ad2efe115824104dd2ee60388511064a0c9c14f838e96130e547604aa180ca0eea54ec36d06e22c222b5c4a70ad528d6193832905f20e3a44fc2f90685226e289864090fb02dc3e5484987ea0e62407c39703e11c6e0e68a148a6703b4209810d001b003438d880e846339044a8400d801a14cc118480f801a316c4ac4533a1be24e2006c23121be104c130800d0aaa39fc299880f0d0641a453e480f882609842aa8e7f15a642bc5654533801a14cc4d482310a66003434185070c8616a486f885d10b22a047288a7f06b62ee2299c2310a660032309c4cb05c914ce86f8533151242bc54045338b9a14cc61d820b0eee08fc36286128beb0be42fa4613816e078c8684533816e092c0ed8ae90a663902118c61312b62e5c309841304c200342aa8e7f129a184c118895a8f3b1034798470f8e9e2cdc1ef83db20d908c6118800d0cee407462d8985183a0d6c42446138826098400685551cfe1c3c56a8613001a1cbe34185070c86330c84980710b611c6e4d4800c8e330be41bd46138e321c3c57f8a8b0ee2184a38cc24b001a) (ReplayFast.packedGroup 6 0x448403a89af04de08bc1148a4d935a40e450b4a458ca2090c5048a19a072267a2c9c5290e9e332c2c98ad70f7601d41d08651135f08fc15f899e908f01d411f82be833715543e7851b078e109c1a48bd7143a07345108a4d108e13c461e8d5b0352066c0d081a7148a416c6b98d2b1a4e34146b784811d05211e50e84270692295c4238a19207226bc05b80b100fa29cc07b878d066629da423c1cd045209bc38f87231996211c539878d14ee14a42ea8650949b28b43e78a21143a155428d84f1078e109c1a48c0704c63042522ca1d1a9208bc51549aba07628a24d1c271121d16d62da85ad1f990b5650f89ab13462eb41e38f050f9e1a2c12682d517ae292c5068929149a293c5248a43045a183c29490ff0b6629124d5c68d1e1d269e81182f30a521d347a087d9012a3fea16ac9a3078e3c1444b8bd7084e0d2451682d51096213471242d58d1628ac1268bad134e24dc50d85cf045a298c16a9146934f288c2e6860f09e20ffc3a68065228d268e1e38f050f9e40d44d789a30d1640ec40883ff17ae26b44d58bd30cf226944d890230c1e269c3ea85b3172140d61e38f050f9e40d4526868b207620445eb84271496292433c8a430692293c03e902306661f643aa9066a06b104c34581ad1455402e06285dd20150ac6158876707b242da7cec2ab20111aa612d8f9c8afb01f41ab82ab016e410c783450d8c2e1aa464f8cdb075e1f0c2be850c9343011c81a45db935626b425389a08243046408b8160807700ec09044af8bb612bc30445c18b861704140503d802603245fa44b58bb20f2c25a860889070a440ed425584aa120c76783f12079427649180c1121d1ae602386b91e0d3b7e76f8c6ea12b29241be8a42874f0aac1d350939e92290449b8047020e037423c8ad5180a3f8c0754273863609ca842c58d0d3139de16d804a895312142544097816e08bc253836f008e025a3c3d0810f0d2e0e3118e6a8fbb173c1158e771e751b561228b8286671b543ee86d10eaa01f4294833290a30f2c2ee8850a0ff09145c187c8a0fb1a0c88f5079808e0d5c053433585560d5c19a4e859d0a38f27bbc5b30b9a3dda80ac6190b4d02e601280b901991f2e11790150f95072688e81c8a0e3012c00442178c4e085a836c375064504260848f04852f0a5c1864d5f85820a441b182a11abd41961a890709f6716cc7d950639752105a830c0750aa2227a2a3c54720ed3d561488f549c9b011c72645458b86190c31e8d3f0a8a180a82fc5c30c2e199c31e505d816e08bc610505b8792109c266838aa09b1b1488346bd8d7a1c9a77fc3491dfd40865ed8340a03b144c83e500d9a8e0c9a26bc11d02320872003c48b09ae001a254c13722da12a2804c245016e08527f7c5cd0ca13f9e29981ac88db11b428a4fcf84ba023c33283ed07e20d1c1e081029f9701c48494f5f9ebe10627cac5c3214d3df61ae8760994708ac6514f6f84822a1a16ac06505a93d8e06e877c85ab0fec2788f3b0b660b543db4ce199c2024c6464e8d9d1a01aa7a8c05707e51e7e08c811b03890596148879e825b131409681649e9b0d742d0405f8c2e037420881071e0619ac1d483af0762197402f8ba29e8314a41ae860f0de61e8c799c74f19961eec1d0864a9e631a3467f4f2d84a2041413c4f278cfe26225cac5090cf62e52792c37d1f853b86094863102c1227e1ba889e9d830f2433e8ebb820e327a74ec2590c553a1656b87729cd714cc1384e3f818a2032713c3c90cfa3d6a62dc25718b5124631e86030c0a12447b04e1f8176432270bc229194538461c0908a9c1f03146f24d5d820e14ea5ded0b90cc911e61c185070d0218fc3218bbd07da11e269fc5c508da180a698c28521692e6e7b18b9b1a6234fa63dc5d90cc511fe23f8e348de30d1c1c546e99a76341c04a8ce882271ba43788007826e001c0894c799c1e35742118e1698df08a48584c65818203da631c3c70849317e7348bc498b703140478c4b81ba040a602c30505220a8464a4be78d0243825f2cbdb1bc20e425efc2b705d52f6e1e583c907212ee61a78bde9753453c0554b798d363a7474a4b6d96da37542ae8dce96db15842af8e2696c703a47114b3d88b6121416685630955032e1d180cb05a52cbe5f28be707e52c1e2088b788fa30e943e84ad78e9e332c1994a9d848a183c3278e491ec929a62d9859c94cb08bc2f947358a7e185c39a48ed8792109215fc0dd01fd048609082be91d7185c335863c8423175410848a783aa0ef42c748a386da4262199c33506660e848044897820e40ea449c777108f02ec7ed433786b616843e240f581ee03d41d183a507ba0f7c19b8f0d0ca520460858c9e901b041c71f479d953a2c1c1b78b2e8f1b0f243388c9e8e5f07347a290d68d4b091435247198ce6176486a44c19da6384225ac4c1096a3b4a352cccb166e3b02330cab70a522ac22d0c74f166e04522a6c07d166e1d3c616823f0cc6147c8324549848a0f361ad81d7985a1dcc8b741c1882603b408680df03ae0f3406f841301da04340eb86730bb243540e041d7882603b408680df172e075a29dc66b17b510ce62584328907094c24143bf8582387a162c0bb05890bde1fc8ba885630d5c7a042878cde29a213dc35720fd076e1a5878c8383037c0eb80ed0826043413d81c1166e1dcc0ed82870796)) (q (ReplayFast.packedGroup 6 0x333a1c7ccb30c1a2c1a13fc41305120a2c13f425588260a24145825504ff0e341c7887307961334172425584aa21ec43b886b148a1dcc3bb8ccb0e7a220413f885d0e360f2c3f98873008e3d5213fcbb3106a22a212ac689020a093412a885d11521754105823f04fd243e0f08c1a84732264209887b06b6292c448838f10e6290c3b98777166e1b143f98a4f102e01f452080b7121e42dc435810d01ae0f4c0e6823920c5293e1e5828905161c6c42e80bb099a3e8c1754a4d8a521754325438f882621ec160838f0fe60b041ad8013008e41c2525c99d107929161ad8a439c7a2202487c51f0a52243c4544a41816e01f41ad903320a928f62d988ee84ab19dc12a4a338a12163a50dc09100fa341a50cc23f18ed20161ac838f1ad91ff63fe85b31009285647885b3120d26c62d988d48a0f2e342838f0484ff041413f40d1a04e0342411c823035a236223cc9051212173443d82ab020e40e4542822b08f21ffa4d6c0c5189526862d988b2933b0a2414680711dc9184e144828b078e0e143094937a2823aea49ac805008e2352140cb9505260a02498c0d71a6d248e1299150921f1764339910c8cbf06a432f48eb808e322a429c3c908220e5406e8ebb1d8219c45c6484d8a5231e2425c38514dd21061e486871dd520fe144828d064120d62ec866f1d9d20c61e486711d751fa60388e6e8fcf08bc2e68f3a8fcb102c1e48bf48e37177420880c517e90f8e1f483e30789170605b89a08a77141475943a7812a31f2067c0bb045a314406742818d1217020f1c23f2251066e1ac85291d09042651683a703c60424083807b0d0a287433586811d820a02084ca2d074e078c0cd8a1d0212141e1d8825110190e0e05d89348337041c03d8ec1070614ec0cd8281924a141c14083830d5628a2283c383126629b453a80bb039a090c4d24383845208ac499419b8a760a0403d8be7193e0ec451182ab080a0e0c0cd893314be02ec1c987e6833711e43f487e5033511e612180bb1e0e2f1c36043838a76424c53142818baa173c53a41e3874e0e0c51681e3143a041c24d8a1700f60a04340866b142a286c2e68923045e1aaa140ca171872248a0f1c383145a1a14085892300f6126c50b8047193a0a040ae81e31ae2129c54243a7874e042c4cf8383145a287438d8a0904820304209850712623d244938479125206b44998fc106fa28444954507943a090420982290a0e06b41dc88311e921a0451786ad1eba0ebc7758a430afa28ca418c5eb0826243c538866b1ca628ec023857d1c9e418452943b981820ee2283c5070cfa214a283c507106229b47a48a3c906328a41e48f49108220fc79e4507818208a412089350b3215f478386c10d862cdc38e8f731c86025404e83d307ba20c42748313106a141c536884d109629c42a388ea906b292c84a8fc0906318fc30b8a2e8e3728742098555106206b441a89230e36283404b905d1416286c3358e52906b104c0d68a1d106a19ac060850d039a2efc8038a66906b08ac06081cd177e30843918fdb126d20c60e6899d106a20c450b867d0a8926961378f471e0d26760608241124a08a449a826f0e3e2cdc7888f7300fa28ac7e0899d20ee1544511499d94820de452c4935808e08a43e4d04d01a51ba60e68243057e1f222edc22d0176090c82c450d8b9e08ac0e68f011cea2efa1d3ca2d0706249403d82c10936011c28689ad133a02ec7ea8ff10b9e1abc2ed868117ce2fbc5f683a71349143624d8a190dd2143450b8d4d04522912286ca1900f610ac24d89b1126a14346b884a7145126c603d849b136229165b58a1c9433126c03d86850d0219ac50e8935136316645428097142d166605b8f110452166249aca75143624dc84b8a70870728b41c19003145d0e0e1c18a2c865f0aac1aa8529065e3fd2355c047094e0dbc3558f008707249450c8a1d126a0e0c374849b1361286634290688dd301ec160868119fe011c64e81d91fc640943744383926a28647a4868113460e0c522900f14be28f4525836305223fe2522c413035a11e45104383926a042c50e8a1913463d24209838306fa29140d68a20948b28f45258f9d14a9268e34089a2943328644d1810b143a26c449a4a19926a042c50e867d136328a451589ab839a41724d1c3c91eb524d650c892d820e267a487ca6d035a292218bc3f3062e401242ac5bf2029214e3408a6c9087177416a48078bba422216cc5cd045e0b647f747e78eca3b623f1c6d5196116663608f068b27030442182108a9f19bc40344eb84863c4411487c885ab0f243439088841b0d7410642bf99961d3c294835d17550abe0df8d38841b091407ac529066601f407a419ba1022e8a03dca1f05aa26ac0cd87cf12520f1c50e8cdb17ae24ac0e6807b126a3d0449b86711266268c7b189230456173c86c892c80f7073421383490fc61f9c494841309363c0c4998937035a1734294890f148a1f5c3ec87470e061d5479f91210f7615bc5e4807500f60e8c15784a509d62e8c15f80c5047e248c1158fb104221664106419b93561f3c1e382d508262f5c213819b09363c0c5108a23143a0d240e6859310aa214c53a81ad045e26c481c8a1b01ba03ac711854f18dd26be0d581a9057d164e4d785930b9a175452649af816e01f4122833301ed164e2c9871f0a52073452287d90eaa) (ReplayFast.packedGroup 6 0x152a09cce350dae3a4c34d400183d204e40008bf3025205340ad8c1f17ee303c0008bf3076a0edc1d481f903e630a43038c0d044617bc1008a16827310b40008bf3025200045f981f903fe00045f983e907660ea4614814b02b22fdc6078c1f08ba17bc09c87ab1d2e0bb418c81a08273307c2428b7f004e00045f98c19059612b43c48ea9027208040f98c0c83ff00040ab8bf28343304c3208435184500060008c0e823f06a41a3400197aa00046048c1304d2047c074818f05250006000827717a90006609800117ee06841cb81ff027607c20ffcc1704c60ed41db8c0d044207fc53c442d98122e6404f8b7e800300041008c0d072e07f40f84001885a1b5c75480011d2a04cc2458029184a06fc5db44358c4e28b2216c4650859000600086e50db210d4232c46b08ca306461182a70a3a2e6221ac0010dca1b64216ce35003a2e640f4c0e917a9000660b820303d23ae436b80011f0e04e460f842d1c6a008400c8c1905c22dfa000c001004e38d40938b7f08d6307c1708c1883d3305c10183b5076e04c4112839703e2303474a843503d109de13b8c2a8d1b1a943b946778bc23aba336c0471991106e22d848108363ff4255435380420d4a32ac10b2091139e1fb8cac84e3188c138406180c2139a295cb8f001901fe295807e838f1e7c0e3461383ba3ab20a4c4d702910bd61ae82f4877f0c141df45b5872a2e322a9c2450fed0cd63258f0d066911e60e68d4104de0f4c3938ed121ad0f3e72383cf028f051c112435388d61ccc08742d9839e3a8474a427f8aa23f3a0fac25d0aa2023c0e48fcf0caa2ef20ebca3d120103461d787c2801b03440fa82d903ae0d4c13f8685001909fe0fa82d903ae09fc1a985eb08f2042c347447985b2075c0fa80d106a61a34006435384fe22a40eb82d901a221ec1a986850d0622244488529066d0d4e0fa82d903ae09fc45488a106a61a344448fd3047e31dc41e435384fe113445481f510f6112444885530a5222842f58451088222042e485b31af109fe43d81f505b2075c33c866d0cee2224448835911423e4c440400d801a22220ebc86b05b2034407681f510f60054009809104fe22241ad81d7066e0914120851f1152217486586171cd509fe43580ed0fe608bc2be88730c262244106835d115219ac1388423109609fa16cc35305b203440fa887b111221ac0d687f310ee08bc729857d10e50d4e0fa80d10a660d4a16cc0d103ea11e416c861301a203b443d801500260244439807d00261fcc02588ea88f311e44444507878e204216cc2d903ea22240688479801a0d4e06880ed10f600540098a1a85b322440fa85eb1022042c1e388731a86444a068c1f50fe60d4c444881701ba041c583850710d608bc06886170efa228442e910b110103460fa87f30a0e21ac117881706a62224583860d020e0374208887b05120e5414588a9171a11e41d880b3018a10a442e8891048632cc29487d30fae0b6424f86c501a221ca23cc50710d607d445485cd072a205c20880dd06a622245c687f3045e2c1c306810710f6203407d823f00ea3f743eb874708f21a044488f01177221cc3e7887688f3205c06e83531112041c1ca8411171a07d43f9850710d608bc4548b070c1a203411f8fdd0fae1d1c2e685f30b5203ac3e985eb002a336c321887321e2129c23c4507902e0d4c444810701ba10441ca8bad0a0d14b63a987d7065d0d4e40b852d06a5153e2e780bb0ec914b64408e410eee1b140fa87f31c3e093442e4353902e220443587f310f607d41a9854f071e106416085b311421ddc3a38773199608bc3ef828316f622a458385cd0c1a17dc808864b0a5a14ac2da454f83ea0e3c20c87770e8e3ec4532885d0b9a03146f288a8871f0fd4440435390d61fcc117887306a607b43bb86c5008e0352140c9b1119107d614081f5102d0a061c78281113221ec374871b115221342a78890909b19c43f985dd00fa0d740e6854d0d6e02b4023885110e5212e144828d089a110419083230f7701c428b471b8e360a0444c887b0fe62244420884b10ee3e74439471b841a21ea374c6e910b903d61ae80f48dd3098414081f5113221ec06082410dd2097c38d88a11f820d243dd8841109621dc50888728f7722a443d844d089222442a9884c8e3722a4120840b072a188c5d987db0b362e3406b8f848dd30f2420585d920790cce1ae833283eb07d444488531131168611486e8871f2264140868b10d50a060fa888884ab0d341fb83a1082e41bc3dd423983da1b543b941f58472226443d825505021684450838f102e0f340fa886b048221742a788a883eb07d4454438f871e0d6c307881703ae44dc5dd82450ee61d3c43b882910e621747c4886a8b430a0400980150122104c43d828905161c6c1c483cb098e0bac01f838f102e19ec1ad88811c7a1dcc3bf85a10d7e147c05681cb146620f238dc28906b629bc40b807d1a2621dc440829110e50a0643d8281071f01f440b42818502104c1c68013002a024443d835b089a11244488d190cce154c68b852911510a06209838d00260054048887b06b609fe220844d0a2a21dc4508817112201f42788d1484ab226411c827f106a0954450827f071e0a04435438f90ee0fdc43d835b082e1dcc66588a904aa228413f867b05122204209838f10ba1c6c1e588730712))))) (q (q (q (ReplayFast.packedGroup 6 0x102406085cf05623faa2a7c2ab0a9d286e75d810701ba0ec47ab43af94360eba63ec259040131e676585c08867346c04a8ddc80a710cc02945ed85560d5c20280b700fa15f42e08feb0bda0ac2607c3fd181d31ae2788c3c9847308c4cb406382ea018a007c00f0026012a007c04b001e0044016809092c7258c34389648b770d742dd4c51956e2aa43308f33155525fe2a8901b067d1fde49081ad12fd154e64787f719c5014e55b855300a526d62028c6a80a7014c4da4c398b9e3dd2615c5b3159530a64ab827112252fce1068a22932703145f880e101f525e627889789237246c4c9472189e22fca136c4f104da1c846408bf292f3011c64c491b923606b44bc4c25940206b45ac4c2392fa06b448f4c1f8aea156a60cc04706ae325a60bc07d15b9304e77c8a88981f0ffc565416d8b660ff40b6462d87fa18b2606c1071f52109a5e5cbcb06892f265858363162d0b1e1638bc897a734fc51a4bc99bfa32e41658df494c70a2c1468a628f87143c3e144f5981a13d259ec4d3179124be22d8b3d09aa3ffa3cfc04719211e4e30b91248cbf0b041c8402f805e1e4a32ed02d0c7d0b362ec865f20e909f6127827c859311441468a3d0f3d0b1e1638df7059a32da163c2c7059232ea27acbd319d9040e12389cc8123446c5d1405da236040a02bc057181100e631184f4806b01740488035007112761da83e90cb90ebe1d683af093a24ba606cc0d18fe02546434c0d8132027c66e448387f6011c2414035806a024207cc0f90219001e7498006890312042458d928f3f0a2c3cf4c0981ca0fca1c3c051070e01aa603c4d51fc2044a4b5d161227d12ae24284ab0ede044a246c04d1f8a28fa0b9c55702e50a6e00f8e8d053504de4b5891480571234015813685b3121416c4a5594aa2bca4d7c9af068d25c606e81f492d725ac4b84c058bb20b522fcc5f912ad2fde5fb89ca949f293c4e44bf7959a06b45774bf5848e03d25f9c3ff1ca12dd60d68b748d631ac456a4bef939a2be41228ab08d63091455443878d620e1a5eec45b095114b6023873d0d8a14b23d4caad0f522aca0a3c5e7028d2f568c1827c8a4f091c293434f8a520d3a330c661155514b67f28eec87ab183c57e433586aa175429482ab07a90cbe253836f0b9a0cd429682ab065e1cf404c82d28bef173c11585f697a732a40498d089793122c09b8fc50a5d2f1e8528196976f185c60047338a521cca5d5c22b0d352ea628f902a974f0d54197c4a7065d2e6609f81c2972b08fc15f4b6b96d61b42197c5290ade1e8c3a78ccb065d2e4605d90068837155c20d4593848e164a5c7c50b1f9528fe24585308a7f156c5d345398b8a457a29ac28b147d034633580d0824f006409341e98ce207a2040c5390a6a14fc006845680ff020403f4b8d858230121a5c34b1f6517061ab85c0874f32146708099074d2dfe12b89b096d71d541de4b09812a322a56bc3bd1ea641e21dec2f3077928fe2208451147d1cb6145828d0f3d0806100872c94ef08a423cc24108f10ef61a58fd0837704841de81bb219929d676190a694e707340b7c24302dd29c61b78efa8f4b1d3c3d24a6f8cf63e52536c34d20a6448a533c5dd0c0d298e1a0800c93d713c44f54a5f9d46145a24bc3f1092d296680c81fa94af09144e74a5584862a0a51fc3bd051a28fc00646b583963e9a263c4c707961ad24ebcec513ad1e1e3068ee6828b095c11281450f0d275e5e289d6949f270c14889c487a308a41e84a4586de3f7a521c3751f3510be0e8842e8a973e842b8416d82da0e720a1c14302c112fe288917487870dd47bc427f845235ac63741df83be12fa080c25d020200342a5410184ba09fc04783c3020123ae33188eb0cc91f0e3e184ff1e292906008804b1cc128f62a8800d1d9128d6769907494673bb455f40cb9dda0dbc065477d80160fc43be4a1b827e3b4a50bc5c3176127ae1b2856c81c303840458016897f141425f85948707090c1c149b18276075439f87b3096612fc0f7845702ee070a35ec6bd0155269e1ab8b1c92473d2c05346a9a1961aa4475c6170d310d3e1a7912091430dbc296873d008e3cda110c5e1044121ee6bb818b19d1214e42589ea909b3b4402d484b8b9a0da4278860f07fe269a389ccef19be027467c46018bb2180438948118ce6248a406c2511cf10cd629483348d0b1a145c2421b8436435a405c3ed06451f7e0e987de8fef027c69747df8cfe42aa21bc4371f611e7e1a3800c8e670d6456b45018a0205dc0c9471b8bb219921e8c24304d60f4470b46e9996608a40b780bb0fae1f6c3628ed11cf6034a1e8c3d11f7d1a6e71c8e3b1c25086e0e68bdc843307347a2416f996608a40b7403b8432086c01d43d5a08a0f54823461d82163cc21afc35f03d9182e006840d161117be2e790e883870ef40e1455b85160a3419f800c8427084c4e543bd8a8600341de42bb87da0aec7b0454ba102030a068c0d1193d14761ba842a895b0dc44058e3888d70dc45d48e3888cb0dc42b8445d98820fc489244358a2628d2216c42708560f2434843b780b602dc7dd43a98d8a387a18ccf6f139d09de06282572105088e88d9041002d080630e861f1d923c6a0ffc60b0c5107a62ec83c9176211bc30441a1839a28a20acc4630ab6134c18584f6829b046c1cb839509be3d3a0a5c397072a) (q (ReplayFast.packedGroup 6 0x6ec0dc81030caa078433c81e3045a173c0f989db140107ce79c8afe83c7195408584130f9e2f5c61289d1035a2d7c5fa8b52837725640dcc10303721a2c0f086790376078c0f989cf01763bc43eb86c51dda2b0a0f9c68b15f9078e0dd81030372078c11685cf0caa442c79c89d513e506ee08181b903c219e40dd86550d16042c5eb81f315fa175430781d304f208fc83987d90eaa082c4f289ff13da0ffc278834f0a0e02543a6420b982e2eea0f9c10302162f5c0dc81bb0caa08b40f1910b1e722b2c42989f283c706e4116810303c219e40dd841322162b2c0d689f883c3042c4c441bb821601c462083ef01ae1f3c32a868b131219e40dd83d515fa1dec4ec89ff066a27b41ba8f0a8377042c03880bb045a06ec0e982790aa608fc01f8a4720e506ee085822d0b9e1f3c4c486791882035c32a81bb143244020ddca030d5627720dcc1030372057c32a868b0216104c3fb891b037624744bd8ef10faa1f647348755131607844c18bd7178a04da0f0c07d069d06ee0dc8103082625340d689128373040c0af868b12ae042c34586550f9e06e462080d703a609e411f86e30ef624620dcc9751332265425385cf131e0ff42d98f2282bf042c82b410384a6040c54481031506040c0f983f902be24e461d87770d8a06e4344890f047e082c2e583a519a206ec77689b683773ba468d41b9927226cc5428c3b0eea320430783f90bd609840dc8a7d09e21c8431482370b521c44689870b04663b1477486ca837301c40e08c7701d605e611f893082bf040c1598a8a8207040c578825303e6057c487868903c22e7426481290b7a06ec09081610b1e06e409f84fb0e5a29d20afc1f302be040c15981e30c1e0ea4607817913f627c44f084f1042641cc3ea8e69190218a42d481290a6e175c4eb417984c2091c607860f0baa02ec7258f111776221c4418aed159a05e457143a983c6057c08189cb0c1e02ec7888bbb0d8201d403e8ad91cb628ca0f1c10305662bca0bcc7450f8e0f7406c80db00f20da427883a90e41057e4a9810384a6040c2f489d0820717a40f986a304a6183c2ea83f90806244c05d81e3041630ec3b987750eee1dfc6658c810e7a1b1435f864b020627241b88a4d0726271c3b2815f138a13c48438629138616a46898ec482bf074c28f860f05f2423c0bc89c302be011c2af8a448d47094c2f482b313a5078e0f1890e8bd30acc2f486a30ed62bfa351c5e9056607cc1fc876b08322bac3ba8e690252296435181f717391a8e1fc876b15d6074c3518ad5210e2b1c26688f9007e346a2f4c95901da0acc2f446a387f2037c620827901ae08fc3bd8f850d4e2cdc3b9841706e22dba1d4c30d046e0a6435142b3902207ca10fc21f1612026404f8cde83e707cc57781f3150607cc57882b303e63b32159c95303e707cc129c1d31e5907ce12981f31a81094e0f98253020a2034347898884a7094c15985330752372c4de43a99bea42f461d42b383e6094c15989890d1e078413c823f07522a945fc89bc875308fc7e98a8a85672f5411f83a90d9e1ddc61d84191c820f4c7b289f684a724e40f982530566349c5ea42b3847e3f4c4ad42538566247a0f9c1f3020a357a0f9cd73174224746af8c6708321ddc36281290eea39a44fa8a59137603a4129812903ba07cc8674ba19ae6319c20c89570eea39a46af81c11742319c573812914b203a40f88b8108ed35ce6af85331ae626f448f8df593ee35e685e8e409ae7357c2998c3b0eee1d1c3628d731af2372e85789b89af33d647c88fd49ae7357c29990af123107fe27881ff227d34be2af8d2e9ae312dc73f4d6f85160a241724d6b9fba0ea43eb448989121d9a6afc25318ed2f565ea82789ab70fdc8754d4987ee0fd456549e391f6278a6a0cae715fa0fd468c4d3983f2065a695c9571a4f14cc48949db8d56276a283c10b0f9e141c5eb89e50cf227b47a08a0493ab1aac4ea4d1786ce345a3fbc7f713310ac603e82b085670acc4cb4a99937e06b454c4c9b9922326c3138c988d9702dc36584189a3702dc75b84188a5b14b43bb4d1988321dcc4e78f11150d08260cb8193025e082268bc37113c534567b68418946f16a43138fd90c0d049656f8125158907ce0f881f30b4a177c51b818e973f07845cf4d138bae04a429b4d07847e3bd2164c4410591341608e811714b1184642a85130a02065c0c9812f0c212c861ad8b2099ff047408b81fa99f31a0c7c64ce38aae372a670c11d0886045c22985c903f5337601f84ac978f3a645e34cb18a6a135c5bf422183de08820afc12900ea02ac0568065007e10bc0d7815e82cb0fec0b246e984861ba261cc22d187105ce22d81728a6b115429a43cf89ae0f3a0ddc1d90375071e39681c6995b0c146af4a6d87ee29b264ec08f001a420264bc51308ed323e03a873315b92a86094856f0ada127c27481691542065a5cec689214d0ab62e282ac875f19bc2ec8c8b09923afc2e2907b173a196c1d74c7d98fa1ebc00645a78b7a169a645c66f214d0f861c983fd07c126b612d89ac839309742a8808f0391321e0d6895683b7011c0ed47af8aa241423bec1070ef9153e677854f1bb1180e7cf87af0c0516563d790a50b29320e12f8e0c96132c24641454f86163712202c4050a9d13e602384f8990b011c1b18f7e8bf317e448942b18556) (ReplayFast.packedGroup 6 0x2dc4d2826f143e1c7c1bc82118a9a288a105ca27107a20e41058e9d1455082e49281f3143a289c058822f1442394c3d78a1f0afa288a0f9ca270cf2042c2158a2500f62eb434589251456267c05b81ad04fa2884504861d06ea08b42e78a29136a288a0f1c4c3219907761148f3883a7180c6f141c78b52189c2a541c1a25202ec11483d10422034c11e812b009906ee12280b7186a4172081c1cb020604120dccb6d1bb638bc2b48e2a829305246e38dd10ab2374a0a4c1490ac615746eb414999c63722082cb890ac2159c71641038abe15a471440ef84963bd2071c19f033a1cb206fc60f0d4102ce3218ee3031603aa001c003016619fc3ef85c3025206e2059c00301de1a14081810501662bbc05989cf000603bc0818f2b12ae037c6a481ba8167000c07781d3049602cc26b8bf711120522059c0ef0496040c0018b8503a626a4130853310aa070471c87770d8a3ee401f891301c603a40668477016618d430583ce8383135c4f18825029301c430840ef820604140778149136503be081810b01dd06e677b853681df040c0a480ef020a273a077c103020a06e40778149000607044e58a6b139a3cd43418509047e190c3da8f8a8383000c11681d30c4627f4415882d227a27745358a030d06142483e86431bda36cc1f6861b0c3216a45c7837b09623fa44f489ef1bd6026420d8a6c8373040c0a481051225052608181490372042c54141b98292040c0018b9703a606e40858aee8373040c085800312a608b40d685cf018206e438485930e8e1b147b341b996ae01c464b414981da040c00185330292250c0e08a9507ee2e5c68c8aa28293040c076853300062e5c57e876b1a55040e0018f27000606e4001814904a6074c0818bf68293052412989cf000633e40a48b9703a6413c12982790206077468b823f082609844f18d490b9a33344d98913045a071a0eecd17137e27a450283f7082e42f449041c79a5e17ba0a4c0031e4e413c00181b9038e052457741c7829203bc7844149800605240dcc1d3132105260a48a83000633e40a48a8506e207b43b98ccb037224e42e68a1918c106e60a480ef1515052600180ef19f209840a488fb15da437c5ad80710a2631045f58641211a3bfc5b74149800605240d681d302062b320a4c0ef06e2437c0f687770d8a387c4ad410380e2144c5f58d390c8103be5cb8002806b3a0460e40038006040c085904e8007040c01a8149049a000c125890f139d000e08181b903ba092c82780ef0006071c220839508a2113414685150c42302423b41c78bba057c05e8175085d02f626b80bc81df06e403881030496074c2ee80ef051a0a24006832306e6071a077c0710a0203ba0eec81103730524081824d139e00d608180350bba092c0dc81c794ba3ee20dcc103006a05e6266873e82bf135c105406380da018a077c4d702761ecc0f78ee0806b00d40a48aee806b0524081803501de2bec0af8ad315d21cfc84384cd1589057e08181c1209d03be4ac80358292040c0fe826107f206e420c87751902078c1128409037202dc1fc84190eee1dcc66581e30206092c0af81d3183607740f98ae50726071c1268179159e0d9c447888b166e000c13084f309da03bc07880db0df6189c2d787850069071e2e98489202d00d644884d70bba1bbc37b832d038e13bc1c68adb18a636843c7803507962b020e3c1cf1a1103be1b383f90c1e092c0e984190ee6332c3ba840900ea071c28f864f01de0f841838bae83e706e40f1810302be07740bc85dd029207ca05ec809017907ce1fc84190eea32040fe8261042607cc390421387f210641258775190207f41308213044b39440f9c23703e61c42109c87709ae13a423b820b9d3e160a0f1c1030496057c0e98c1b037207740bc814903fa09840f141f38e1608cc6bd41e387f210643ba871d15aa2be41b384f103c60f7c61383b70126346a0f1c3f908321dd4640862f0c5208dc388870d1d161c2c38b86fd049208cc0948d80837307740af81030bba0fe4204814903fa09840e9824b209e306c26b80df229244dc3b987750ef22cdc3a78ccb19023cfc4ad860f12a225543f9894d05ea13c4390894f0c5208dc388870b09de071c11a81e30a3e0ce4178864f1a1e03bc1f0417983e605e40dc41f381be31020f1cc890a3e28dc1d6902083bb20440afc10302be0fe40ddc4190eee1b1405b8fa31f7106e60e08c7682bf255c0a4c14915e20524081824d02be14cc4e84149829217ac081824d03722fda0a4c1bb00e217ac0818ce103a6092c5c285010d1e142c4ce81970292064a0ddc5eb0376040c5cf824f0bca01c423b8e9f0a22012c30984cf03ba125485f41bb8206093c03881d30a02428400684d7037505260ba812f101205247e485e1044906ee09487b31ed621120dcc15f18761dd4734853307f2040c1268f291391057e827810384a6040c0dc868b150e06e45448103037206ec0f18655150a057c0f9875b150107ce4df8a93016e3bb43618e6918e22a7a0f1c1030caa06e4542815f0216104c3e78a990eb607ca0ddc1b9128a040c0dc868b1286040c0dc84130376078a0f9cacb035a26e20f1c91103c306b449e41bb820606e40dd807103a609d4307810b0f9e19545428bfb0fd624ec00b832f213624fa0ddc1030372057c4a341b984a606e4081868b15f6))) (q (q (ReplayFast.packedGroup 6 0x127c42f8129212104d61e58135119a23c447e83f50d3a1ddc362804718de346c542900b104904d61e58025043a003414581cd046a0434124813511960dc472087791e7e09340388e6f09d229442b6424d88aa2f6c64e8a62826b0f2c10e8235021a004c02583b1004a011c1b7824d17b6334c2fe8134849b11541448071086a2c1c64e800d051a1134228828b068e312c32d862084970dbc02381cd001a0a341458e41095a1de403a8f3f0a7a0d1a124c00d051a0a2c46488ef008e0dbc71c84ad0efe1de403a86bf1e7e0d1c5318e4d0a3e0e44032856d09d239ba11ac0130796012c11a82379a3e21ca11ac025079617fc119c12903a23a9a112c60f02dd08760018024842307fc006844d0882298c2ad8fc10a8606dc0d585150327064c01241ff801a0a24146906c834301c401241959a92105a0b2c5430ab504b618e842481df0654012407b886e30ea012c925004a287407781650af228a4126899f00f63cac5168c3b0ee617940968371145619cc38c8210825b01ec0778025143a059412785331de900960d081ff00f6330c0778025145e096409641ff81de009411f81a1145e07fc3bb86c5025b379405b83c1076204ec0128a2f0bca20f441c821d03de04b41178a2b0a72130451e84b7205504b609d883d107200945178f0701a6287c01f812d098228f425c902a8343267c0d080ee83ff01ec7208a2481df03bc50e8a0903fe0894120899e844b03bc50481ff143a267c11480bb00f6330c36680d304de084e04c80a508d1082e76f8e4083ff03740b281f5001a09740778a1d141208a405d807b03fe28b41fc8c3b0eea1ddc41c8e690d8a16ac0698a1f007e082c51585d9079613347628a250a7216a42de8399147a0a3c3328bdf1da5082e03d8771144907fe7a1807b145207ce76f8e3883c71b146374165804a28ba077c025145e03bc03d8a09144a39043b88777106628b2077c5b114560094517867317c102e6743824504d500960128a2480ff0db42968c46808b1ba444990fc804b00940f180ef143a01ec4cf80dd124a070481b8a08804b03bc50e807b07ea1f8c28f84190ee61a9403a872d03e620e405c84bb017203bc50e824500f60fd420c8773199607fc32685d10ba60e8436480d901b620ec41b86a500ea1ddc39e8775190239a43f1851f145a24940228165144601fc2db8399004a18a20b2c07b05ba17d450f90871441011603d83f501de287420c8773199609140ff839f105e28240f987770d8a01140b28a1e817328a403d80ef143a1f8c290824507ea10643b98ccb03fe19342e885d30d92036406d883b106e1ddc36287751cd21a94492801b9a3602e437d801b073507fe03d80ef143a09142188924804b134c2318285029e01fc3b480250f3614c42ac855702160b4c69841f380f603bc50e8a2b1b9a24920f1c92503c601ec0778a1d141207061fa84190eee1b143b98ccb1e3e090c2ea81c10ca1078e03d80ef082604340d0c0dd107a20e413b416580f6213c37d40ef84c20a4c077410b87ea07fa084c1c70c5103be077807b07ea282477a8251105e267a03dca27021201ec50e810b02ca28941098d070dc50596513807b143a1a2c515407b841628ac4928a27042607cc11281e302ca068403d80470692089412281090c1e05bc01a807d1412289403d82c10792042431185dd0a72288c51483750a3628841518fa482cb078c513842302c9078e11a8a270212084c30781f303c607340b78a0883c70424307822504662a14114859302de2eec2cc8131039601d451d81e31cb613345034235846a289c10981f3044a28a211ac1f3042608345118235144e08dc50f824794e2426c0254237846a07cc10981cd048a08dc60e86d10d76288450f8363213108de513821303e6089408486230a3608d403a8077046e147c292834303fa04ec5108a1f1d120d8c2788da916f2366a11bc1cd049108d60f98213144e0424122860f046a08dc12342498daa1e8c3798a20848f0ad41e48ec7099a138c17242379cb6423c03a851f07ca307211ac1f317e6084a0b2c1f3144e084c11283c90212183c212816506f22144119c23314a631245424233841a07340b78a0e82cb289c1e4842503e6084c11281090c1e188c0b282330b322a141068a0f06ea146c11b8a2509e20efa119ca3b14e6282a0b2ca27079210941198375143e289c02385dd079210941a486090c0a127c2d48a2502ca2882119c21303e6289c1e482250bba288c1068c79147508961e486871cae21047e1837d1e1e201c12280ed044a4274494892b1422249a112c225141a283c7ce8a0a844b042430782291e2205bc5dd86c1039601d411280e9043d089601f80d483e7289c4968a27041601ec160899f001e08941198235124a289c72b8c9f02120374075807b042607cc311840b008e2df418b843d1452297c0e68c9b070617ec0fc9091141108de5248a73141908d61058a2a846701ec20e83c91a3e24ca112c427079228aa109c1f3145d082e0f98a2f124a08bc5138109144a29a47bb823f0486267c71f8a0883e724945138109041628940f98d691439082e513820b0ce228aa105ca271436267c10581f3124a10245138109042628245158a25016216cc7f48a21058a394c50f4213841624940f98a1d144e176450482410452084c0e682d51451084e47683490bb2) (ReplayFast.packedGroup 6 0x30ac470411f803e0024001821d08820a2422688e5023e145434c8907039a05940bcc1d1004905960bc854e823f000c00f88e50fc223dc004890b01a200341448283051a0054009853506f6150c41388d50ab63f9c27382910b5a359c6b285870b16358c7558d6081ff034443984e7110101c64b589ea80a316cc410401f949611342208003023e145c274830500120a3403882351e16007c02880ff1209014622880090882000c2e48449099e087434c8e3119fa22441448e2108be129c455829b06a607340288d851bba05ec6d6401f869211042248009099e0874001869901a20e3c14480c901fe038c1408e071c3a33ec00f8417174a1de479f856b0a3e0e1c3968dab0366385413289a1117d03fe0688009043a23d445d88d104962002068c0d101fe047e3f4802481ff0024001821d116a03fc47e81cd11fe075c22884410b921a646ee80d1089a112428b818b02fe08d473e8b871c6103fe52580d181a214d446c800911fe000c0eb8901043a114422085c9089a23f428a86991db9038e00184a7050103260018009142a2412047cd6108463872040c08f0019000e00680030102023e1be816481030204454821d10d6032400488991122073482e87f2800708740018081001a023c06880e306e20d242ad851f0a8622dc41289090fc623c2071c08f0006034404080c9115208744358881032a1f8c3b9851f023e1a92064c003102d023e0648024800700940648003020e038c006828d0516023c4d740e380060094006810701ba2c1c146828b011e0d1c07f8ba3036a0ec464f863502520642001c0e3004a000c04080090a6a1a5c4358891039a07440bcc0e91a75038e012842f160e0094040813502f2038c31b850900060034144828d0516110459d8183011e0d1c531821f03620e44171886b035222440e68dc519de35fc6868d8d1baa119c8b28029090a44aa0d4c43319f9038e32181f901de038c0cb41798006002429a8696826b037408380ea8103185c006840d072a0a341f980d716f602045cb8025026a03240684135902e003422a85510592156c8658075069207b43b98b3701e204d4060885e826b390c42e40f99be20092068c009104623fa040c617001a1034146844d072a115422086ad0cd618fc04085190aa20b240688f8f181206cc2174081801a114422a828b088228f4521400980120204444400980123c940064081801214d400481a9043a020445587f3008e05e41fc8d1b10310206040821d0826004c00481a900961fcc09a80f90a6a043468f881c81f31fcc0bc8081187604d43bf86bf001206a410e8535001a0a341458c2f00ea104c009804b0512043440e804706da292c77e80a7192a207c2c3830b193102060bc821d01020fe400481a90fe60034146828b11ae230c023836d226e1dcc3bf8b370d7e03e46178075114614d441686cb04ce307207cc21d010200240d488d70fe6104c009804b03ce347a040c413002600240d4804b0fe608742288455088219bc040872d18f603e411b417982f2104c00481d3002606a402587f3001a0a2410887350cf6205433688d68423004c00481a900961fcc10e845108aa110448688d50cde020468f872d01f231ea0e9c00d05120a2c7de8dc1121905e600980090352012c006828902f23ef41bb88d5126a156c41f836d1d4905e6004817914de23920bcc1790012074c29a882083a71fcc2098013001206a4025821d0512074c0238291192a079e29a810c83a700240d48a6f11a906a60068289098d05e63f9821d10d604d61228c4308621f6c327851f0ab61cb41a480750d1a07b208fc0750e59032628987e880131fcc0068013026a032409a800d081a002406e8ec10b69002610e886b001204d40bc8025001a0f24206828d089a11441ca811f1f82109c10886211811047e0e68289001a1c94226844106920dd40d4867d084614540e981e71932047c12288e709e224320f3c047126a23140e88c6a823f0034146828b191a00d46498075023d074e00a8013103a207c4bc8826835307340d4881d008e074465741a9839a02dc0d4872d00ea074c35c88d7048a079a0e9c2290466091401a80471f7221820d4c1cd0a3e06a446b86d50d6e1e8c0e88aa08353147c0e6804703a608a41198245195e06a466242339f72218a0e9c1cd20fe22a2064c5d90f1a19c43f281070f5e0322004c13502f2087445b80250512003439288cd008e074c108800900e20d8c46e41d383a223c4006837511ba0a2439288cd008e0a445c68cb71956108c13481d282f30f24006801300960de42668d6e826b224401288891c721de479f817909d2093409a8465046a127c119424d839a09220bcc88908a2220471c87751cd20fd4012821d0fd204d40e688af0252421c52c88ab02f207c2124c21d10d504d644488811c721dfc35f83f506e20924126851f1a2a116c09a80af015a01d40278a6307220b04127829b175d04d6444837111020fd4126851f1a2a127c1248e390efe1afc09a8289007e011c6f08be5118a298c03a80ab049f0c2c5d7424d911204d4144855b0e5a0e4403a84ad007e13346f04249911238e43bc8f3f06e20a24232856d093e147c2ad872d17ca01d466e4235801a0a24146807121e504d600983cb0096009410e8135116e22d445988ab07ea1a7402387770e7a1b140668a450176)) (q (ReplayFast.packedGroup 6 0xdf4870808b12c6012c0238cc68113041c72b81350112188c05481db0dc608fc67081fe83b702240548c710eb20e4c44b840303b62c6c58086750d5a1df4588895d080a2a320edc897026a0224054810703b60b4c148806d062a23041118b26862b225c20182a1020e19d4356842f001e3322169cb0f0d5a2c0a0edc0a9026a019444b834b154d02a609a8107116201b416440898112076c2e68b2b026a019444b80dd020e100c340842917ce0ec4204896115962c745828ba301fa011c15582f300ea08fc19880d106721d4c3ab87550c1a1cf435f87d905a602a4329849f0d69076e2018b2b00be2cb2044c13500ca225c2018089062a0d0c5998b190d5a0fec1488b2503b6259a1a1c13500ca041c2018be700be25a4593848316350c56586805f161d022644b8aa70b9a022409a8065112e100c3408343163222f41fd8bc5052207fc11f8314811303740838c9f076203f411f813517460154215834900ca100c21988ad011110ce2e683fb178a0a4418a40898112005a217cb03008e257a20ecb9104dd106e223843b03b22e6220bc58901dd100e09484028813269c582440383420c5c0ea819686872c641b18b0c842f0d8c14882170e550c06201837d0a860d1415e83430602046c00b4403811a003201bc055006e005a159c48f05650f965598aaf0a662702123c2c106ea091a13dc5bb0d6e2cdc3a7827a87c3103c2709074879f043c00386d687830d9c1b48aec877f2c841dbc37106ba2c7a0a4c67b100d041611a80fa82070524081856502090ebe375884885771f5c38182ba875b03741b743a983420b541e140ff8b9a1efa012c0ff0049018e0318024816702cc012415f82be00921cfcbc700490e6e658802485170a2c01243958f2600921c7c49700490e1e217802485030a04012437b8f4200921bbc87b004909f613e802484f309e401241df83be00921b7cc4100490d8622e8024849b09340124353a03a0092119c2330049089e113802484230844012435188fa009219cc47300490cd67dc8024865f1cfc01241e783ce0092196d1050049060e0c18024863b13fc012418d831a00920c4c189004906060c08024830f061c012417b82f600920bfc17f004905f60be802482ef05dc012417582ea0092036c06d004904a6094802483ab075401243178a1600920cbc19700490c262888024860f143c01242f58a0a0092097c12f0049063e0c7802485bb226c01242d58a260092104c2090049015e1cb844b0c32015a164cc9d01210b1638082bb8486449a13ac2750c0d001e7548006856713940b240bd8c1e2bc2001c0030179057e001815e8413000c10442a3800613ba14dc00309f902160018084828b000c0a2429380060eba146c00313250a2e0018b7e8513000c5e9428780062022048c00301210176001805c8507000c51a4281800612fa13ec0030f85038600180e084f3000c4d8427780060aea111c003044509d60018eda84a7000c13b42518006420a100c0030401093e0018676849b000c29d424b800612d2124c0030a8908de0018750846b000c88d423380063b82113c003114d087e0018bfc8433000c7da4211800612f2107c0030cd107fe0018b6283cf000c10741d780063f220e9c0030c610746001862a8187000c06141c980060a1a0d8c0030a8d06a60018f60832b000c761419180063c520c5c0031cd9060e0018e4682cb000c22b40178006005a08fcfaf0e0e30e2080c3fd14b503fe00184af0a75038e07f80e306a20d6c5aa40ff86ba0da41b88b4c81c72d941b38b4e81a3142401240c9a2060092047c2191c71020645288590bca046408e825b018a089a039c2450486204c77c885880a309d4012401f8322009200acbfb0049004e0838100801b000c08d8a608013000c3218d3f07921242001c00d003e00540098b930096110422480730012133c00180510192023c068804701023354071890a81a30054006801f1726000c004828111a10206028808f00e603241b780470101023e00180090ffa2002040c051001a007c00a80131726012c0398003089a11046698cc106ea189c28a8cd680a3003400f801500262e4c0258441089201cc00484cf0492114400185c9051238c466c8e21059623340e6802503a2377200ac01f001a0054028837d183d014600a8441000611340288514802b007c004852b00e6020400a8d428103007c2958441001a281c439801f0a5601cc001800910ee0a24040890b11ee241c253829106c2023c70c40818012224444c8705110101ce040801e80a3007c001844d088214ac3dd81fe802b1104001844d0a2a007c0068289051a005439283791caa281c2ad81ab036e064c0ad8072803f000c004800d051a0874068801f00a222fc45d88b3115e16cc27388ab06f6000c10e8051117e002445d88b30b66007c45784510882172422685150d323b7445b405181a2047c0b2853501fe060c5c180508307002444c40ff81a2007c08f81650a6a03fc00488e11706207a07fc00d051a0dec07f4165823e007c068838f0012000c10e8451088217240068289089a145434c8165120a23c406488dd170638847198309082e20943bb81c90e8e24243f387fe82cb002410e80030d32110422885c902f205940e68ddc82cb05e4004821d00061a64220801f089a145408f816509e207346ec41658012) (ReplayFast.packedGroup 6 0x41d2070c0b7048a1f22060c61f07c102fe67f8274801319f400440a986ae0ac2044c4b7028500de08c803680c7046c159405f810e018a024c11d0b3e059201dc21d071d00ce08c8286804b2dac60e401180760124787805f138600ec024805f1226009419c80491e1e100c01280890076017c068861b07da0fa462780470816190c5278cc91ace012c0088033005a02a420f87990bce08da054ce1b06820d5c1b189de8113012402f803b004a26cc02380bb0452034c360878706710096024803b00be00944e8403b804a0124787805f0806104c01d8089184602a45a48b5d06c63e745b4837d03b238046e782691bd102a60d68ad2811300ec044802500923c3c2018f251086251454d8a911f3a2a5a01dca6f015200ec0248f0f0806034432185a90b3a2b745688f9d158502a6024830106fa0ce40ea81df0192045c13b408b958606b455c403b81120124787805f0806104c045803b06fa3c94627894d035a0d8c667898a8117100c2098137134624ea01dc08b00923c3c2018413189e00ec618898a8077100c024803b08e2253201dc4130806012404480a9048a253421283491e1e15542058413035a0fec148898318d238341558c2d05e6085401d87390e8a0c3405f8d9917ba0b3a054c1e11285022e044824500923c3c02f864504c2100c1e48149127a313c4a08291190502260458a6f01820224384874700923c3c02f8403082602a409b82ab12ae06b41158c210bee25dc0e5849f142502a62cc83b91585022e01280491e1e017c20184130116308c2cc8b39035a2d22045c0c1011200940248f0f1e4a1324045897305562612045c7090d8a030411480d30152164a044c08907b20f5c2934089880e17543b38708804b012478780890792132415690a70b7a290401282268113012478780e10112100c04583a115ce06ec01f8047066a439a0ddcad105220d8c1688c5f0e75022e0dd824500923c3c07080891f5a1f643ed875500923c3c20181d5011625ec4c5882906c60a440e189828117166c1228049080e02dc60e8f6500ea0f64045873705562b720e1c37d0b2a386a0ddc04900be273c070c403082603840d68b350fae1f6c362859b03762532070c04900be188c322826108062714409891305a608fc13c8052815304c401f816680e7075409d841b03860934097801e8093003c07086810d0e01cc18a833112ae2bec0ea804906022b7403e9009183a0e840544049912a04a400f82a10b0201b4024801686631a1c34080e100e6273c18ac413035a244c169c22f082606b44e88f77139101ce169823f00e609e2169c6870d020384322826100a6104c16981ad122626cc4e8860f1ad50b4e322826104be014c57d89cf0c1e255c5438bbb045205bc04e8c44841309340ea82088543105c0c740e1801e100c56586810d0e03844f289e7122e08bc3248f7681c3100c565868101c22b4c534894c81c3100c3438ad081170df42a1902e8113003c0448ac31e4a0f244e1860f011625b403e8bbb100e24ea054ce491f59022e40381dd14f502263438ac2801f022c0838e57112e003c46780e10591003e054808b00be19d410e8089112e041c0ed88c7001d076e563816d8dc605b413190ec8153022c02f8681020e225c469800f801e3274150408b8116017c340821d0112041c72b88970806003c0ed899716ba02a45b841db8cea1a0409a806508060a8403a81db15960b4c4c642a1826a041c606858b0b1a01b415041db80ca01d40ed88e310060b4e1b1831483b701d403281ff010a08fc0ed83fb06c62f1414883150aee266a0edc97d16a60d5c18a408b80be19d4340821d011204d40838e570806022c0ed80e119c2024403a806503fe021411f86e315aa0d8c1a58315130d076e045805f112e041c00781db020e395c201837d181a021465688de83b703840838e5708060b4c606807503b62d4460c897a85a7162c2c682a100ea076c46f8c9c854344ec04840e180da04d2045c13500da0a8409a8065020e395c44b840311e608d4048807501c2022a150c05f0cea0874044813500ca041c44b8403001e0a843cf822f008e035436386bb0d82332c56584f904ca324c7d78e5c854304d4083840315961fec4c781ff046a02442e6823f00ea3eb43ec875501c20ef44c0405f843a022409a8065020e327c21583b106922e8c03a82d300be0a844a88315808e08bc49142a1820e017c20188970542359c09486df1a41017e169821d01120c5406e8107193e0ec407e889708060cc402f8ab8866308fc3718e5e80bf03740838c9f076203f411f8ba3112e017c19888d319390cc606883390c8618342d486591fb9017e44b8403066225cc02f89748663100c44b810721c20cc41fd8c9f07622e8c03a822f126e2d2c06886430b5243e436d875907461e92198cb3f00be2d0218ac1070806225c00782a12222041c64f83b11746100c68f87f919390b4e2018135020e327c1d88ba300ea225c00790e100ca395c04582d3112e041c72b8ac285a7076c68f897a83b72f143ac874f077a260c054c0471719022e4c58b4515962b5c5b04089826a01940838e57112e022458580a901162cc2054c403162e2f9c4b28b2309062ca2045c1071cae022459481071cae100c0448b1707fe225c58588b9179204d40328555178a0a44150875f0e96398c0368b230122)))) (q (q (q (ReplayFast.packedGroup 6 0xe1c0cb814d005d06fe10e8199002204320dec199138641744a5419f8332067c08381a2833f06640cf819d034f004456041a5802225520cfc19f1295068e0a58ac2833f270c0cc89ab158506763228199059e2afa014c3b307ce31740148c3683330874553417d812a1bca0b6c66b072902fe05f838a8013170c004416583aa18ea0aec555157e201455d414b8bd6191455f82cf157e03740a5894b039a38e42ed877314f63e0462d807502b9052e0b28abf158221bc562894b0296090c0d88a7a829708bc43785cd0f6a17cc2d4828b01a219040a58a7a82cb2afc06f8abc82bb1ccc55d415b807e132409482cc82af090c11480bb058905565d9822901760aea0a8c1410375049e09389c281bf16cc06f4127824e2afc0a88abd0b662b1c06fcfd307f2037c131849882a3049c0a88e0f14f5054655f807b0b662af2093c127138608bc55d814902a2442c5a380110b422d0a0a8c1db1df22a3a0a4c1071ec629ec117910b1579049e4b789150b66041c0b68c7112ea39a47b187b71f6224ea053c165014d043e114814881df32dc1858c7e818301b406040e58342065a060c175031d017606e805c810701b404181751ccd00860108a82817f017c0838222813308fc0ff403b816e084c3658269192100c610e81a106de0d8416a900d007642347088696805b08746d8821d048a08fc4ad8afd045e14cc5cd82771a9900a60d3834080432a1c29989b2803b0bf46f7401989a6122c27b8f970a5d003610e8690800b00346dc80051a22025467a80e91aad00160028e09036e0014704801d0032382c2bf833b001a06840c9401d8042006610e800d1b7200147048dff014602740528cf51a2232f46ab8055037e37cc00c810722d606dc2a18551003e056c701829b17dd00660068db91bfe028c67a821d003207341b8836903422c4a00cc0051c1200346dc8dff013a34440df8ddf001a36e46ff8d57014633d4705809d1a22029465e821d000a382462b8c591be6099c00c857b1c0606f46ca820305b1006607284e105061e741e0833d162a0c8460482e105be0a7c32b86970d2a18cc05f400d800a382400c800d19ea024c65e8157000a0304704401983563442006c0051c12067c6d2800d1b2a061c6c181ab0dda3442006c005034a3822002c1290009001e02686e51d361ec2002c01d001a001c00f8019197a00b40d98df3005236542458d831cee37e408786d71d5200146ef4019805200646ca4029803a001c0d7801e8033001c0cb800d0032360a010c3491821001e6c18007197a003400e81a3033a36540778019809a00843724007800e057470140079b06118400e81230dae068c0ce8d95000e3692006c01d003232f4016800d02f2007a00cc0291b7200746c181a31b2a00640ce8da48033006400386d709a100a60528dfe80431b64093401d9a22054400e8cbd013236e200ec01d1b0605540108023006236548bb86e50db2043c6fc8273176a380a010c155005205446dc8d8305a2380c010804a82ab05446dc81551a2100a60a88db91a2200a40aac09d1bfd00a600e81511b72360c1a4802902aa00c47018461034239dc6fc810f0dc21dbc18f82c102f900a600e8d111b06365401491770dca1b641a4810f1bf20c6c16d817d98220e42010c2c105b6118418f8df90f1600847b84151833232f400e817d1b4a344438a86ef0dce05441698d10833300fc688801d1b0632f404d8dff02fa369438a86ef1d16049e0938e0304e6043c6fc401d9a2233d400e8093197900760cb815d01de065c0cc8d831c06118467a801d08fe3652169c4011b290b462c58e0a859f270c5618ac71b9a252a166c1d502d10ace0ea911485630d3412a90ea83df06540f781fa855b110c227851504e904263d187c702110aae3e487d104dd0a8e6c58d8d0846348a150c7ab0f9e3a5a14dc5630ad236e2144c4d509550a1e7e38ab485070efc1db8aec84a306443324235846a094213bc1d50d2d07e60fc80ee84eb045c08d801e84a70af437f838a84970a8c7b4801684930f2477941e9807e0cd20e9c66f18f50746151853e83630374129414b8c1a1ba2096c367015e1aec3bc805a823b0c6455940c1833e03ba031c67100c62ec412480c1032a19c41e48d708183187c16640639762092403185bd0b8a28f2031c12d00c6007c0cb8671079210942ec86630366068408e83ed0492301433885d9079207a4304824b0506124c37840638ce20f242ec8609176211ec338824902961e3409685bd03a6103c222861f01820a0c1f780631812064a0a5cbb1049219c424e81b1029604a413041b18ce217641e48608825b2ec41248c050ce20f240e8812d036218020e8c275031e19c41e485d9049218240e881b5096e0a2213ac1f91761098627284d9003d09261e48671180a285c1248e530236045c30080ef01d2336a124c831142e046c08b8c050ce20f243c68249229a180407480ee849319c41e485d910f221bc3f78c79102507fe0ff8134844f068409a421583ea097430b840f0c8213a489c851f11d62ef41da85df0bc6020c1f9829b225d07860ff82ee83170fac017818a83bf170c67f824883b3116c2428c068387087484241bb80da005a061c0850185059603a8f808293090c137871f0e4e332c76890fd1965050e76f8c3a80c30184897801e826f08a4789411d8ce2) (ReplayFast.packedGroup 6 0x64003831b0702006c002802703023292013c1811b460b2c6cf40058032028418d838100360ba42bf82f309020c142c380050aaa05ac6038163004e118c6fb4007803202842c380050afe15540f58039058201340038d971b26361c0b991810f11001e04f84d5000d027e6d180271b4d001e05180071c0901366508cbb194a116c144403980363a641c482e905e60cac2698481091a329451f8781022500660508587000a15fc2c683490aaa064c0528019009a36dc6dd8c15004f134c22d802700710136013809f19ca33cc67b842308b6134c01cc04d167a12a437286450bd61e0c01c819e803313d42aa8ca9197632fc22d848509a603bc00c839f05820c7c0d987890ede32d4754876d0df23a542978243039d0066269848508b61554182801909ee06cc3c887950f2e32d4754869f0df2191c0c640ef997e134c242845b1952044465b80ef02b20a1400c87910f2a1e5c21c8ea90d3e1be430a818d9d2a3af465181ce82b332a465b8c7f02b232fa052cca11b12027c67540a388b612aa050c1d5058e028c3d580a1031a00142aa83050302058c0528db71b1236d44978d9c814b02946c88dfd03b236820b1cca11976076465240a383aa058a050c0a3037e36d40508cec837f02940df40a3995232e40518c7e860306cc0c742f58c2e1902179ccbf1bf60b2c70242e99942363c1658d92858f0ba4163801a85df097c107805503c22ee404642e181a20662111c01504450b7e0d082d5032d0b6e0cb8503031d0b6667f8a670b720684405832900de0c8c2d3828103ae0f9c87b42d38c1e1bd2168c1070591039609480e48593005416442b5856a006a167c3c700350b36631801a858b0d6439987c4850f06f45d7825280970c04094804b03aa007a10ec21d050d047610e811c842b087410a42bb843a0f9214dc21d1ce1014e10e8052851b0874628428b843a1ea2141c21d17dd09de10e86b084e708743304269843a23aa133c21d0d51098e10e8d5881630874058410d843a043212fc21d1555094e10e8aac8443087434c420f843a2aca104c21d10d1080e10e886483eb087453c41e1843a2aa20edc21d129106f610e8aae834f0874433419f843a1a4a0cec21d0d29066610e8696830b08744e0415f843a097a046c21d156d021e10e8ab480ab0874558404b80aa0df4025858108560c042c280e9031d01561be804b0b0215cc8178087011a045c00b404b830a1624025812902bd012e02585890332015489d808d002d06661be857501d22f2a025c04b030b0754509404b85ea0df42018575140e012c81282bd0689057e180818e829b08740c241499d8e006a093c2e9003503f610e89c1045e244a05fc7cf0035022e10e84030859006e05f801b01fa022c7a18ac4811703f406e80bf0116006c0cc883503ea049c56140fd8116270a05fc0bf1581022e05f8ac110de006c045820f1589022e0458abf10de066400d8b8305262b0a045c01b00c6100c209808a817f252c07e89c30036066405f8abf00c635745618149158902fe4a5819903e602fa0a3c06500da11ac03a805c80c303040304137826e07b207ec0fd129502fe05f8a7a81fb066405f80fd157e29dc53d40fd8036018c5618199039a02fc6f38a7a817f02fc00dc01b158d02fe0cc80bf01fa051c1388b83157e15540a68abb129608bc0af835d02bb05e4605414d833202fc07e814717062afc0d68ab902970dd417c81a11e1503f607e81479c1e270a07ec0fd00c62b0a07ec21d033203f411f80ed021a043e0bc8b9a81fb2afc55e8e410ee62cdc4a58c1d043a01d405f8abf129634dc06b80ed0bca15541e6810d15760dbc12c8ca6817f2b1470780bf1036084205fcac520062afc30b8e391802432c3b98abb0a3e3d3200dc0bf021e006c55f849b158603f42aa810f0332057c4a581bd0bb6080a07ec01b157e069c0cc401b828e03f44a5819910da21c455e89c307ea39041228cc3188610c43f18e8f0ee61dd43ed864d0a42149406c80db0d4a39a42e8801a828f03f40a3894b0332043c06e8e390ee61ddc3628c6f10de29ec0f085dd047e0a340a64147843a03f42aa81990826052c0878645119e1a5c0ce80150446057207ec1990826052c5618147158102fe562821d033e02fc08781db0c8a1a4464f83b10412037407e823f174610b409a8221039601d4032834901561adc63a8ac2844308743228691021e18ec0cc4209817e043c56289c3033209c456140bf843a067c322810f03b610b456280bf158208244a5860f0792102c0878199002a07340b7886f14f6177400b81d704a60f140bc8bd884130f240878199189a2aec4e18209041a0692104c19913862aec087836f01ae2a742948ac0817f2b140cf810f033202fc307815f02de080e81c8a7a817f08740ed8135033e1914087842d0fea068405f41db843a06640cf86450d2a043c0d1c1790c75067e0cf814783aa051a0cfc1990022068a0a3c4c902523a9a087cabd028e043c0cc801112962afc0e08a7a828f0874087819f0332004408685dd018a2fc40a3410f82be043a0dfc09f19e1057e0cc81cd1581053615f8aba821f06640a68107157e067c4a5900b021e29ea0a3c25702be051c1108208829b270c10e81bf021a067c0cc8ac1129613ac53d85dd10de102c1e4820d157604a40bc805f066a0cbc04480e9002e)) (q (ReplayFast.packedGroup 6 0x38604e8a83006e22140de80e113960a4c01d81bf12a5038604e8a83006e22140de825d106a254c0e080dd017902760ec8aef006e22140de809d139608440868ed6817b038411a409d910a06c201bcaf3110a06f44a9814115de08bc0ab8a8314aa07140e581cd007600dc57880bd013a047c3e9803f0262127c0b3403782520004068818d0c1a190401b813e831b3f740f187d6827f16a411b8fe9027e1d220abc14102ae04a444281b102f20b7c5fb415792a606f40a08aef045e221414d81b1021905060de895315e6055c05e81cf03ba05bc0ef4089825202242648161028206ec0c7819709be063412641dd82ae2bc40de81cb039a04a401d8e45026e00fc04e8a82839f254c5798885037a272c0ee81ce83d7075401d41e58b9a2f0413785a90e3e332c7ee860d0c820b8431e41c5837a2a0c52a81c483bf402c54141d9910a00f20abc953037a29bc442905f15e6170c1bd81e502ae073e01e8a8282af00ec0e6815683830154566803b06d206fc4e581cd045225c41c681c080c30154566803b06d206fc4e580dd082207342ed8af312e201820e2c229083907060bc8dae80c30e342f58179186e373c094822100c244ca0dfc241039a08a41378d450e4501560f9803b838a2be401d8a8512aa06fc576805503822b9201dc03b111a06c20e2c03b1c1e06fc5768055007625545428229017625c456d835b1d2106fe01d8107111a0b220d9d08703470514088860681c30bf40414077873a16a416c403b80aa00ec57b80e100ee08fc086810e80ef038457683f9139a2e0c03b8955021a30ec69b8af50eea035c2ec8e6906de2b94567812914b2421c0bc8111028a000430384590a720122070c0550076038457b419187ee0ac20c6c45303dd04f62ee813c8317132483d41878c8a08720bdc2c10549006e176801a82ef0b9400d417385ce006a0b5c373003505a6265801a82c70a7c00d4159898a006a0aac2e30035053e15c801a82970adc00d41458796006a09ec0c5028904de12b839a81e730a40ed40e192aa01dc0318f2115e90276114809c80ef273457c807700aa04dc4aa8ae50076091409e83fd03ba2a140708e53001a068476385a9073a0b4c3ac84e9166e0f0c60e807d15b50386572813700aa2be409e807701c225540ee8a850bba0f2400d804708160684079814b0b52092467f842301d6062c19a414b92aa011c1fe80b70da503ce1fe80b7019a1b4c36185a91cd20b62070c01b00ee04dc0a5895515ca015457c813d03ba2a145348b670b82034e24f832e80ef04dc20980d314062d6c5ba8077007e04a44aa80470036133407040d380aa03cc57283fd12aa034c5428bb302aa1f540f281291cd22962079c13712aa104c03b8047003600fc01d8a0116b206b45b984cd025203860bc816881a707a403bc05512aa01dc1148a85007604a40bc832f055a0004236803d032e0034074863a80ef015409b895515ca00ec0708af900ee273204ecbb30176291a03bc0b7048a034c3608b37183a027404a8af7048a02dc06986c1166e03cc06c83df07ba0f4c60e807900fa01dc03a86c50e461b0c734871d19961b54326826b0a3e121c2e88acf06260c3c10b84f309da0a1414c801b029e396447440e195f201544aa803b01c228043078283055504f601d8af6826f015401d819d021a068a052c1a105aa1974729908b0c8500ee02a803b014a2be2059c12905bd029605280b30cfa273457a8ed512a9029601d8283016627340cc85c3033225545768cc3016e2be43b58a851d8e3bb400d403b8166273430b86670cd62bb44aa813d0c82039c183831d021a223457a8acf032208bc1e083f7014a1b2c542803f048200ec09b413d816618e42d4866b12aa199c30b89cd021a04f45768acf15ea0f041fb822f1ab6172c2e780a5150904f62d48aed0342403414783af15c902ce4e6813d0c860b5431e861712aa02cc0ac81df15e9056676a81ad15a902ce09e863d0c2e255414189cd0826043405982c31fad04f60b58159082604f4086816312aa273405b85a909c61bec6b3828319863f5c77682c30dbe061c690416b82b2104c09e810d02c625544e680b70b522fac31f84e305061bec6b38cc31fae3bb416186df031234820b1c10d06c105664e6813d12aa2bb40ac85c315e905662d4859d035a2b540d08e5305aa422c32e413d8b5227341ca85bf0b8e170c0ac8aed02c604f40d688da827b086409e41639206079a0acc617072a05644818a3d027905666a484190eee1d1c7d89001150904f613e915882270ecc6a54111899a006a081c40b054205ec0eb84210206340412782d681df0e1400d40e785aa0bd2071c37f0035029614e8c0115b5028e2098ad50fee274c0588afc81431eac8a98eb10b8e10fc1978536813f18d475a404d841a244a01ec13b02f204a40008233011207ba01cc379003500060bb8000806f07540688129096600e411b401f857a00f2000c001031e03a422784450896007c14080e70182093426d84dd04c2092c071838d165d0006026801f09ba136c0c780e904c2102c1888001054e00dc5f18be9179a0f3c5e8404d831e113c13081c5027a06ea01cc177003d009e1fa8fb680330bac00d40078702006a002c019000a03a468e8d2519220eac6aa4005814200142018423070a006c74c8c911aaa0b2c6a840058142) (ReplayFast.packedGroup 6 0x134035895903b6104c024894d035a255c031895b0c1e09141e484f107fe102c3f78d030faa3204036c6290b52015601e8179025207ec0608537002e203c2d1802f20250136024894d009a253c0ed8045127200dc1fb90d70ee62cdc3a7806d12264194106833700aa256c28f8ff312b101b6026894f0092253401b83f703b6435c3b9874f008a24e42aa80dd018a3e0403a834f077a2ddc891895b0552147c2f2902904ce05141f1404d83b6011449c804d18b6244a026c1db009a25640228939006e2e0c4ab85dd00aa0bdc4ad825900be000a02ac03703b62e0c4ab89510092253489f87750e3a011449c84f106ca0fdc1ee83df061a042c69e85a9029101360ed8045127201b4026810d002a076c0e68913006e01244a6836512a238f43bf86bf0ee6015415a804512721fbc35286d500ea147c1a38d47002e075c01980650776007a036cbb712b5015601b8049129a421c4a8404d83b6011462d89388093076c03680451272015401b836b009a0be4024895b0fde316c48982390a3e017c125406d83420154026837505f20c8c7bc847502f5015602682f9081a01244ad8555056a05ac7cd83410a3e01d4036806b00aa0b3c21289590116340c00681070faa1f6c4898e690b36254463283fd00ee24e2036c95b006e05ac15a8f9b0a3e0be41a087ef03b625443f1808512250136024895b129e01ec026806d12a101ee024895b129e14a40ed835500f600dc02282391272244c0e68ba72016255a03dc94f0092256c0ed81a100f5013603580490aaa013416780e3001a1092036c52903b600dc022835903361f8c71e893900ea244c3b980c5172a312a026c04912b6076c0718f99020e0132024c0af122601b44ac81a10092018c4ab80b9051e02f41e1894f12a201f40ed81cd07fa16cc1cc87590ebe2cdc35d8f730b7607a449c40bd83b60124057891300da256403181cd12ae13a405e894f12a20ff42d98c710ec61d7439487cd177e18a449c860d180102f62748049015e244c036895900c6255c03e835d12a20ff42d98c710eb21d7438790a281730124057891300da256403189570342254405c84e9061202f41918c7105f21d644a78b8b00fa0d7438740bd83b60124057891300da256403180f312ae1fbc21180e30a1a31f449c40b983420f0c1938329129e0bc41a480e300fa31c46de8fd0804f0a3c013404983b6011449c85e5015e244c0368959006e2e0c4ab87ef04b20122057c0af044e00da057c1db0fde104c02281b1127101b60d0806b006e01644a8406b83b601ac4ad806d129a0ea40d0894f00f704d4026406d8fde01b4004895680db01ac4ad805508261fbc0d68913026a041c036809100ea2ee4111894e80d7104c0318d5d02da17e202ec1db039a256c13680558fde076c11f824503fe244a024c13d0006043400a4045806e011402a804912ae1e9c03d4049808a015401b83f912a239043b98775199639a45d9895b0bb204a452c8049129a07dc0d9404983fa0154024804512a200dc72087751cd20fe40948a59101e017401d81cd06e21dcc6658bb312b617643bc8f3f0efe1afc0a687ef0fe21fb418281f10df6009c2cb85a50b6e189c0e3801d08ca15b40a280170946147c14a82cb015a02bc03a804f00d631b4359894f0a461e1204ec0dd07da020c11a405d80aa011401b89511c821dcc6658bb312b619bc4a88037191613240c585a9028a0acc1d783171a79015601b8143008b01144ac803704162ba2022c0370092011401d805506e21fb43f8823d0e2201744ad85d5048625445d583f51c82255c6668f830eea170c290852507b6183430a871d05ba19043c2894d09d20a5a02ec03700aa1fbc01d81cd06e2417c4ab822b03da11e43bb89130e8e03746ba8214808b034453780f9006e01144ad89570baa090c11580ff03ca16a40e586410c1a04a432682df0fb621344a6404594de03e401b820b006e2bac0228ae680b31bec01385a9051e0d4a024c03700b208a4115805d013a090c102820712b625444ab85d912e20e4c1fa8e41129e1dcc3ba8f171cd20514088812902f214e422c860714b20004024409d806e0164115822912ae02e43f7895107ea086c01d8a6f0392027205cc03700ba0164114895107ea086c01d8a6f04ba02764ac912912b5017602c809d045200dc1fa805d04360904489405d806e0fd4114822b1c821dd47348d0503fa00ec489810d00ba09040af8d4e80c31164000819480bb0a4c4ab405983fa00dc05e805900ba431c4e8806100a63992030c03707ea03e4030405d93922ba405c8a3115d6417c573405981c202f401b805912a22ba402a83d101f22baa02cc0371cca1b74047823f0486072c01d805d0252016202ec0371c821ddc3628c6f12b1016601b80c901f20cb402c895b00ba02ec7bd85ab02d206bc3a440e1817a00dc08b811b113a21fc1fa872f0dba00ec0e580c8817b00dc05e80e102862542070c03707f21cbc01d8e65048603844ad88350fba255a070c143006d02f60fe8037013a3994863823f00a6244c02a87710a82074c08e409d806e254469989c880c31cbc01d403781c22bbc04e8a83006e22140de811f01ba09744a98131017a0182098c03712a603e457881bd013a2a0c0708aef04563c6208fc09d150606f40708aef006e272c4a9810d037e09c401d80f915e1))) (q (q (ReplayFast.packedGroup 6 0x3740078107026a07fc01d83ad002a019411f81cd15aa0414709836900ea1af2002c001003e104c022800d114a2bf45458aff045e0014016803f008e015c56a805b06ce43bc3bb83a50e8e438c532849f0b5201a406881d5065a190c320812f0f5606a4093814b0afe40aa034c413007606640e6863d0c86186427481832272052c5d4405780022bfc0178aea805b007c7af83f515d50016006801f15fa00b44e980dd00022bfc2098045151601940d08ad500b60d9c3bf86bf014e016c3bf872900ca104c0228a8b000a015c81c4005803e011c01f805b0efe1afc3b9874f06ce104c0228a8b018a08fc62580750156072c13281cd007603440b48c5b02762b84002806e80af007c023803f034210441178413008a2a2c452826f0d36072c01d816918b6095c5ff8057030201ca016c22f082602dc01686cd198609bc109815280cf07a468d400d88260114000800d112a2a1c57d8ae71c821dd40178ad100ce273c2a487e315ba147c197833503a2317c0aa4067882601145438895036100362098045003e00041178dcd0b9a00344e8810d136600c4034836707ee034c874400d803e08bc2e68413008a00040068555011e38e434d81990eee08fc3a38c03094a128471c87770e8e434c2d4823d0e223a2c37381231d2a019c08c81171af9019e0d88a89013a18f2006c03b01ba007c1178413008a075400680d104ea06c45408e410ee61ddc665874721a616a4320860d07da3f74041823f0469003601d8413008a000409b8a888003000401d800d00ce00dc311819f00d601dc0f5807b010a22940d84085803e08bc61d87770e8e1dd4640877319960fe47e985cd1fee300c28f849f0b1e13a472882651b6501ee0068067006e011403b8a8b01be2a0203bc06b001a019c0228001150e04dc01d406f94da0ef428f81690b1d01ae000800d00ce00ec311819f021a0592033c00d000200ec00784030022028a006c0010076083c00680438826003c2018185035a0782006c20f001701dc01b40018c461554006800b00020234107801f00d600dc08381851fce078403388a1008501ae037820e8003188c2aa800d003e000411781cd02f236ca033c0e30599000600586230aaa003400f83d515fa07340b78a8700ce273c074800080cf037408380371c721dcc62d8c8f1f0100060e685550c4603b412280f5021a2b740bc8129070e0cbc6e1819700020c040da889f08d9002e0058067041e061404683ad03c2212c278825f034e030c129823f0201019e00586230aaa0034035806713a60eb456a830315d5019e00f822f039a176c2e6806700d20eb40604069938a40e453e40679a7613c41b48d7706ee30fc0c4817f00ce01a42528d21027234b2035c01f039a002c44a83d5139e2bf40b780dd075a2a1c56880c51e8203ec0428adc8017188c2aa800d0016007c3118555001a083c046806b03c201ec01b851d017e228412f407b841e0234037c62307f238e43b987750eee332c640874705163fb2035c1ad1c721dd4734800b00d6083a005c1cd02f234ea001c5550c4601ec036806f000600dc1108b8315a20d940058d6d0f5e0e32005c00300160432001c06f00da01ec00f800315a209c404b80af018e0d7456440038172005412c85e5000502e605c85550c4601b40748179065e04a40ac82da818f0ad401c897e817301bc20981ad003e02dc77686c31cd22f14573406f80f6002c037406d80f6002c036806e8117007c07e80b880df03044e7406d80f61554037827100da0734045406d8c460884036836e8117007c05b80bf008e022a060c01f045e02e678e89c8815f01ec0e6801f00160434117815c80df002c086801f016e01ec0e6806f008e025c045c27b048e2b72037c2cf01c603a404580b906460f9c03780af0bca103c05ec1d7078902be037814f002d022e04580af0173188c67040af802e05d41c3408b82c6179420780c7029e0f8c1e28397043d01ee005820f030a01ec01b81ad00820782021c24704bd010600f80b7041e080c104862304a60a2c1fe8c710da61d643ae80470086010459b87cd01020f7c06c80db206218b2040c01f016e3eac078825f00ea0ad4619407b841e01de1fc84190eea39a4035406d87e24002035cc7104a5002e2f286450aaa188c0fe808104b626b40ff826900ea00dc110851f1876002c3bc83ed1e7e01ac0e581cd18b6080412f835114da0782035c1fd0c8a020412d81ff006e0dc44d681b70a3e051c2b684e90356064a02ec3cd06b6354c1328d3480b305c43a08e72809b0ff482540498a3e0942019c23f0e3500be0d08058803f00bc01b803312b208c400f803b005e29bc4ab80f912b603440ed804512721fbc3b9877719961d1c02485a90c8218347ee82450362244a024c1db005e011449c801f007603e44ad8a6f12ae173406887ef0be2127c09481d502c205440cb4033805e076c0198913008a24e43f781b08067076c01780371706255c00f803b008a24e43f781d5011100be00f803b03b6104c00781a50806244c4ad894d00c6321a00fc7ef009a007c1688912803f0134035895903b6104c024894d035a255c031895b0c1e01741e484f107fe102c3f780770a3e14a44a781cd06d2007c49c8f110f8e01b200fc05f0c1e09142ee8109166e332c7d683a501ee01d4019801703ae044c017801e80ef) (ReplayFast.packedGroup 6 0x1143b5808d20be021c61d87770d8a043400381e10016007c01b8c3b0eea32040d3800104a60014274802703424032005ceed003d00161fc85d9028a044429c86070b5216f40028628800f007c000876b011a417c0438c3b0eea17640d3825318be051408885390c0e16a42de810b000b28f430680330861000e01d801f01da07f4000806300a606fc0468f1101ea1d143d1825f000600e415a8fc1010e061c3bd8bbb07a60f7403a8c33068a078428f817d1471000e00f81bf0002018c0468f110d8202ec7764001803e002c0098003000206fc01d4001803e002c00180450026001c05880010806012c00280a91591000e00980070006002c000801501f22a245c181ad080629f200ac00b002a001c00980030002007c0588a7d02da006c54440158006002c0038013006e03b4010803b003e08bc34d823f021d004e00f800b000e08bc0018001002a004c5448859136603e430b8d5d007600dc0e683711c721a6c3bb823f0e8e1b143e585a90c8213a4183831d009244e2009c01f0016001c11780450b9e00a4007803b039a1aac16780128053002c02280150002204c0f389d0802b007c0058007045e000400a8029008a173c0078403000a27145e789c8802b0054014c01f0016000c003801b845e3c7454040158076001c005801f008a073484b82cf0116004e1178135020e019421383491c3e1b1c36286bb0e4602ac423826e800f000c0058001112a2a1c02280070026273a003c00b00062a1c003800b003e000c5438229008a00040258add0afa0012003c03b037e007a001c0150036273c0038ad1003e000c01b83f700cd000e00d80010e62400c01d800315f5006e003800b0002007c1178029007603e40158037005a2e0c00d8ad2805b002c00a8001005200ec07c80c113a100ae00080290e6200ea014c0010052400c00080290c2e002c2aa801f045e001c00a80370056271402d83f706ca1dcc3a782591fe6300428f89c714da0644835825500ea16a41d190e902f238dc3208415093e44d401f8bfe805700dc01485330016000430b8007180200dc2aa81cd06e20e340bc8d348053002c001801f045e001c00a8ad313a206b400dc3f718a9001e00a800b0002007c0038037080605b401d800315f6274400d809701c5000e00180008037002c00f8001000e00dc0b68015080600ec03689d1016e21f436086c70d5e2cdc3a786bb0f82073404b82cf018e2b7c1ae901f0b760aa41d0803f1806127c00d40078826002c00a8001021a00d401580030076001c014802d139e2b740ea805c805b002c5c180c08057005401a8001005a00ac3bb87470d8a068403a8413003e04340058001006200fc04d8093074e33a467381c301ce00bc2d487cb15cd00c60058031003d00d600f800b008e311c3bb86c500630354066822f016e273a016c413003e00540868031008e0db4623877f005a1afc797403188260054086800100560684016c7770d8a1d1c3b98b370016007c00080eb01ae2f0c4e789d10f9616a4073402b9c7207b401d835b01f2049200ace0f0001002e0058087000200540d3821080530ad46e0400b841e000400a80030076010c0054015841e07d401481f5006e083c0008015030a06b40f0816d0082021a00ac01f045a173c6ae808721b2094a002c6750019000600a80370002001410781a7005206c40fa4029803e35e41294001800200ec00a8037000a0234107801f030a2fe4029801f17f208fc0d382788003005401b8001000a021c0468407041e173400f8555033200a40c282bb016e2fe4018826317da014c13b823b00b61c443b986e70eca00ac09d8d28805300542aa819900020014043820f02f200a405981e08053023401b8e390ee605e41b880dd08221554182802904be09cc1c6828d058a31cc7158dcf0c1a01d404a84e11ea21c4a014c3f7003e316c06781f4802b00040028087041e069c014802d030a041c0ff83ad002a08fc048807504460bba016c0290076104c046801f035a07841d4825f04e60ccc2f6835d022a02043aa83df0fb24042014c01f001e012c340800d030a17b412f400d81de0b32002c001000a00dc00680110076073402b889500520374083813503fe0eb400a8065047e2b44082836900ea02ac35b82bf04462b72014c895006e007c008803b039a00b44e78a5701ea06fc56e8a8707522b441b480110076073409d8179054630540148047006a01e411e812b026500a60bc805f0752102c1678039056a00a46df806f21ea056417f824f0179015e0008005006e003400f801100760734016822f20ba176c02b89b300d20ea44e380d31ef901a600f800d000a00dc008803b0002073482e80570bb626cc11785cd0d560b3c01689c506d201ac03489c7056a01bc24f8c03187e1ef427486bb1e7e15bc28f8345067e01d41f680ad0c8200fc2378eb102e501a601d89c506d201a2037c1770142006a035c01f0b9a1aac01c89c700d3034c3b04057800a00dc00f822f001a004401d85cd0d560b3c0e685db01ba041c00a842700723be442c8a7f03fe04140bc8529055d00b600f8afb20ba176c60989d0801b007c0028037114a2bf40008aff001a274c051840300760ea457081a105aa029404b81cd037e01f41ae80e315160ca404f832502c60b741f382fb05fa05e40fc82df1a1606dc081400d845e)) (q (ReplayFast.packedGroup 5 0x1c2fd80548017000c0028a7d001200ec0fa81cd003e216c42c8857000200dc71c83710eea1ddc3bf8e690d8a1afc0a6812915020fd452c8baf03e2203c0fb85d70b4a007400b80230346228c7268eed052a013c05a8590801300140ea8009062e0392004c1d50006000453e887501110016002800900020444197400980020014088814500062164003c17900020534003400580020024362877706be00dc00288431c4e0c1400c40058002007c00280090d8a1ddc1af803700c61b1c35d836300062a2c008803b039a13e403281350026003a004c003002a00dc00490871501002600f8005002a00dc005800d00760734038851f008e12b403a83050cbe0024311849f06c605e401d8d35037204344d6819c802b002c0068623060a000400a801982f20ab401e4015800a002c006803b039a0d8c009c179000600040318a8b0c1e00ec2788623060a30f45c08129150214dc14885a90099003600280030002004c0ea8009093e000c0008121210e0032005c0030002002c01d81d514de2a2444e80888017007c00281cd001600543a186bf09f2019409a800f8002018c0078e270cfa014c0af81791b85005600f8047002a3bbc64240158016000c000800f1c4e2a02007c00300020064544400b800a07342aa8363060a00dc32f800b0522000c0008a81201605e40868d34801701fc00f400986c6007c0238005001e07340058009006e016c0968777061640fa004c0150006000400d885900122a2200dc0011c4e006644e803c802b001400784f10015003e0028003000200ec0078013806e210c00880631515003e1b1801f008e016c3bb873d1fbd00360448a8080170d8c00f8047039a15c43d6874101960162002c001000607d40d3803c80070004001815b0009001e094806100a9001600280010006001c0078037003e29bc0438c3b0eee1b1486d4007800a069c0018001052600140c281fd003e023402980070ed600da003c0050006000400f86870806012c00681e104be01f401240058006000400f8045045200440318687001e012c00689d30afa2b82001c001000a011400180070016204c00489d080170004002804500c600ec00f8ec1020e073457f8f990b420e0c01c8ade800f0004002804500c6000c01d801f039a08944e98aeb003e001c3b186af18dd001e1fe801f00020114031822918de09fc1ce86c10d8a18946658723196609bc4528098800b000c01d81a7030a00141688036800b007c1b881ed0eee1b1405d8eed003e0dc40f687770d8a0004088814504a602ec00280cd0df600fc2d487b900310016209828f050d000e01d801f017600040768003006e) (ReplayFast.packedGroup 1 0xc0028001000e21d401e4007800206840bc80510079000e004803b000a000c00081f510b229f40d0800b0816018c1e48135151626cc1068a7f229a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28379 : (runProg 6 (evenMask 217) (s28379,get4 s28379 0) p28379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h44 h64 h74 h78 h84 h87 h90 h92 h93 h94 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4112 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1362,Z5308,Z1362,Z1362⟩,⟨Z2382,Z6380,Z2382,Z2382⟩,⟨Z3099,(R (R Z7786 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z318,(R (R (R Z4532 u29 29) u93 93) u106 106),Z318,Z318⟩,⟨(R (R Z1677 u92 92) u94 94),(R (R (R Z5657 u29 29) u93 93) u106 106),(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,⟨(R u49 Z2576 49),Z6725,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3304⟩,⟨⟨Z775,Z4704,Z775,Z775⟩,⟨(R u109 Z1931 109),Z5753,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,(R (R Z7058 u16 16) u92 92),Z2770,Z2770⟩,Z3572⟩,⟨⟨Z1127,(R (R Z5036 u76 76) u106 106),Z1127,Z1127⟩,⟨Z2087,Z5980,Z2087,Z2087⟩,⟨Z2877,(R Z7445 u92 92),Z2877,Z2877⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4232 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1409 u92 92),(R (R (R Z5456 u22 22) u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2480,Z6432,Z2480,Z2480⟩,⟨(R Z3153 u93 93),(R Z7832 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4548 u29 29) u93 93),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1779 u66 66) u106 106),Z5704,(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨Z2633,(R Z6797 u94 94),Z2633,Z2633⟩,Z3322⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4936 u76 76),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R Z1990 u110 110),Z5770,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2789,(R (R Z7306 u16 16) u64 64),Z2789,Z2789⟩,Z3615⟩,⟨⟨(R u87 Z1179 87),(R Z5213 u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2222 43),Z6070,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2930 113),(R Z7599 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4336 u22 22),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1578,(R Z5480 u22 22),Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6488,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u43 Z531 43),Z4586,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1837,(R (R Z5721 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2668,(R (R Z6855 u64 64) u94 94),Z2668,Z2668⟩,Z3432⟩,⟨⟨(R u84 Z970 84),(R (R Z4996 u76 76) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2044,Z5801,Z2044,Z2044⟩,⟨(R u87 Z2822 87),(R (R Z7354 u16 16) u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3658⟩,⟨⟨(R u87 Z1195 87),(R (R Z5258 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2239 107),Z6140,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2983,Z7663,Z2983,Z2983⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4480,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1625,(R (R Z5497 u22 22) u106 106),Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z6620,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3261⟩,⟨⟨(R u109 Z659 109),Z4640,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1879,(R (R Z5737 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z6920 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3496⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (R Z5015 u76 76) u106 106),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2061,(R Z5840 u106 106),Z2061,Z2061⟩,⟨Z2850,(R Z7378 u16 16),Z2850,Z2850⟩,Z3713⟩,⟨⟨Z1242,Z5287,Z1242,Z1242⟩,⟨(R u45 Z2312 45),(R Z6264 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3041 107),(R Z7742 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4194 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1371,(R (R (R Z5443 u22 22) u29 29) u93 93),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6402,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3103 u92 92),(R Z7791 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4536 u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5661 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),Z6742,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3308⟩,⟨⟨Z813,Z4720,Z813,Z813⟩,⟨Z1955,Z5757,Z1955,Z1955⟩,⟨Z2775,(R Z7109 u94 94),Z2775,Z2775⟩,Z3582⟩,⟨⟨Z1134,(R (R Z5043 u76 76) u106 106),Z1134,Z1134⟩,⟨(R Z2097 u72 72),Z6008,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2881,(R Z7503 u94 94),Z2881,Z2881⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4248,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1419,(R (R (R Z5460 u22 22) u29 29) u93 93),Z1419,Z1419⟩,⟨(R Z2484 u110 110),Z6442,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3179 u64 64),Z7837,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u8 Z376 8),(R (R Z4552 u29 29) u93 93),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1784,(R (R Z5709 u29 29) u93 93),Z1784,Z1784⟩,⟨(R Z2650 u20 20),(R Z6820 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3328⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z4958 u22 22) u76 76),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1995 u110 110),(R Z5776 u106 106),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2795,(R (R Z7319 u16 16) u64 64),Z2795,Z2795⟩,Z3619⟩,⟨⟨(R u87 Z1183 87),(R Z5217 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2226 107),Z6084,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,Z7619,Z2946,Z2946⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4352 u22 22),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1594 u23 23) u29 29),(R Z5484 u22 22),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u113 Z2513 113),(R Z6548 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3229⟩,⟨⟨(R (R Z559 u73 73) u76 76),(R Z4600 u106 106),(R (R Z559 u73 73) u76 76),(R (R Z559 u73 73) u76 76)⟩,⟨Z1850,(R (R Z5725 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u84 Z2672 84),(R Z6868 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3437⟩,⟨⟨Z982,(R (R (R Z5002 u29 29) u76 76) u93 93),Z982,Z982⟩,⟨Z2049,Z5814,Z2049,Z2049⟩,⟨(R u87 Z2829 87),(R (R Z7358 u16 16) u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3674⟩,⟨⟨(R u87 Z1199 87),(R (R (R Z5262 u29 29) u93 93) u106 106),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2274 107),Z6160,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2993 u106 106),Z7674,(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (R Z4515 u29 29) u93 93),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1636,(R Z5501 u22 22),Z1636,Z1636⟩,⟨(R u49 Z2531 49),(R Z6650 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3292⟩,⟨⟨(R u78 (R u74 Z708 74) 78),Z4657,(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨Z1886,(R (R (R Z5741 u29 29) u93 93) u106 106),Z1886,Z1886⟩,⟨Z2734,(R (R Z6931 u16 16) u64 64),Z2734,Z2734⟩,Z3506⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z5020 u76 76),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u8 Z2065 8),Z5850,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2859,(R Z7383 u16 16),Z2859,Z2859⟩,Z3719⟩,⟨⟨(R (R Z1276 u26 26) u29 29),Z5291,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u109 Z2323 109),(R Z6282 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,(R (R Z7758 u64 64) u92 92),Z3047,Z3047⟩,(R (R Z4064 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4208,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,(R (R Z5448 u22 22) u106 106),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3111 45),Z7806,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4540 u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1742,Z5678,Z1742,Z1742⟩,⟨(R u113 Z2603 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3312⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4925 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1966,Z5761,Z1966,Z1966⟩,⟨Z2779,(R Z7141 u94 94),Z2779,Z2779⟩,Z3601⟩,⟨⟨(R Z1143 u94 94),(R Z5050 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2101 u72 72),Z6024,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2889,(R Z7533 u94 94),Z2889,Z2889⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4322 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5469 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u49 Z2492 49),Z6464,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3184 u64 64),(R Z7848 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4566 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u43 Z1802 43),(R (R Z5713 u29 29) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2660,Z6833,Z2660,Z2660⟩,Z3372⟩,⟨⟨Z936,(R (R Z4962 u22 22) u76 76),Z936,Z936⟩,⟨Z2018,Z5786,Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R (R Z7334 u16 16) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3639⟩,⟨⟨(R u87 Z1187 87),(R Z5221 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2230 107),(R Z6108 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,(R Z7650 u92 92),Z2957,Z2957⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4359 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1606 87),(R Z5489 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2518 113),(R Z6572 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4612,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1859 u44 44),(R (R Z5729 u29 29) u93 93),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨Z2681,Z6872,Z2681,Z2681⟩,Z3464⟩,⟨⟨(R u84 Z1021 84),(R (R (R (R Z5006 u29 29) u76 76) u93 93) u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u8 Z2053 8),Z5820,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2833 87),(R (R Z7363 u16 16) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3682⟩,⟨⟨(R u87 (R u84 Z1228 84) 87),(R (R Z5266 u29 29) u93 93),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u45 Z2300 45),(R Z6238 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),Z7678,(R u43 Z3011 43),(R u43 Z3011 43)⟩,Z3880⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z4519 u29 29) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5505 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6666,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3296⟩,⟨⟨(R Z746 u16 16),(R Z4680 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1890,(R (R Z5745 u29 29) u93 93),Z1890,Z1890⟩,⟨Z2748,(R Z7003 u94 94),Z2748,Z2748⟩,Z3525⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5026 u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u8 Z2069 8),(R Z5860 u106 106),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2866 u64 64),(R (R Z7391 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3756⟩,⟨⟨(R (R Z1306 u73 73) u93 93),(R Z5298 u106 106),(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,⟨(R u109 Z2327 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7768 u64 64) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩,(R (R (R Z4079 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1403,(R Z5452 u22 22),Z1403,Z1403⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6422,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u109 Z3137 109),Z7818,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4544 u29 29) u93 93),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1749,Z5686,Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R Z6775 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3316⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4931 u76 76) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1981,Z5766,Z1981,Z1981⟩,⟨Z2783,(R Z7162 u64 64),Z2783,Z2783⟩,Z3608⟩,⟨⟨(R u87 Z1175 87),(R Z5055 u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2176 u44 44),Z6050,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R u49 Z2902 49),(R Z7551 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4326 u22 22) u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5476 u22 22),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2505 49),Z6472,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3195⟩,⟨⟨(R u43 Z521 43),Z4578,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1819 107),(R (R Z5717 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2664 84),(R Z6850 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3394⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4991 u29 29) u76 76) u93 93),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2025,Z5794,Z2025,Z2025⟩,⟨Z2818,(R Z7340 u16 16),Z2818,Z2818⟩,Z3652⟩,⟨⟨(R u87 Z1191 87),(R Z5252 u106 106),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),Z6120,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2968 u26 26),(R Z7656 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4470 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1616 87),(R Z5493 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2522,(R Z6588 u94 94),Z2522,Z2522⟩,Z3246⟩,⟨⟨(R u45 Z631 45),Z4632,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1875,(R (R Z5733 u29 29) u93 93),Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R Z6883 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3489⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z5010 u29 29) u76 76) u93 93),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2057,Z5833,Z2057,Z2057⟩,⟨Z2843,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2843,Z2843⟩,Z3707⟩,⟨⟨(R u87 (R u84 Z1234 84) 87),Z5282,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u45 Z2308 45),(R Z6246 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3031 107),(R Z7684 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z3884⟩⟩,⟨⟨⟨(R u8 Z305 8),(R (R Z4526 u29 29) u93 93),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5653 u29 29) u93 93),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3300⟩,⟨⟨Z758,(R Z4692 u106 106),Z758,Z758⟩,⟨(R u109 Z1918 109),(R (R Z5749 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2762,(R Z7026 u64 64),Z2762,Z2762⟩,Z3551⟩,⟨⟨(R Z1093 u93 93),(R Z5032 u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2080,Z5956,Z2080,Z2080⟩,⟨Z2870,(R Z7395 u16 16),Z2870,Z2870⟩,Z3761⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),(R Z5302 u106 106),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,⟨(R u45 Z2332 45),Z6352,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7778 u94 94),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩,(R Z4090 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4114 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1365,Z5309,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6384,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3100 u92 92),(R Z7787 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4533 u29 29) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1678,(R (R Z5658 u29 29) u93 93),Z1678,Z1678⟩,⟨(R u49 Z2578 49),(R Z6730 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3305⟩,⟨⟨Z776,Z4710,Z776,Z776⟩,⟨Z1939,Z5754,Z1939,Z1939⟩,⟨Z2771,(R Z7062 u16 16),Z2771,Z2771⟩,Z3575⟩,⟨⟨Z1128,(R Z5039 u76 76),Z1128,Z1128⟩,⟨Z2089,Z5984,Z2089,Z2089⟩,⟨Z2878,(R Z7457 u94 94),Z2878,Z2878⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨(R Z1410 u92 92),(R (R (R Z5457 u22 22) u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2481,Z6434,Z2481,Z2481⟩,⟨Z3158,Z7833,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4549 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1780 u66 66),Z5706,(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨Z2634,Z6800,Z2634,Z2634⟩,Z3323⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z4954 u22 22) u76 76),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R Z1991 u110 110),Z5771,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2790,(R Z7308 u16 16),Z2790,Z2790⟩,Z3616⟩,⟨⟨(R u87 Z1180 87),(R Z5214 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2223 43),Z6072,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R Z7600 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4346 u22 22) u106 106),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1579,(R Z5481 u22 22),Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z6508,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1840,(R (R Z5722 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u84 Z2669 84),Z6857,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3433⟩,⟨⟨(R u84 Z971 84),(R Z4999 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2046,(R Z5803 u106 106),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R Z7355 u16 16) u92 92),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3660⟩,⟨⟨(R u87 Z1196 87),(R (R Z5259 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2240 107),Z6148,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2985 90),(R Z7666 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩,Z3866⟩⟩,⟨⟨⟨Z244,Z4512,Z244,Z244⟩,⟨Z1626,(R (R Z5498 u22 22) u106 106),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z6628 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3262⟩,⟨⟨(R u78 (R u74 Z698 74) 78),Z4642,(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1882,(R (R (R Z5738 u29 29) u93 93) u106 106),Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3498⟩,⟨⟨(R u84 Z1038 84),(R Z5017 u76 76),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u8 Z2062 8),(R Z5841 u106 106),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,(R Z7379 u16 16),Z2852,Z2852⟩,Z3715⟩,⟨⟨(R u84 Z1245 84),Z5288,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2320 109),(R Z6266 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3042 107),(R (R Z7753 u64 64) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R (R Z4061 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4195 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1382,(R Z5445 u22 22),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6404,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3104 u92 92),(R (R Z7793 u64 64) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z344,(R (R Z4537 u29 29) u93 93),Z344,Z344⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5662 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6747 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3309⟩,⟨⟨(R u78 Z819 78),Z4724,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨Z2776,Z7112,Z2776,Z2776⟩,Z3583⟩,⟨⟨Z1137,(R (R Z5044 u76 76) u106 106),Z1137,Z1137⟩,⟨(R Z2098 u72 72),Z6012,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2883,Z7506,Z2883,Z2883⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4250,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1420,(R (R (R Z5461 u22 22) u29 29) u93 93),Z1420,Z1420⟩,⟨(R Z2485 u110 110),(R Z6446 u64 64),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3180 u64 64),(R Z7841 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4556,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5710 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u20 20),Z6822,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3335⟩,⟨⟨(R u84 Z922 84),(R (R Z4959 u22 22) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1996,(R Z5777 u106 106),Z1996,Z1996⟩,⟨Z2801,(R Z7328 u16 16),Z2801,Z2801⟩,Z3620⟩,⟨⟨(R u87 Z1184 87),(R Z5218 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2227 107),Z6092,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2947,(R Z7626 u64 64),Z2947,Z2947⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z4354 u22 22),(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u87 Z1603 87),(R Z5485 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2515 113),(R Z6552 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z573,Z4604,Z573,Z573⟩,⟨Z1853,(R (R (R Z5726 u29 29) u93 93) u106 106),Z1853,Z1853⟩,⟨(R u84 Z2673 84),Z6869,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3439⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5003 u29 29) u76 76) u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2050,Z5816,Z2050,Z2050⟩,⟨Z2830,(R (R Z7359 u16 16) u92 92),Z2830,Z2830⟩,Z3675⟩,⟨⟨Z1201,(R (R Z5263 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u107 Z2276 107),(R Z6168 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,Z7675,Z2999,Z2999⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4516 u29 29) u93 93),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5502 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3293⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4658,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1887,(R (R (R Z5742 u29 29) u93 93) u106 106),Z1887,Z1887⟩,⟨Z2737,(R Z6950 u94 94),Z2737,Z2737⟩,Z3517⟩,⟨⟨Z1042,(R Z5021 u76 76),Z1042,Z1042⟩,⟨Z2066,Z5852,Z2066,Z2066⟩,⟨(R Z2861 u64 64),(R Z7386 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3722⟩,⟨⟨(R Z1278 u26 26),(R Z5292 u106 106),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2324 109),(R Z6284 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,(R (R Z7762 u64 64) u92 92),Z3052,Z3052⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4210 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1397,(R Z5449 u22 22),Z1397,Z1397⟩,⟨Z2435,(R Z6414 u94 94),Z2435,Z2435⟩,⟨(R u45 Z3113 45),(R Z7807 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4541 u29 29) u93 93),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1745,Z5679,Z1745,Z1745⟩,⟨(R u113 Z2604 113),(R Z6771 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3313⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4926 u29 29) u76 76) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1967,Z5763,Z1967,Z1967⟩,⟨Z2780,Z7152,Z2780,Z2780⟩,Z3602⟩,⟨⟨(R Z1145 u94 94),(R Z5051 u76 76),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6032,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2891,(R Z7534 u94 94),Z2891,Z2891⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4323 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5473 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u49 Z2495 49),Z6466,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3185,(R Z7851 u64 64),Z3185,Z3185⟩⟩,⟨⟨Z512,(R Z4568 u106 106),Z512,Z512⟩,⟨Z1807,(R (R Z5714 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u84 Z2661 84),(R Z6842 u92 92),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3375⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z4963 u22 22) u76 76),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z2020,Z5788,Z2020,Z2020⟩,⟨(R Z2813 u23 23),(R Z7335 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3641⟩,⟨⟨(R u87 Z1188 87),(R (R Z5247 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2232 107),Z6112,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R (R Z7651 u64 64) u92 92),Z2958,Z2958⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4366 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1607 87),(R Z5490 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2519 113),(R Z6578 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3237⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4614,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1862 u44 44),(R (R Z5730 u29 29) u93 93),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3465⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z5007 u29 29) u76 76) u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2054,Z5821,Z2054,Z2054⟩,⟨Z2834,(R (R Z7364 u16 16) u94 94),Z2834,Z2834⟩,Z3683⟩,⟨⟨(R u87 Z1229 87),(R (R Z5267 u29 29) u93 93),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2301 45),(R Z6240 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),Z7679,(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z4520 u29 29) u93 93),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1660,(R Z5506 u22 22),Z1660,Z1660⟩,⟨(R u113 Z2553 113),(R Z6670 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3297⟩,⟨⟨(R Z747 u16 16),(R Z4682 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1892 45),(R (R Z5746 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2751,(R Z7004 u94 94),Z2751,Z2751⟩,Z3545⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R Z5027 u76 76),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2076,Z5869,Z2076,Z2076⟩,⟨Z2867,(R Z7392 u16 16),Z2867,Z2867⟩,Z3758⟩,⟨⟨(R u90 (R u74 Z1341 74) 90),(R Z5299 u106 106),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6298,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7772 u94 94),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩,(R (R (R Z4080 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4218,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1404,(R Z5453 u22 22),Z1404,Z1404⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6424,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u109 Z3139 109),(R Z7822 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4545 u29 29) u93 93),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z6777 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1982,Z5767,Z1982,Z1982⟩,⟨Z2784,(R Z7172 u64 64),Z2784,Z2784⟩,Z3609⟩,⟨⟨(R u87 Z1176 87),(R Z5056 u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2177 u10 10) u44 44),Z6056,(R (R Z2177 u10 10) u44 44),(R (R Z2177 u10 10) u44 44)⟩,⟨(R u49 Z2908 49),Z7553,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4327 u22 22) u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u29 29),(R Z5477 u22 22),(R (R (R Z1543 u14 14) u22 22) u29 29),(R (R (R Z1543 u14 14) u22 22) u29 29)⟩,⟨(R u113 Z2506 113),Z6476,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u43 Z522 43),Z4580,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1827 107),(R (R Z5718 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R Z6851 u94 94),Z2665,Z2665⟩,Z3395⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z4993 u76 76),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z2032,Z5797,Z2032,Z2032⟩,⟨Z2819,(R (R Z7342 u16 16) u64 64),Z2819,Z2819⟩,Z3653⟩,⟨⟨(R u87 Z1192 87),Z5255,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2236 107),Z6124,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2973,(R Z7657 u94 94),Z2973,Z2973⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4471 u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1617,(R (R Z5494 u22 22) u106 106),Z1617,Z1617⟩,⟨(R u49 Z2523 49),(R Z6592 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3252⟩,⟨⟨(R u45 Z633 45),Z4634,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1876,(R (R Z5734 u29 29) u93 93),Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z6885 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3491⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z5011 u29 29) u76 76) u93 93),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u8 Z2058 8),Z5834,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2844,(R Z7373 u16 16),Z2844,Z2844⟩,Z3708⟩,⟨⟨(R u87 Z1236 87),Z5283,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2309 45),(R Z6248 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3033 107),(R Z7686 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z3885⟩⟩,⟨⟨⟨(R u8 Z307 8),(R (R Z4528 u29 29) u93 93),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R Z5654 u29 29) u93 93),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3301⟩,⟨⟨Z772,Z4694,Z772,Z772⟩,⟨(R u109 Z1924 109),(R (R Z5750 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2764,(R Z7030 u64 64),Z2764,Z2764⟩,Z3553⟩,⟨⟨Z1122,(R Z5033 u76 76),Z1122,Z1122⟩,⟨Z2081,Z5960,Z2081,Z2081⟩,⟨Z2871,(R (R Z7397 u16 16) u64 64),Z2871,Z2871⟩,Z3762⟩,⟨⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5303,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u45 Z2334 45),Z6356,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,(R Z7779 u94 94),Z3089,Z3089⟩,(R (R Z4098 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4116 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1366,Z5311,Z1366,Z1366⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6388,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3101 u92 92),(R Z7788 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z341,(R (R Z4534 u29 29) u93 93),Z341,Z341⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5659 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6732 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3306⟩,⟨⟨(R u78 Z806 78),Z4712,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1943,(R Z5755 u106 106),Z1943,Z1943⟩,⟨Z2773,(R Z7064 u16 16),Z2773,Z2773⟩,Z3578⟩,⟨⟨Z1131,(R Z5040 u76 76),Z1131,Z1131⟩,⟨Z2092,(R Z5996 u94 94),Z2092,Z2092⟩,⟨Z2879,(R Z7488 u64 64),Z2879,Z2879⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1411 u92 92),(R (R (R (R Z5458 u22 22) u29 29) u93 93) u106 106),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2482 u110 110),Z6438,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3165,Z7834,Z3165,Z3165⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4550 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1781 u66 66) u106 106),Z5707,(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨Z2639,(R Z6809 u94 94),Z2639,Z2639⟩,Z3325⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R (R (R Z4955 u22 22) u29 29) u76 76) u93 93),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z1993 u110 110),Z5772,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2792,(R (R Z7311 u16 16) u94 94),Z2792,Z2792⟩,Z3617⟩,⟨⟨(R u87 Z1181 87),(R Z5215 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2224 43),Z6076,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),(R Z7601 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3827⟩⟩,⟨⟨⟨Z156,(R (R Z4348 u22 22) u106 106),Z156,Z156⟩,⟨Z1582,(R (R Z5482 u22 22) u106 106),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R (R Z6536 u92 92) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3211⟩,⟨⟨(R u107 Z557 107),Z4592,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1841,(R (R Z5723 u29 29) u93 93),Z1841,Z1841⟩,⟨(R u84 Z2670 84),(R Z6862 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3434⟩,⟨⟨(R u87 Z979 87),(R Z5000 u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2047,(R Z5804 u106 106),Z2047,Z2047⟩,⟨Z2827,(R (R Z7356 u16 16) u92 92),Z2827,Z2827⟩,Z3671⟩,⟨⟨(R u87 Z1197 87),(R (R Z5260 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2241 107),Z6152,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),(R Z7672 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z3868⟩⟩,⟨⟨⟨Z247,(R (R Z4513 u29 29) u93 93),Z247,Z247⟩,⟨Z1627,(R Z5499 u22 22),Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z6640,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3263⟩,⟨⟨(R u78 Z699 78),Z4644,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1884,(R (R (R Z5739 u29 29) u93 93) u106 106),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3500⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5018 u76 76),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2063,Z5843,Z2063,Z2063⟩,⟨Z2853,(R Z7380 u16 16),Z2853,Z2853⟩,Z3716⟩,⟨⟨Z1254,Z5289,Z1254,Z1254⟩,⟨(R u109 Z2321 109),(R Z6270 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3044 107),(R Z7755 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R (R Z4062 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4196 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1383,(R Z5446 u22 22),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6406,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,(R Z7802 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4538 u29 29) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5664,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6767 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3310⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4732,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1964,Z5759,Z1964,Z1964⟩,⟨Z2777,(R Z7117 u64 64),Z2777,Z2777⟩,Z3598⟩,⟨⟨Z1140,(R (R Z5045 u76 76) u106 106),Z1140,Z1140⟩,⟨(R Z2099 u72 72),Z6016,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2886,(R Z7511 u64 64),Z2886,Z2886⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1423,(R (R (R Z5462 u22 22) u29 29) u93 93),Z1423,Z1423⟩,⟨(R u49 Z2490 49),(R Z6456 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3181 u64 64),Z7843,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4558,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u43 Z1792 43),(R (R (R Z5711 u29 29) u93 93) u106 106),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2652 u20 20),Z6823,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3337⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R (R Z4960 u22 22) u76 76) u106 106),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2015,(R Z5778 u106 106),Z2015,Z2015⟩,⟨Z2804,(R (R Z7331 u16 16) u64 64),Z2804,Z2804⟩,Z3632⟩,⟨⟨(R u87 Z1185 87),(R Z5219 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2228 107),Z6096,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2949,(R Z7632 u64 64),Z2949,Z2949⟩,Z3831⟩⟩,⟨⟨⟨Z194,(R Z4356 u22 22),Z194,Z194⟩,⟨Z1604,(R Z5486 u22 22),Z1604,Z1604⟩,⟨(R u113 Z2516 113),(R Z6560 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4608,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨Z1856,(R (R Z5727 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u84 Z2674 84),Z6870,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3460⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5004 u29 29) u76 76) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2051,Z5818,Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3677⟩,⟨⟨(R u8 Z1221 8),(R (R Z5264 u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6234 u16 16),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u43 Z3005 43),Z7676,(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z3876⟩⟩,⟨⟨⟨(R u78 Z281 78),(R (R Z4517 u29 29) u93 93),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5503 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3294⟩,⟨⟨Z724,Z4660,Z724,Z724⟩,⟨Z1888,(R (R Z5743 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2742,(R Z6973 u94 94),Z2742,Z2742⟩,Z3519⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5022 u76 76),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u8 Z2067 8),(R Z5857 u106 106),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2864 u64 64),(R (R Z7387 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3724⟩,⟨⟨(R (R Z1279 u26 26) u29 29),Z5295,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 Z2325 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,(R (R Z7765 u64 64) u92 92),Z3061,Z3061⟩,(R (R (R Z4077 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4211 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1398,(R Z5450 u22 22),Z1398,Z1398⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6416 u94 94),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u45 Z3117 45),(R Z7811 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4542 u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1746,Z5684,Z1746,Z1746⟩,⟨(R u113 Z2605 113),(R Z6772 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3314⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4928 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1969,Z5764,Z1969,Z1969⟩,⟨Z2781,Z7159,Z2781,Z2781⟩,Z3604⟩,⟨⟨(R Z1146 u94 94),(R Z5053 u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6044,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2892,(R Z7535 u94 94),Z2892,Z2892⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4324 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1436 u26 26),(R Z5474 u22 22),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u49 Z2496 49),Z6468,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3186⟩,⟨⟨(R u43 Z516 43),Z4572,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u107 Z1815 107),(R (R Z5715 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R Z6848 u94 94),Z2662,Z2662⟩,Z3378⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z4964 u22 22) u76 76),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z2021,Z5789,Z2021,Z2021⟩,⟨Z2815,(R Z7337 u16 16),Z2815,Z2815⟩,Z3644⟩,⟨⟨(R u87 Z1189 87),Z5248,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2233 107),Z6116,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R Z7654 u94 94),Z2960,Z2960⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4368 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1608,(R Z5491 u22 22),Z1608,Z1608⟩,⟨(R u113 Z2520 113),(R Z6580 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3238⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4616,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R Z1863 u44 44),(R (R Z5731 u29 29) u93 93),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u49 Z2688 49),(R Z6877 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3467⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z5008 u29 29) u76 76) u93 93),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2055,Z5828,Z2055,Z2055⟩,⟨Z2840,(R (R Z7365 u16 16) u94 94),Z2840,Z2840⟩,Z3684⟩,⟨⟨(R u87 Z1231 87),(R Z5279 u106 106),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z2306 45),(R Z6242 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),(R Z7681 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z3882⟩⟩,⟨⟨⟨Z300,(R (R Z4522 u29 29) u93 93),Z300,Z300⟩,⟨Z1661,(R Z5507 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3298⟩,⟨⟨(R Z748 u16 16),(R Z4684 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1898 45),(R (R Z5747 u29 29) u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2756 u22 22),(R Z7005 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3546⟩,⟨⟨(R u87 Z1071 87),(R Z5028 u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2077,Z5870,Z2077,Z2077⟩,⟨Z2868,(R Z7393 u16 16),Z2868,Z2868⟩,Z3759⟩,⟨⟨(R u90 Z1342 90),(R Z5300 u106 106),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2330 45),Z6304,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3076 u44 44),(R Z7776 u94 94),(R Z3076 u44 44),(R Z3076 u44 44)⟩,(R Z4086 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4220,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1407 u92 92),(R (R (R Z5454 u22 22) u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2478,Z6428,Z2478,Z2478⟩,⟨(R u109 Z3143 109),(R Z7826 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4546 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1755,(R Z5694 u106 106),Z1755,Z1755⟩,⟨Z2626,(R (R Z6778 u16 16) u64 64),Z2626,Z2626⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4934 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1985,(R Z5768 u106 106),Z1985,Z1985⟩,⟨Z2786,(R (R Z7298 u16 16) u94 94),Z2786,Z2786⟩,Z3613⟩,⟨⟨(R u87 Z1177 87),(R Z5210 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2178 u10 10) u44 44),(R Z6064 u92 92),(R (R Z2178 u10 10) u44 44),(R (R Z2178 u10 10) u44 44)⟩,⟨Z2916,(R Z7569 u94 94),Z2916,Z2916⟩,Z3821⟩⟩,⟨⟨⟨Z139,(R (R (R Z4328 u22 22) u29 29) u93 93),Z139,Z139⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5478 u22 22),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2507 113),Z6480,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u43 Z525 43),Z4582,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1828 107),(R (R (R Z5719 u29 29) u93 93) u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R Z6852 u94 94),Z2666,Z2666⟩,Z3397⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z4994 u76 76),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2038,Z5798,Z2038,Z2038⟩,⟨(R u87 Z2820 87),(R Z7349 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3654⟩,⟨⟨(R u87 Z1193 87),Z5256,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2237 107),(R Z6132 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2976 90),(R (R Z7659 u64 64) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4472 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1618 87),(R (R Z5495 u22 22) u106 106),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3258⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4636,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1877,(R (R Z5735 u29 29) u93 93),Z1877,Z1877⟩,⟨(R u113 Z2713 113),(R Z6892 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3493⟩,⟨⟨(R u84 Z1034 84),(R Z5013 u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u8 Z2059 8),Z5835,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2846,(R Z7374 u16 16),Z2846,Z2846⟩,Z3710⟩,⟨⟨(R u84 Z1238 84),Z5284,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2310 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3035 107),(R Z7687 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z3886⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R (R Z4529 u29 29) u93 93) u106 106),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1674 u92 92) u94 94),(R (R Z5655 u29 29) u93 93),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u113 Z2558 113),(R Z6715 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3302⟩,⟨⟨Z773,Z4696,Z773,Z773⟩,⟨(R u109 Z1925 109),(R (R Z5751 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R Z7036 u64 64),Z2768,Z2768⟩,Z3555⟩,⟨⟨Z1124,(R Z5034 u76 76),Z1124,Z1124⟩,⟨Z2083,(R Z5966 u16 16),Z2083,Z2083⟩,⟨Z2872,(R Z7410 u64 64),Z2872,Z2872⟩,Z3763⟩,⟨⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R Z6364 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3090,(R Z7782 u94 94),Z3090,Z3090⟩,(R (R Z4100 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4193 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1367,Z5312,Z1367,Z1367⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6392,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3102 u92 92),(R (R Z7790 u64 64) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4535 u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5660 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6739 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3307⟩,⟨⟨(R u78 Z807 78),Z4716,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1949,Z5756,Z1949,Z1949⟩,⟨Z2774,(R (R Z7067 u16 16) u64 64),Z2774,Z2774⟩,Z3579⟩,⟨⟨Z1133,(R Z5041 u76 76),Z1133,Z1133⟩,⟨Z2096,Z6000,Z2096,Z2096⟩,⟨Z2880,(R Z7492 u94 94),Z2880,Z2880⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,(R (R (R Z5459 u22 22) u29 29) u93 93),Z1412,Z1412⟩,⟨(R Z2483 u110 110),Z6440,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3176,(R Z7836 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4551 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1782 u66 66) u106 106),(R (R Z5708 u29 29) u93 93),(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,Z3327⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4957 u22 22) u76 76),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1994 u110 110),Z5773,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2793,(R Z7316 u16 16),Z2793,Z2793⟩,Z3618⟩,⟨⟨(R u87 Z1182 87),(R (R Z5216 u22 22) u106 106),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R u43 Z2225 43) u44 44),Z6080,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨Z2942,(R Z7602 u94 94),Z2942,Z2942⟩,Z3828⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4350 u22 22),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1591,(R Z5483 u22 22),Z1591,Z1591⟩,⟨(R u113 Z2512 113),(R Z6540 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3226⟩,⟨⟨(R u107 Z558 107),(R Z4598 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1849,(R (R Z5724 u29 29) u93 93),Z1849,Z1849⟩,⟨Z2671,Z6863,Z2671,Z2671⟩,Z3436⟩,⟨⟨(R u87 Z980 87),(R Z5001 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2048,(R Z5806 u106 106),Z2048,Z2048⟩,⟨(R u87 Z2828 87),(R (R Z7357 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3672⟩,⟨⟨(R u87 Z1198 87),(R (R Z5261 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2273 107),Z6156,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2990 90),Z7673,(R u90 Z2990 90),(R u90 Z2990 90)⟩,Z3873⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z4514 u29 29) u93 93),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1630,(R Z5500 u22 22),Z1630,Z1630⟩,⟨(R u49 Z2530 49),Z6648,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3291⟩,⟨⟨(R u78 (R u74 Z702 74) 78),Z4648,(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨Z1885,(R (R (R Z5740 u29 29) u93 93) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2726 113),(R Z6926 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3501⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z5019 u76 76),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u8 Z2064 8),Z5847,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,(R (R Z7382 u16 16) u64 64),Z2856,Z2856⟩,Z3718⟩,⟨⟨(R (R Z1275 u26 26) u29 29),Z5290,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u109 Z2322 109),(R Z6272 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3045 107),(R Z7757 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R Z4063 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4206,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1384,(R Z5447 u22 22),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3108 45),Z7805,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4539 u29 29) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1731,(R Z5674 u106 106),Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3311⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4922 u22 22) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1965,Z5760,Z1965,Z1965⟩,⟨Z2778,(R Z7131 u92 92),Z2778,Z2778⟩,Z3599⟩,⟨⟨(R Z1142 u94 94),(R (R Z5046 u76 76) u106 106),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2100 u72 72),Z6020,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2888,(R Z7532 u94 94),Z2888,Z2888⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4321 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1432,(R (R (R Z5463 u22 22) u29 29) u93 93),Z1432,Z1432⟩,⟨(R u49 Z2491 49),(R Z6460 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3182 u64 64),(R Z7847 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4560,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z5712 u29 29) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2659,(R Z6828 u64 64),Z2659,Z2659⟩,Z3339⟩,⟨⟨(R u90 Z927 90),(R (R Z4961 u22 22) u76 76),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2017,Z5779,Z2017,Z2017⟩,⟨(R Z2809 u23 23),(R (R Z7333 u16 16) u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3635⟩,⟨⟨(R u87 Z1186 87),(R Z5220 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2229 107),(R Z6100 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,(R Z7646 u92 92),Z2952,Z2952⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4357 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1605,(R Z5487 u22 22),Z1605,Z1605⟩,⟨(R u113 Z2517 113),(R Z6562 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4610,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R Z1858 u44 44),(R (R Z5728 u29 29) u93 93),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨Z2675,Z6871,Z2675,Z2675⟩,Z3463⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5005 u29 29) u76 76) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2052,Z5819,Z2052,Z2052⟩,⟨(R u87 Z2832 87),(R (R Z7362 u16 16) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3680⟩,⟨⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5265 u29 29) u93 93),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u45 Z2299 45),(R Z6236 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7677 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z3878⟩⟩,⟨⟨⟨(R u78 Z282 78),(R (R Z4518 u29 29) u93 93),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5504 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3295⟩,⟨⟨Z738,(R Z4676 u106 106),Z738,Z738⟩,⟨Z1889,(R (R Z5744 u29 29) u93 93),Z1889,Z1889⟩,⟨Z2746,(R Z6981 u64 64),Z2746,Z2746⟩,Z3521⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5023 u76 76) u106 106),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u8 Z2068 8),(R Z5859 u106 106),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2865 u64 64),(R Z7388 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3735⟩,⟨⟨(R u90 Z1284 90),Z5297,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 Z2326 109),(R (R Z6291 u16 16) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R Z7766 u92 92),Z3067,Z3067⟩,(R (R (R Z4078 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4212 u29 29) u93 93),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1399,(R Z5451 u22 22),Z1399,Z1399⟩,⟨(R (R Z2457 u16 16) u44 44),Z6418,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u109 Z3134 109),(R Z7816 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4543 u29 29) u93 93),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1748,Z5685,Z1748,Z1748⟩,⟨(R u113 Z2614 113),(R Z6773 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3315⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1973,Z5765,Z1973,Z1973⟩,⟨Z2782,Z7160,Z2782,Z2782⟩,Z3606⟩,⟨⟨(R Z1147 u94 94),(R Z5054 u76 76),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6048,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,(R Z7536 u94 94),Z2893,Z2893⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4325 u22 22) u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R Z5475 u22 22) u106 106),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2499 49),Z6470,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3189⟩,⟨⟨(R u43 Z519 43),Z4576,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1818 107),(R (R Z5716 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2663 84),(R Z6849 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3392⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z4965 u22 22) u76 76),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2022,Z5792,Z2022,Z2022⟩,⟨(R u87 Z2817 87),(R Z7339 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3651⟩,⟨⟨(R u87 Z1190 87),Z5249,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2234 107),Z6118,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,(R Z7655 u94 94),Z2963,Z2963⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4469 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1615 87),(R Z5492 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2521 113),(R Z6586 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3239⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨Z1866,(R (R (R Z5732 u29 29) u93 93) u106 106),Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R Z6880 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3488⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z5009 u29 29) u76 76) u93 93),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u8 Z2056 8),Z5831,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,(R (R Z7366 u16 16) u94 94),Z2841,Z2841⟩,Z3688⟩,⟨⟨(R u87 (R u84 Z1232 84) 87),Z5280,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u45 Z2307 45),(R Z6244 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3028 107),Z7682,(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z3883⟩⟩,⟨⟨⟨(R u8 Z302 8),(R (R Z4524 u29 29) u93 93),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1671,(R Z5508 u22 22),Z1671,Z1671⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3299⟩,⟨⟨(R Z749 u16 16),(R Z4688 u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u45 Z1904 45),(R (R Z5748 u29 29) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2757 u22 22),(R Z7006 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3547⟩,⟨⟨(R u87 Z1072 87),(R Z5029 u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2078,Z5906,Z2078,Z2078⟩,⟨Z2869,(R (R Z7394 u16 16) u64 64),Z2869,Z2869⟩,Z3760⟩,⟨⟨(R u90 (R u74 Z1343 74) 90),(R Z5301 u106 106),(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,⟨(R u45 Z2331 45),Z6350,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7777 u94 94),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1408 u92 92),(R (R (R Z5455 u22 22) u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2479,Z6430,Z2479,Z2479⟩,⟨(R u109 Z3145 109),(R Z7829 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4547 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1769,(R Z5697 u106 106),Z1769,Z1769⟩,⟨Z2628,Z6787,Z2628,Z2628⟩,Z3320⟩,⟨⟨Z883,(R Z4935 u76 76),Z883,Z883⟩,⟨Z1988,Z5769,Z1988,Z1988⟩,⟨Z2787,(R Z7303 u16 16),Z2787,Z2787⟩,Z3614⟩,⟨⟨(R u87 Z1178 87),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2221 43),(R Z6068 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R Z7598 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4334 u22 22),Z141,Z141⟩,⟨Z1572,(R Z5479 u22 22),Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6484,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u43 Z530 43),Z4584,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1833,(R (R Z5720 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u84 Z2667 84),(R Z6853 u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3399⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z4995 u76 76),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2043,Z5800,Z2043,Z2043⟩,⟨Z2821,(R (R (R Z7353 u16 16) u92 92) u94 94),Z2821,Z2821⟩,Z3656⟩,⟨⟨(R u87 Z1194 87),Z5257,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2238 107),(R Z6136 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2979 90),Z7661,(R u90 Z2979 90),(R u90 Z2979 90)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1621 u93 93),(R (R Z5496 u22 22) u106 106),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3260⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4638,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1878,(R (R Z5736 u29 29) u93 93),Z1878,Z1878⟩,⟨(R u113 Z2714 113),(R Z6900 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3495⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z5014 u76 76),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2060,Z5837,Z2060,Z2060⟩,⟨Z2847,(R Z7377 u16 16),Z2847,Z2847⟩,Z3712⟩,⟨⟨(R u84 Z1240 84),Z5285,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z2311 45),(R (R Z6260 u16 16) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),(R (R Z7737 u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z3930 u29 29) u93 93)⟩⟩,⟨⟨⟨Z315,(R (R (R Z4530 u29 29) u93 93) u106 106),Z315,Z315⟩,⟨(R Z1676 u92 92),(R (R Z5656 u29 29) u93 93),(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨Z2575,(R Z6722 u94 94),Z2575,Z2575⟩,Z3303⟩,⟨⟨Z774,Z4700,Z774,Z774⟩,⟨(R u109 Z1930 109),(R (R Z5752 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2769,(R Z7056 u16 16),Z2769,Z2769⟩,Z3557⟩,⟨⟨Z1125,(R Z5035 u76 76),Z1125,Z1125⟩,⟨Z2086,Z5978,Z2086,Z2086⟩,⟨Z2874,(R Z7433 u64 64),Z2874,Z2874⟩,Z3764⟩,⟨⟨Z1361,Z5307,Z1361,Z1361⟩,⟨(R u45 Z2337 45),(R Z6368 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3095,(R Z7783 u94 94),Z3095,Z3095⟩,(R Z4108 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28379 ok28379)
