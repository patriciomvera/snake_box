import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30161 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 878300893987373086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 9297996775047603634216) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 846767998537875464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 1098981674580869162) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 1135019269370642508) (lf 1006739467) (lf 1006739467)) (node (lf 532529) (lf 927843784262795322) (lf 532529) (lf 532529)) (node (lf 114912791167120) (lf 846774595876175884) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436586065756268) (lf 8781713142954398154832) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 79724190736521) (lf 7600977371862391160848) (lf 79724190736521) (lf 79724190736521)) (node (lf 105016045559963) (lf 950352989259120652) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056403) (lf 1062930883168108564) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 837756402512576650) (lf 112156629106716) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630403) (lf 116009885696042) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 747687701855387684) (lf 15638241445) (lf 15638241445)) (lf 3408241))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 9371900844932887904296) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306960629901) (lf 1044938476770623496) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657385143260282928) (lf 104466221613104) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1946296333) (lf 711647907975233552) (lf 1946296333) (lf 1946296333)) (node (lf 8929061900174174208146) (lf 7822338327135587500096) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704470204565) (lf 103364831592462) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 10134659219) (lf 900806791724777500) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 116009483894820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 90170691354660) (lf 8389369885) (lf 8389369885)) (lf 3244351)) (node (node (lf 105014166282383) (lf 7527028273677414498334) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 122609505796144) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 801730897383931940) (lf 15503777959) (lf 15503777959)) (lf 3473789))) (node (node (node (lf 13221601413) (lf 954870335466537012) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 9298023803242437673012) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 8707529812508821061644) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 1062947375842525234) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43432789794823) (lf 7822131135164449013776) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322573477) (lf 1144024264971386952) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 855771900063236116) (lf 1777815) (lf 1777815)) (lf 3195139)) (node (node (lf 98966046916740) (lf 837768490630152220) (lf 98966046916740) (lf 98966046916740)) (node (lf 1432213954964701214) (lf 129757338665068) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1585320401457315920) (lf 10737877040) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375433)) (node (node (lf 352291) (lf 837756398552432670) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 129756533588076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 1062952877159186468) (lf 16040960235) (lf 16040960235)) (lf 878304191582781456))) (node (node (node (lf 4899086345) (lf 1144021520219095098) (lf 4899086345) (lf 4899086345)) (node (lf 12819194023) (lf 1144013269855109172) (lf 12819194023) (lf 12819194023)) (node (lf 5436465169) (lf 846766899294666764) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 1099008059235991608) (lf 2056315) (lf 2056315))) (node (node (lf 7600770206283894702214) (lf 9371756716550672252944) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11946737814) (lf 1144052852273938528) (lf 11946737814) (lf 11946737814)) (node (lf 761931) (lf 846770198366470164) (lf 761931) (lf 761931)) (lf 3293461)) (node (node (lf 1261038683465875464) (lf 1144016568389681180) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2089151) (lf 1044951123033391140) (lf 2089151) (lf 2089151)) (node (lf 1990819) (lf 134151156957240) (lf 1990819) (lf 1990819)) (lf 3539291)) (node (node (lf 1026919682161262724) (lf 954849988864278558) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443753096) (lf 666607514862911496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127590605) (lf 93462246850602) (lf 139104127590605) (lf 139104127590605)) (lf 107214866432028)))) (node (node (node (node (lf 1335429) (lf 878307491057238046) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 7600923341861002149928) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 74770549178376) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976937) (lf 9003074050948594499626) (lf 7449976937) (lf 7449976937))) (node (node (lf 11476770955) (lf 1135020368882270286) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 9298113878533520130106) (lf 4362477585) (lf 4362477585)) (node (lf 679955) (lf 1062926485121597452) (lf 679955) (lf 679955)) (lf 16980599021)) (node (node (lf 114909770817679) (lf 927820694518611984) (lf 114909770817679) (lf 114909770817679)) (node (lf 103916399583387) (lf 1098994316951322636) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056347) (lf 882808890990297108) (lf 2056347) (lf 2056347)) (lf 3162407)) (node (node (lf 1279072873654468620) (lf 113256140750876) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 950373881993625642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 6567806592340562624548) (lf 16443547845) (lf 16443547845)) (lf 3506545))) (node (node (node (lf 4630585349) (lf 900827139132686376) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 7084387492795500675124) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132620) (lf 7674728314962298044424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 129754989428784) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000833945388945089052676) (lf 864770297587531792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 927847082797678656) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 103363622862862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884494345342271550)) (node (node (lf 12013723795) (lf 1134993975837704220) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472885) (lf 122606956314666) (lf 139101174472885) (lf 139101174472885)) (node (lf 138553297895628) (lf 1044925284241702948) (lf 138553297895628) (lf 138553297895628)) (lf 3408193)) (node (node (lf 8191210140627843104918) (lf 6862999530218191224862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 134154579509296) (lf 15503843527) (lf 15503843527)) (node (lf 7047028777) (lf 8707664933691781955620) (lf 7047028777) (lf 7047028777)) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 1135014320561684532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686629) (lf 900818887963639860) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125297806) (lf 87970325856268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443547829) (lf 9003074055346641010738) (lf 16443547829) (lf 16443547829))) (node (node (lf 87420906365067) (lf 7084306408210998558736) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 954875277631717452) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 1098966279941685268) (lf 1630359) (lf 1630359)) (lf 3547567)) (node (node (lf 954862087049461892) (lf 927840484519739420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117051) (lf 1004393987374891044) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925349) (lf 114359947362352) (lf 1925349) (lf 1925349)) (lf 3391821)) (node (node (lf 1400995) (lf 7527136360068471586846) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 134154580099188) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 8560226089090658467876) (lf 16846282987) (lf 16846282987)) (lf 954852740864573456))) (node (node (node (lf 110510650499207) (lf 954870336271843392) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583339) (lf 7600923351756606799930) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 6567806579146423091212) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114833147) (lf 1044942878306795588) (lf 17114833147) (lf 17114833147))) (node (node (lf 44531361898509) (lf 837748701971038224) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 122604673695752) (lf 4362543157) (lf 4362543157)) (node (lf 614427) (lf 801722100888240148) (lf 614427) (lf 614427)) (lf 3522841)) (node (node (lf 1261056277933621256) (lf 954868679756480540) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 35738356228145) (lf 1071972720797663268) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 127555966599272) (lf 7852597349) (lf 7852597349)) (lf 3440993)) (node (node (lf 10847144904496058220550) (lf 1144001175227203614) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 87970057420808) (lf 13893214411) (lf 13893214411)) (node (lf 138554371817676) (lf 846774597889441834) (lf 138554371817676) (lf 138554371817676)) (lf 112163272884252)))) (node (node (node (node (lf 1335431) (lf 954849988058570782) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 9371810772940340330536) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 1044909887320358920) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 1098976173398310960) (lf 7449944113) (lf 7449944113))) (node (node (lf 13624270987) (lf 1135023665269669972) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 9372080998813587701818) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 936852085981970444) (lf 1728659) (lf 1728659)) (lf 16980549853)) (node (node (lf 114909770817673) (lf 9371900831738748370960) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001528610987) (lf 116009215361044) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 1071960075340202004) (lf 6510321741) (lf 6510321741)) (lf 3424553)) (node (node (lf 10551960965571011592206) (lf 1144030862041055260) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 1098994318964588586) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 9002776810074652622884) (lf 7449944167) (lf 7449944167)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1135014319756378152) (lf 4630683653) (lf 4630683653)) (node (lf 92919873962120) (lf 837768493180338228) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556239) (lf 720654015100207116) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 1062963868517138480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918813498284261508) (lf 954842291477118992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 9371900858127027437632) (lf 31339638464533) (lf 31339638464533)) (node (lf 729111) (lf 8707800029585975410702) (lf 729111) (lf 729111)) (lf 1148555359906676926)) (node (node (lf 1946329093) (lf 864783491727163420) (lf 1946329093) (lf 1946329093)) (node (lf 138551150198964) (lf 14966587448) (lf 138551150198964) (lf 138551150198964)) (node (lf 778271) (lf 1062940782262845478) (lf 778271) (lf 778271)) (lf 3522881)) (node (node (lf 106113677910161) (lf 810734800788160542) (lf 106113677910161) (lf 106113677910161)) (node (lf 1646665) (lf 1099000916571226162) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 936838887815708708) (lf 128108608430249) (lf 128108608430249)) (lf 3539327))) (node (node (node (lf 9597689991) (lf 900827140340645946) (lf 9597689991) (lf 9597689991)) (node (lf 7315218469) (lf 9371864822732938641460) (lf 7315218469) (lf 7315218469)) (node (lf 44535523156041) (lf 936836692819181580) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 127555966140472) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731956871) (lf 9297915697060171284496) (lf 9731956871) (lf 9731956871)) (node (lf 1098977826827436180) (lf 1144026463994642508) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 738671706507608084) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 253975) (lf 1144013269854748700) (lf 253975) (lf 253975)) (node (lf 140200686117023) (lf 122606552743972) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 134151156957232) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 900806793335734302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 1099008065611399276) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 103365233475622) (lf 15772246187) (lf 15772246187)) (lf 1135014318145765392))) (node (node (node (lf 110512261111941) (lf 1135014321366990912) (lf 110512261111941) (lf 110512261111941)) (node (lf 104465014505614) (lf 9371810782835944980538) (lf 104465014505614) (lf 104465014505614)) (node (lf 5436416017) (lf 9002776796880513089548) (lf 5436416017) (lf 5436416017)) (node (lf 17114816755) (lf 1062963873886077008) (lf 17114816755) (lf 17114816755))) (node (node (lf 26939175837705) (lf 7527136352371890192400) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 950373879711924232) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 1098959680723877908) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 1946378251) (lf 918844280247222300) (lf 1946378251) (lf 1946378251)) (node (lf 175926222979120) (lf 122606686961702) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315693637) (lf 1071961175657136190) (lf 7315693637) (lf 7315693637)) (lf 3539297)) (node (node (lf 15503532199) (lf 7527082322370501181480) (lf 15503532199) (lf 15503532199)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 1044928579018096682) (lf 7449960527) (lf 7449960527)) (lf 116553870237724)))) (node (node (node (node (lf 1597579) (lf 89620801650718) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 7822347321140702724136) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 936823494652919816) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 127550328602672) (lf 7315529777) (lf 7315529777))) (node (node (lf 1155085) (lf 138551552344160) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 900825485033406528) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 1098981672567603212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980353213)) (node (node (lf 936836693155233932) (lf 756691601501437980) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150620029098) (lf 950352989795991572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 9003074038853966594068) (lf 8389369941) (lf 8389369941)) (lf 3178809)) (node (node (lf 86441664369572064459407374) (lf 6641584558137745408030) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 14161510448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1044925280483147812) (lf 15638257863) (lf 15638257863)) (lf 3375485))) (node (node (node (lf 11074084997) (lf 878304193998700596) (lf 11074084997) (lf 11074084997)) (node (lf 127554691563656) (lf 7527136372163099492404) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929432590) (lf 666609713886167052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101521842143284) (lf 1099005860212703280) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 112159850864772) (lf 6641539514444890226704) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996995749) (lf 7600977402648716738632) (lf 103915996995749) (lf 103915996995749)) (node (lf 974871) (lf 87970862727188) (lf 974871) (lf 974871)) (lf 2072769)) (node (node (lf 46732801187861) (lf 954855485616750620) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 14966816928) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 936842191719497770) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227973)) (node (node (lf 105563922088080) (lf 7379535385880762466334) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729259970569) (lf 116011631607876) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 855787294299766820) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 734173610343907344))) (node (node (node (lf 13355835527) (lf 107214866743354) (lf 13355835527) (lf 13355835527)) (node (lf 7315267597) (lf 954862083492184116) (lf 7315267597) (lf 7315267597)) (node (lf 53331750412361) (lf 6272631652368769122316) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007273) (lf 1044949469739221048) (lf 2007273) (lf 2007273))) (node (node (lf 13892722831) (lf 7600869285471334072336) (lf 13892722831) (lf 13892722831)) (node (lf 12819259543) (lf 9372081009808703979598) (lf 12819259543) (lf 12819259543)) (node (lf 729161) (lf 9002749779680795328532) (lf 729161) (lf 729161)) (lf 3457297)) (node (node (lf 10671546503) (lf 927843783054671900) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 122606552809508) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 12617777208) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 810740302977712260) (lf 9371864810638310735902) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7969930299079227113608) (lf 846753704886501384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1024109) (lf 103365233541158) (lf 1024109) (lf 1024109)) (lf 107213658325020))) (node (node (node (lf 7379454313395251101828) (lf 1135017070347386952) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635749518) (lf 7822338323837052616762) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858284177) (lf 1062926485121531916) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846250171) (lf 1071986466303623276) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389073414974177288) (lf 9298023783451228373008) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104749883086422042) (lf 950340894631034892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827019) (lf 9002812830075578630164) (lf 1827019) (lf 1827019)) (lf 3408159)) (node (node (lf 10671579275) (lf 1135017065582231580) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304800) (lf 1062965521677123622) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 1071984265401319528) (lf 6778560549) (lf 6778560549)) (lf 3309929)) (node (node (lf 1892519) (lf 7084387486198430908456) (lf 1892519) (lf 1892519)) (node (lf 44535388872717) (lf 7674584199774221926408) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 936852087995236394) (lf 140203773485263) (lf 140203773485263)) (lf 138549404860444))))) (node (node (node (node (node (lf 1106053) (lf 837759151492251678) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 9371783751342576058408) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 8560036922513145774088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 7674728333653995716650) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 1144026468625399884) (lf 2885804043) (lf 2885804043)) (node (lf 401425) (lf 9298086856935755857978) (lf 401425) (lf 401425)) (node (lf 114912656949392) (lf 8707664920497642422284) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711436586065756252) (lf 8781713156148537688168) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 88520417992845) (lf 918813495263854608) (lf 88520417992845) (lf 88520417992845)) (node (lf 103916399648939) (lf 116007872430092) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 1071938082557067284) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 1279038238836817932) (lf 1135019264605519900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 116011094589482) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 846768000416923684) (lf 16443613413) (lf 16443613413)) (lf 3441009))) (node (node (node (lf 872488965) (lf 1144003926154002462) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1134999473396383784) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132676) (lf 1062952875280138248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385142991847472) (lf 107764756545584) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 42333143965709) (lf 756683904920027152) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 918839883542921280) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 936836692953399310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544902529118)) (node (node (lf 10403094675) (lf 918821190502694940) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187765) (lf 122606553661476) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832804045) (lf 103365100175396) (lf 14832804045) (lf 14832804045)) (lf 3277119)) (node (node (lf 87421577519247) (lf 756691605259616286) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893181639) (lf 127557509644336) (lf 13893181639) (lf 13893181639)) (node (lf 1071984270166769830) (lf 846774597486788644) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3506557))) (node (node (node (lf 11074183301) (lf 98966986031156) (lf 11074183301) (lf 11074183301)) (node (lf 15772115115) (lf 9371810779537410097204) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 9002677717688710758412) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549845) (lf 1098976173398360114) (lf 16980549845) (lf 16980549845))) (node (node (lf 9961376916589078724614) (lf 711647912404434960) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915996881045) (lf 9372081006510169096264) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 936836693356052500) (lf 1728711) (lf 1728711)) (lf 3227907)) (node (node (lf 116558232961156) (lf 864790088797028380) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575611) (lf 134154579869812) (lf 12953575611) (lf 12953575611)) (node (lf 942183) (lf 12617777200) (lf 942183) (lf 942183)) (lf 3408201)) (node (node (lf 417827) (lf 9297996769550045495326) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 129757338894444) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 1098981674178215972) (lf 16846266603) (lf 16846266603)) (lf 878307490117713936))) (node (node (node (lf 4899282953) (lf 900827140743299136) (lf 4899282953) (lf 4899282953)) (node (lf 11476983951) (lf 9372080995515052818484) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 8707601870102859120652) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523849851) (lf 1062953978281427006) (lf 8523849851) (lf 8523849851))) (node (node (lf 1187857) (lf 7084387473004291375120) (lf 1187857) (lf 1187857)) (node (lf 12752044182) (lf 122606285029384) (lf 12752044182) (lf 12752044182)) (node (lf 1007709) (lf 8560054943508725055508) (lf 1007709) (lf 1007709)) (lf 3375385)) (node (node (lf 1261056275651919880) (lf 900825483422728220) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325151) (lf 1044957720103157796) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 104466222415934) (lf 1597603) (lf 1597603)) (lf 3318163)) (node (node (lf 1368103) (lf 9298113863140357341214) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 846758102933078024) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 103365501911082) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 105564055535644)))) (node (node (node (node (lf 1597573) (lf 900827138461597726) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 7822284270745919422504) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871749) (lf 103363220209672) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 97860293378096) (lf 7449976913) (lf 7449976913))) (node (node (lf 13624254603) (lf 1144027568137027662) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 9371900854828492554298) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1098955282677432332) (lf 1745107) (lf 1745107)) (lf 16980598973)) (node (node (lf 88520417976457) (lf 9298086833846011674640) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001394393259) (lf 122606285078542) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956932425629850) (lf 936852086518841364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 1135020364117164060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 1044951123436044330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 765702100364902436) (lf 16443547813) (lf 16443547813)) (lf 3178869))) (node (node (node (lf 1409392645) (lf 918841537642201128) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 7379535397975390371892) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 8707800026287440527368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315699) (lf 130854501072944) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787531) (lf 900799095143366672) (lf 112709673787531) (lf 112709673787531)) (node (lf 29140480991253) (lf 9298086860234290741312) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1062927584633159694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816751)) (node (node (lf 12013756563) (lf 1144001175226662940) (lf 12013756563) (lf 12013756563)) (node (lf 105565801365684) (lf 14966587440) (lf 105565801365684) (lf 105565801365684)) (node (lf 794719) (lf 1062939682751217700) (lf 794719) (lf 794719)) (lf 3440961)) (node (node (lf 8191210140627843104910) (lf 7084360459103108497438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 116011094655026) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 8781451909986754379812) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408255))) (node (node (node (lf 1006706695) (lf 1144021519816441908) (lf 1006706695) (lf 1006706695)) (node (lf 3288686605) (lf 9298059832039456702516) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092566125265038) (lf 801728703997820940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443416757) (lf 104466221613112) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731956875) (lf 7527028265980833103888) (lf 9731956875) (lf 9731956875)) (node (lf 846776247694688404) (lf 9298113888429124780108) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917878626533526) (lf 6272631656766815633428) (lf 999917878626533526) (lf 999917878626533526)) (lf 3178761)) (node (node (lf 116560313360516) (lf 954862082686615580) (lf 116560313360516) (lf 116560313360516)) (node (lf 1581247) (lf 950352990869733412) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 127554087092272) (lf 1990885) (lf 1990885)) (lf 3457357)) (node (node (lf 1466531) (lf 7822284265248361283614) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 134155385405556) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 9002947946860493013028) (lf 16040943819) (lf 16040943819)) (lf 954870333050617872))) (node (node (node (lf 110512261111943) (lf 105564055797824) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 7822284280641524072506) (lf 16040419471) (lf 16040419471)) (node (lf 5436448785) (lf 765688906225369100) (lf 5436448785) (lf 5436448785)) (node (lf 16980599027) (lf 1062957276816310340) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175854089) (lf 9297996761853464100880) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 116007603994632) (lf 3825639465) (lf 3825639465)) (node (lf 1007643) (lf 81367618945044) (lf 1007643) (lf 1007643)) (lf 3375389)) (node (node (lf 1269787) (lf 105559559241756) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 1098994318561935396) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 129754989854828) (lf 7047258181) (lf 7047258181)) (lf 3473761)) (node (node (lf 10847144904496058220550) (lf 9372080983420424912926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772262603) (lf 103364831543304) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 8707664936990316838954) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 113262784528412)))) (node (node (node (node (lf 1597575) (lf 954849988058832926) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 900812290893873192) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724033677) (lf 1098953083654111240) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 12616925232) (lf 7449747505) (lf 7449747505))) (node (node (lf 11476885643) (lf 1135023667417153620) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 7527172407557188288576) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1044938477039058956) (lf 1744981) (lf 1744981)) (lf 16980549821)) (node (node (lf 720655664502898824) (lf 1134986279256850448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 122606285127700) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 1098981673104474132) (lf 8389402717) (lf 8389402717)) (lf 3260715)) (node (node (lf 10551960982613777399830) (lf 138546787385372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 1099000916034355242) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 801730896981262372) (lf 7047274535) (lf 7047274535)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 837768490630152227) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580068) (lf 9297996781644673400884) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465414) (lf 720657313635139596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724936101522781798452) (lf 1071971067906097200) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918813498284261508) (lf 79171279880208) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 1135012667535917120) (lf 64325255864357) (lf 64325255864357)) (node (lf 778263) (lf 8781587005880947834894) (lf 778263) (lf 778263)) (lf 2089213)) (node (node (lf 3557007381) (lf 900812289282998300) (lf 3557007381) (lf 3557007381)) (node (lf 138551351550132) (lf 12617777235) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827023) (lf 93469226172458) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 105563922088080) (lf 9297969747952281223198) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874309) (lf 127557509644344) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 1044925280483213348) (lf 15638241481) (lf 15638241481)) (lf 107214866432035))) (node (node (node (lf 11208302727) (lf 918841538850160698) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 7822347327737772490804) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412365) (lf 1044923083876270092) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298262528114529304756) (lf 129754989428792) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113809185431687) (lf 6862999522521609830416) (lf 113809185431687) (lf 113809185431687)) (node (lf 9002857884217955877012) (lf 9372081008709192351820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729173) (lf 846766899831537684) (lf 729173) (lf 729173)) (lf 3211535)) (node (node (lf 188423) (lf 864793387331960860) (lf 188423) (lf 188423)) (node (lf 1564859) (lf 950357388916310052) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 97867272749106) (lf 1990887) (lf 1990887)) (lf 3539279)) (node (node (lf 99517145063557) (lf 7822338308443889827870) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668971721) (lf 1099008066416705644) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 936839987327270950) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1144021517400522768))) (node (node (node (lf 110512261177481) (lf 1144021520621748288) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782310) (lf 7600959380553625829434) (lf 130854635782310) (lf 130854635782310)) (node (lf 6510223377) (lf 801717702841729036) (lf 6510223377) (lf 6510223377)) (node (lf 17114816747) (lf 1071971073140834384) (lf 17114816747) (lf 17114816747))) (node (node (lf 44533509398541) (lf 7600923328666862616592) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638576115755) (lf 1004417075240370184) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 801722101290909716) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 3959660571) (lf 927851479636181020) (lf 3959660571) (lf 3959660571)) (node (lf 12953575613) (lf 116009617260582) (lf 12953575613) (lf 12953575613)) (node (lf 7315693605) (lf 1062963872007028816) (lf 7315693605) (lf 7315693605)) (lf 3162467)) (node (node (lf 11342766215) (lf 7822230227550390878248) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 738665108900970504) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1062942977796014122) (lf 7449927759) (lf 7449927759)) (lf 116561319460892)))) (node (node (node (node (lf 1335443) (lf 86867861594142) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 9298086847040151207976) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629957) (lf 1044909887320424456) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047094321) (lf 129749620293680) (lf 7047094321) (lf 7047094321))) (node (node (lf 15944059559947) (lf 139648916504672) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 9298059838636526469184) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 8781587004781436207116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664527037)) (node (node (lf 936836693155233928) (lf 810734797835190300) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150620029082) (lf 116008409235476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 765702107344224292) (lf 6241820701) (lf 6241820701)) (lf 3359035)) (node (node (lf 88521357615255) (lf 6862945487022662680606) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670170696942895236) (lf 14966816816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1062939679261065252) (lf 15638257831) (lf 15638257831)) (lf 3391869))) (node (node (node (lf 13221568645) (lf 864790095440904244) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 7600923348458071916596) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 6567707499954620760076) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980549875) (lf 1071986461069115440) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 6862900443329807499280) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 918844281589432392) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777875) (lf 801728704534691860) (lf 1777875) (lf 1777875)) (lf 17047716032)) (node (node (lf 83418980840616371454885892) (lf 92365419511836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823350956063) (lf 122608298491966) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1044928582776586282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260741)) (node (node (lf 12886220944) (lf 7527109338470707314718) (lf 12886220944) (lf 12886220944)) (node (lf 57729796874249) (lf 116012436914256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 882808892064038948) (lf 7449976939) (lf 7449976939)) (lf 878288798419763216))) (node (node (node (lf 7305658333200028598407) (lf 1135009371618508858) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315169293) (lf 9298113875234985246772) (lf 7315169293) (lf 7315169293)) (node (lf 5436465225) (lf 738667307924226060) (lf 5436465225) (lf 5436465225)) (node (lf 2007257) (lf 1062963868517138488) (lf 2007257) (lf 2007257))) (node (node (lf 10671480971) (lf 7822230214356251344912) (lf 10671480971) (lf 10671480971)) (node (lf 12819161239) (lf 1135023662652194900) (lf 12819161239) (lf 12819161239)) (node (lf 14564368585) (lf 846767999343181844) (lf 14564368585) (lf 14564368585)) (lf 3490065)) (node (node (lf 1302679) (lf 954865381221548060) (lf 1302679) (lf 1302679)) (node (lf 17114325179) (lf 116011094540324) (lf 17114325179) (lf 17114325179)) (node (lf 1925315) (lf 114359947362360) (lf 1925315) (lf 1925315)) (lf 3490133)) (node (node (lf 1026919682362613922) (lf 7822347315643144585246) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560226109437932765320) (lf 7674476113383164837896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893005) (lf 1044926379994841126) (lf 893005) (lf 893005)) (lf 98966985670684))) (node (node (node (lf 900812293645844612) (lf 927853686511222860) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288670225) (lf 918836585008037946) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 1071933684510490636) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372081034555501134010) (lf 1099008064067895404) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10035389090457605750796) (lf 9371810759746200797200) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 94905178124557991190806554) (lf 122606285062156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 103364025581588) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 12550660251) (lf 1144024264971190300) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 1071972720931880998) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 1071986464424575084) (lf 15906709733) (lf 15906709733)) (lf 3342697)) (node (node (lf 15503515783) (lf 7527109343968265453608) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 8560027915313891016712) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 1044938479052324906) (lf 17114718443) (lf 17114718443)) (lf 138551552344092))))) (node (node (node (node (node (lf 1138821) (lf 878304192522305566) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 7379562412976084877352) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 846770197561163784) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 8560172049193664806954) (lf 17114718415) (lf 17114718415))) (node (node (lf 9597722763) (lf 954876383787122766) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 9371873833230728282170) (lf 4362477609) (lf 4362477609)) (node (lf 696403) (lf 9002812825677532119052) (lf 696403) (lf 696403)) (lf 1711436586065690716)) (node (node (lf 114908697059469) (lf 9298077826646756917264) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399648923) (lf 116011094343692) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056395) (lf 1098959680723943444) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 10478164980977407000588) (lf 1144026463994478620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 122608164356138) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 1144021518340046878) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1144006672785342504) (lf 57728185999369) (lf 57728185999369)) (node (lf 8117504253868195217548) (lf 1071960074534895624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657384043480219696) (lf 114361826410544) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5167521805) (lf 810727101253779472) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579237) (lf 9298077853035035983936) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 1062937482520002574) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 954849988058529820) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472891) (lf 122606687879206) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353237) (lf 882795697656070180) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 105014032031887) (lf 9297915704756752678942) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503794375) (lf 127558314950704) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 7231925407792333471780) (lf 1908841) (lf 1908841)) (lf 3539325))) (node (node (node (lf 13221666949) (lf 107214464090164) (lf 13221666949) (lf 13221666949)) (node (lf 15771984011) (lf 7600959377255090946100) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297862) (lf 738678309214519308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980549813) (lf 855787295239290930) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961593089371192508422) (lf 9297870661063897497616) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859460773) (lf 7822347340931912024140) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728663) (lf 1062937482922655764) (lf 1728663) (lf 1728663)) (lf 3293443)) (node (node (lf 116560313360530) (lf 900818886352863260) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575611) (lf 134155385176180) (lf 12953575611) (lf 12953575611)) (node (lf 106994141370981130044981282) (lf 104464342564912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424585)) (node (node (lf 1351843) (lf 9371783745845017919518) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 130856045215854) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 7674728330355460833316) (lf 15906726091) (lf 15906726091)) (lf 918841536031588368))) (node (node (node (lf 79791760605864921497911300) (lf 918841539252813888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040419495) (lf 7379562422871689527354) (lf 16040419495) (lf 16040419495)) (node (lf 5436448841) (lf 9002749775282748817420) (lf 5436448841) (lf 5436448841)) (node (lf 8389615675) (lf 1098982775300456510) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 7527109330774125920272) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465551376534) (lf 1004392885984198664) (lf 104465551376534) (lf 104465551376534)) (node (lf 761883) (lf 8707628896098669903892) (lf 761883) (lf 761883)) (lf 3408153)) (node (node (lf 1261056277933637652) (lf 918839882200645660) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 17114325151) (lf 1062965521542905892) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 107764757299268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457)) (node (node (lf 1324080283297005574) (lf 9371900839435329765406) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 5302231115) (lf 7674512142180183867400) (lf 5302231115) (lf 5302231115)) (node (lf 138554371817700) (lf 1062942977795948586) (lf 138554371817700) (lf 138554371817700)) (lf 107215269134364)))) (node (node (node (node (lf 1138823) (lf 918841536971112478) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 864783493874843688) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 882780298319101960) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976881) (lf 103366038798384) (lf 7449976881) (lf 7449976881))) (node (node (lf 10403045515) (lf 116559172075604) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357093109794) (lf 1135009369001033786) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1728707) (lf 855787292689154060) (lf 1728707) (lf 1728707)) (lf 139105067180221)) (node (node (lf 114908697043081) (lf 954842292282884112) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 950352989393338382) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 1044938477575929876) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 1279072873654419468) (lf 116554675683356) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115943859833552900) (lf 1062965521945559082) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 846770199440212004) (lf 15369543845) (lf 15369543845)) (lf 3277173))) (node (node (node (lf 4630618117) (lf 954870334661230632) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 7527109350565335220276) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 8781587002582412951560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126034063570387122) (lf 134153036005424) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 112709673787525) (lf 918813493921284112) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 954868680561950784) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 936852086116188174) (lf 729159) (lf 729159)) (lf 17114816703)) (node (node (lf 7748434236364146507923) (lf 810740295393411100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730676) (lf 116010423418930) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 778319) (lf 1098968479770247204) (lf 778319) (lf 778319)) (lf 3473729)) (node (node (lf 8191210140627843072142) (lf 7527082316872943042590) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777927) (lf 122608164421682) (lf 15503777927) (lf 15503777927)) (node (lf 15638257865) (lf 9002812838871671652388) (lf 15638257865) (lf 15638257865)) (lf 3473791))) (node (node (node (lf 2617319431) (lf 864793393975787578) (lf 2617319431) (lf 2617319431)) (node (lf 7315267627) (lf 918833286473154612) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092016033906830) (lf 87970325921804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461525) (lf 107764756545592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113809185431691) (lf 7822176171160722800656) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675319574692) (lf 9371900864724097204300) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 738671705970737172) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 1237015) (lf 98962489376796) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1004396186398179364) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 129753110380592) (lf 1876163) (lf 1876163)) (lf 3490125)) (node (node (lf 1351717) (lf 864777996316704798) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 1062965523690389572) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 9003074047650059616292) (lf 16040943787) (lf 16040943787)) (lf 89619862126608))) (node (node (node (lf 92918464454789) (lf 107215269396544) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040386703) (lf 864793389479493690) (lf 16040386703) (lf 16040386703)) (node (lf 6510223433) (lf 846770197829599244) (lf 6510223433) (lf 6510223433)) (node (lf 16980599019) (lf 1071964476071067716) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361898505) (lf 9371783738148436525072) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543145) (lf 122604673761288) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608356753915930) (lf 103364025516052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391773)) (node (node (lf 2080612379) (lf 1135012667535654940) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 1099000915631702052) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 130854501482606) (lf 7047258149) (lf 7047258149)) (lf 3490145)) (node (node (lf 1384615) (lf 6862999535715749363752) (lf 1384615) (lf 1384615)) (node (lf 13758980235) (lf 936836692550746120) (lf 13758980235) (lf 13758980235)) (node (lf 138554371768524) (lf 9002812842170206535722) (lf 138554371768524) (lf 138554371768524)) (lf 116553869975580)))) (node (node (node (node (lf 1204363) (lf 954870333990141982) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 7822338313941447966760) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960662733) (lf 7674647250169005228040) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726417) (lf 104457765847088) (lf 7315726417) (lf 7315726417))) (node (node (lf 13624500363) (lf 1144030866671910996) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 7600959383852160712768) (lf 12148170899) (lf 12148170899)) (node (lf 64327672045637) (lf 1062952875548573708) (lf 64327672045637) (lf 64327672045637)) (lf 16980484317)) (node (node (lf 7674566190327676371080) (lf 1143993478645809168) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001260109995) (lf 950349691261059092) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321693) (lf 8781587009179482718228) (lf 6510321693) (lf 6510321693)) (lf 3391789)) (node (node (lf 10551960982613777399822) (lf 139646433230876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 14160429104) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 90163711967268) (lf 7449927719) (lf 7449927719)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 837768497676632116) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 9371783757939645825076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100948774286038799349235726) (lf 6051198665889813790732) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724904574675183108148) (lf 1062977062656868400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112159850864778) (lf 1134986279256293392) (lf 112159850864778) (lf 112159850864778)) (node (lf 64325255864341) (lf 1144019866924875840) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 738678309751390228) (lf 974919) (lf 974919)) (lf 17114833089)) (node (node (lf 5704491029) (lf 918826688060915740) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 14161510560) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 93469226237994) (lf 2089183) (lf 2089183)) (lf 3178821)) (node (node (lf 10805821584) (lf 9371756724247253647390) (lf 10805821584) (lf 10805821584)) (node (lf 44535120437257) (lf 127558314950712) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 1062939679261130788) (lf 15638241449) (lf 15638241449)) (lf 89619861569552))) (node (node (node (lf 13355786375) (lf 927848738104918074) (lf 13355786375) (lf 13355786375)) (node (lf 3288637453) (lf 927840485727911988) (lf 3288637453) (lf 3288637453)) (node (lf 5436465229) (lf 1062937482385784844) (lf 5436465229) (lf 5436465229)) (node (lf 8523800691) (lf 130854501072952) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671497359) (lf 7084360451406527102992) (lf 10671497359) (lf 10671497359)) (node (lf 1098981675319459988) (lf 954876377143345230) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288969) (lf 7674584206371291693076) (lf 6510288969) (lf 6510288969)) (lf 3293455)) (node (node (lf 10671546515) (lf 900822184887795740) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 1004400584444756004) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 1062947379332612146) (lf 1892547) (lf 1892547)) (lf 3375445)) (node (node (lf 125906229469349) (lf 918821191845249054) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 5460866824533992112136) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 1044926379994775590) (lf 1941613) (lf 1941613)) (lf 89620801110044))) (node (node (node (lf 756683911430455428) (lf 927851487487967304) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130853293572238) (lf 900822186498523194) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858317001) (lf 76969572433932) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114816699) (lf 1062977068025610344) (lf 17114816699) (lf 17114816699))) (node (node (lf 44533509398537) (lf 7822284257551779889168) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957909018) (lf 1044951121154342920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 846774596413046804) (lf 2056413) (lf 2056413)) (lf 3522845)) (node (node (lf 3959676955) (lf 954873077803057180) (lf 3959676955) (lf 3959676955)) (node (lf 12953575585) (lf 122606687027238) (lf 12953575585) (lf 12953575585)) (node (lf 7852564549) (lf 1071971071261786192) (lf 7852564549) (lf 7852564549)) (lf 3309923)) (node (node (lf 15503532199) (lf 810740298346299432) (lf 15503532199) (lf 15503532199)) (node (lf 59928551710733) (lf 6567779555349635563528) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735119) (lf 855787294702420010) (lf 8523735119) (lf 8523735119)) (lf 10939531292)))) (node (node (node (node (lf 1597587) (lf 107212987695134) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 954855486422417448) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 882808890184990728) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479568) (lf 130849266139184) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5167489035) (lf 139651063988320) (lf 5167489035) (lf 5167489035)) (node (lf 12550824083) (lf 9371846814931498893376) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 9003074034455920082956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104127525053)) (node (node (lf 936836693155217544) (lf 837756396002066460) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150619963546) (lf 116011094409236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369933) (lf 90170691289124) (lf 8389369933) (lf 8389369933)) (lf 3391803)) (node (node (lf 88521357615247) (lf 7084306415907579953182) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172895966150788) (lf 116011630624816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1071946878650023972) (lf 16040911047) (lf 16040911047)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 878307492533633076) (lf 10000375941) (lf 10000375941)) (node (lf 3959775243) (lf 7822284277342989189172) (lf 3959775243) (lf 3959775243)) (node (lf 131405666967695) (lf 666609714423037964) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662549) (lf 1099008059235991600) (lf 16443662549) (lf 16443662549))) (node (node (lf 43432789811215) (lf 7084261372214724771856) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460787) (lf 927851480844189768) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 87970862792724) (lf 1827033) (lf 1827033)) (lf 3162371)) (node (node (lf 117110136283283) (lf 1134999473395925020) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 127558315409512) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1062942981286101034) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293509)) (node (node (lf 303139) (lf 7600896314765679738910) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 122609506680912) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 936852087592583204) (lf 7449960491) (lf 7449960491)) (lf 810737552788455440))) (node (node (node (lf 1122313) (lf 1135014320964337722) (lf 1122313) (lf 1122313)) (node (lf 1351139264657915916) (lf 9371900851529957670964) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 6510223439) (lf 6567779557548658819084) (lf 6510223439) (lf 6510223439)) (node (lf 1908953) (lf 1098992666072973368) (lf 1908953) (lf 1908953))) (node (node (lf 10671480967) (lf 810727104206766096) (lf 10671480967) (lf 10671480967)) (node (lf 12752142502) (lf 1144030862041153620) (lf 12752142502) (lf 12752142502)) (node (lf 1777877) (lf 765693303735009300) (lf 1777877) (lf 1777877)) (lf 3522833)) (node (node (lf 1237127) (lf 102261024309276) (lf 1237127) (lf 1237127)) (node (lf 140200551866527) (lf 122608164306980) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 127554087092280) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 1026913085091496068) (lf 927828391100006430) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 720654014831771656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501005) (lf 1062952877293404198) (lf 8389501005) (lf 8389501005)) (lf 107214463729692))) (node (node (node (lf 900812294115631238) (lf 954875284275494988) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 401449) (lf 9298077849736501100602) (lf 401449) (lf 401449)) (node (lf 114912791199944) (lf 1098955282677366796) (lf 114912791199944) (lf 114912791199944)) (node (lf 2072701) (lf 8707908152260916215888) (lf 2072701) (lf 2072701))) (node (node (lf 10035389090457605750792) (lf 7527172381168909221904) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105016045559987) (lf 950349690724188172) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826971) (lf 855765297222058004) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 12550627475) (lf 927853678659469340) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 116009885630506) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1099008062188847212) (lf 16443580645) (lf 16443580645)) (lf 3285391)) (node (node (lf 1384489) (lf 7822257249148155150376) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 747672308155727880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943823) (lf 1062952877561839658) (lf 16040943823) (lf 16040943823)) (lf 139648916504604))))) (node (node (node (node (node (lf 1204357) (lf 864780749256523806) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 7527136365566029725736) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323595) (lf 7674611221371986198536) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983758) (lf 9003056036550084984874) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403029131) (lf 113262784675918) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 954865382027067450) (lf 3288670225) (lf 3288670225)) (node (lf 942163) (lf 103363488710668) (lf 942163) (lf 942163)) (lf 1711436585663037532)) (node (node (lf 88520417992841) (lf 7822347307946563190800) (lf 88520417992841) (lf 88520417992841)) (node (lf 138001394393267) (lf 122608164110348) (lf 138001394393267) (lf 138001394393267)) (node (lf 1663131) (lf 855787293226024980) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 1279072873654468628) (lf 954876376337989660) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 46734412161093) (lf 950367284923760682) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 765702099828031524) (lf 15906676901) (lf 15906676901)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 878307491728326696) (lf 2483101701) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 9372080988917983051816) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8707800064226900869260) (lf 7674701293364533772296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679219) (lf 127555966140464) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167620109) (lf 837748699420655632) (lf 5167620109) (lf 5167620109)) (node (lf 31339638579221) (lf 9371864829330008408128) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 6567779558648170446862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544365527102)) (node (node (lf 10403111059) (lf 86867861291036) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 116009886548010) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 936838893184614436) (lf 16980353229) (lf 16980353229)) (lf 3375425)) (node (node (lf 8191075032088930599054) (lf 9371702681051725103134) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 130856849883184) (lf 13490512007) (lf 13490512007)) (node (lf 7047258185) (lf 7674647265562168016932) (lf 7047258185) (lf 7047258185)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 1135006073083625524) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578863022218) (lf 7822320306140008218676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191291231262545068174) (lf 765699906978791436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443547861) (lf 1098981675117740082) (lf 16443547861) (lf 16443547861))) (node (node (lf 9961593097067773902854) (lf 9371657637358869921808) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702859460757) (lf 927853679867445324) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826967) (lf 1071944682177413140) (lf 1826967) (lf 1826967)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 918833285130780700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691405471) (lf 950350791846445092) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 107762877497392) (lf 1892581) (lf 1892581)) (lf 3490121)) (node (node (lf 1368227) (lf 7379562407478526738462) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 130856850522222) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 8560172045895129923620) (lf 15906726059) (lf 15906726059)) (lf 927848735286345744))) (node (node (node (lf 92918464454791) (lf 927848738507571264) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819193999) (lf 7527136375461634375738) (lf 12819193999) (lf 12819193999)) (node (lf 6510223437) (lf 765688905688498188) (lf 6510223437) (lf 6510223437)) (node (lf 8523833403) (lf 936856487249707076) (lf 8523833403) (lf 8523833403))) (node (node (lf 26939175854093) (lf 7822257235954015617040) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953542185) (lf 950352988990685192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007691) (lf 9002776801278559600660) (lf 1007691) (lf 1007691)) (lf 3424537)) (node (node (lf 1261056277933637640) (lf 927847081589604380) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1581121) (lf 1062972118612672548) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 114361827065936) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 1324114368224616482) (lf 1134993975838244894) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 7181295691) (lf 765699906710355976) (lf 7181295691) (lf 7181295691)) (node (lf 130307833233612) (lf 1098971775351783466) (lf 130307833233612) (lf 130307833233612)) (lf 109964249595932)))) (node (node (node (node (lf 1204359) (lf 927848736225869854) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 9298023796645367906344) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871693) (lf 936823494652854280) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944145) (lf 1062947375842476080) (lf 7449944145) (lf 7449944145))) (node (node (lf 11476787339) (lf 116561319559252) (lf 11476787339) (lf 11476787339)) (node (lf 11289920812058490978322) (lf 1144016568389992506) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 882808890453426188) (lf 1990867) (lf 1990867)) (lf 16980549869)) (node (node (lf 114909770817677) (lf 9298113855443775946768) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911211163) (lf 116011094360078) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 1062952876085444628) (lf 6510321749) (lf 6510321749)) (lf 3326247)) (node (node (lf 1302559) (lf 1135023662652096540) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1071972721200316458) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 8707628904894762926116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309941))) (node (node (node (lf 2483200005) (lf 107213658783784) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 7822257255745224917044) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 9002947931467330224136) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1044949469739221040) (lf 2007157) (lf 2007157))) (node (node (lf 79174300680324) (lf 927820693310242832) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987412501) (lf 9298113881832055013440) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 1062952875682791438) (lf 974937) (lf 974937)) (lf 17114718399)) (node (node (lf 1220629) (lf 837761893560287260) (lf 1220629) (lf 1220629)) (node (lf 138551351550138) (lf 122607493185586) (lf 138551351550138) (lf 138551351550138)) (node (lf 1040479) (lf 91270202916902) (lf 1040479) (lf 1040479)) (lf 3506497)) (node (node (lf 8191210140077751713934) (lf 7822230222052832739358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 1098994319501459506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 103365099323428) (lf 15638257833) (lf 15638257833)) (lf 3506559))) (node (node (node (lf 2617368583) (lf 878307492936286266) (lf 2617368583) (lf 2617368583)) (node (lf 2885984269) (lf 9298077846437966217268) (lf 2885984269) (lf 2885984269)) (node (lf 1712209) (lf 103364831576076) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 114361826410552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87420906365063) (lf 756683908678221840) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574676) (lf 1135019264605683788) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 6567779561946705330196) (lf 6510288981) (lf 6510288981)) (lf 3326217)) (node (node (lf 188435) (lf 1135006070465789980) (lf 188435) (lf 188435)) (node (lf 12953575583) (lf 116009482977316) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 130852622024752) (lf 1876131) (lf 1876131)) (lf 3359055)) (node (node (lf 3557105701) (lf 9298023791147809767454) (lf 3557105701) (lf 3557105701)) (node (lf 128107668906181) (lf 1099000917779185732) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 91263223595046) (lf 16846250155) (lf 16846250155)) (lf 107212048171024))) (node (node (node (lf 110510650499205) (lf 1135012670153392192) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583311) (lf 9298023806540972556346) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 8707628891700623392780) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980598971) (lf 1044949475376562256) (lf 16980598971) (lf 16980598971))) (node (node (lf 44533509398543) (lf 7379562399781945344016) (lf 44533509398543) (lf 44533509398543)) (node (lf 1405158271937314856) (lf 116011094310920) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1827037) (lf 1062930883168043028) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 1946378259) (lf 1144019866924613660) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 950352991003951142) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 134153036365940) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 11342766215) (lf 7084360464600666636328) (lf 11342766215) (lf 11342766215)) (node (lf 13893197963) (lf 1062937482117349384) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 103365501976618) (lf 1957999) (lf 1957999)) (lf 116559171977244)))) (node (node (node (node (lf 1335435) (lf 86867861331998) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 918826689403387944) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 103363220275208) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726385) (lf 114354578456624) (lf 7315726385) (lf 7315726385))) (node (node (lf 7453250302387237781643) (lf 138549404860512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7822320312737077985344) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1071960074803331084) (lf 64327135043605) (lf 64327135043605)) (lf 16980484285)) (node (node (lf 936828446616682632) (lf 9372080975723843518480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010609527555859234970) (lf 1004392886789505044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820749) (lf 9002947938064399990804) (lf 6241820749) (lf 6241820749)) (lf 3162419)) (node (node (lf 10551960982613777367054) (lf 1144052852273938460) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 14965735472) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 103365099257892) (lf 16040927463) (lf 16040927463)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 837768491234181172) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 7379562419573154644020) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465358) (lf 6272559594774731063308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 1071984262045827120) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112159649513604) (lf 1143993478645252112) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987297813) (lf 9372081002112122585152) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 765699907515662356) (lf 581655) (lf 581655)) (lf 2089153)) (node (node (lf 5704687637) (lf 927833887449874460) (lf 5704687637) (lf 5704687637)) (node (lf 35738356244511) (lf 12617777247) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 103365502828586) (lf 1826975) (lf 1826975)) (lf 3195205)) (node (node (lf 12886220958) (lf 7084387480700872769566) (lf 12886220958) (lf 12886220958)) (node (lf 57730333745221) (lf 129756532932664) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638012073) (lf 1098968476816965668) (lf 15638012073) (lf 15638012073)) (lf 107212047613968))) (node (node (node (lf 11208351879) (lf 954870335869190202) (lf 11208351879) (lf 11208351879)) (node (lf 7315267621) (lf 9298086853637220974644) (lf 7315267621) (lf 7315267621)) (node (lf 44535523155985) (lf 1098966279404814348) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800679) (lf 134153036005432) (lf 8523800679) (lf 8523800679))) (node (node (lf 113810124972175) (lf 7527082309176361648144) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819259559) (lf 1135020364117311566) (lf 12819259559) (lf 12819259559)) (node (lf 794713) (lf 8707601874500905631764) (lf 794713) (lf 794713)) (lf 3408145)) (node (node (lf 1237139) (lf 918836583665713180) (lf 1237139) (lf 1237139)) (node (lf 17114325179) (lf 116009483042852) (lf 17114325179) (lf 17114325179)) (node (lf 1892515) (lf 1098976176351641650) (lf 1892515) (lf 1892515)) (lf 3391829)) (node (node (lf 125906229436549) (lf 9298077834343338311710) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769540) (lf 720652915320127496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1062940778772693030) (lf 8389501005) (lf 8389501005)) (lf 107212987154460))) (node (node (node (lf 900799099506311300) (lf 109964249792584) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130854635782286) (lf 9298059835337991585850) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858316945) (lf 103363488645132) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315707) (lf 1071984267280367720) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035244958226898321416) (lf 864770299735310352) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11585104751532957843482) (lf 1062965519663857672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 8707664924895688933396) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 10671579283) (lf 109957605818396) (lf 10671579283) (lf 10671579283)) (node (lf 12953559201) (lf 116011094556710) (lf 12953559201) (lf 12953559201)) (node (lf 7852564517) (lf 1062977066146562152) (lf 7852564517) (lf 7852564517)) (lf 3211625)) (node (node (lf 1368199) (lf 9297969753449839362088) (lf 1368199) (lf 1368199)) (node (lf 59928820162629) (lf 846766899026231304) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291535) (lf 882808892466692138) (lf 69826438291535) (lf 69826438291535)) (lf 13087014940)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134996726899245086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 9298113868637915480104) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886822541) (lf 936852085713534984) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479536) (lf 134148203675696) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 15944059559941) (lf 1144052856904466556) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308986035) (lf 7600977398250670227520) (lf 16308986035) (lf 16308986035)) (node (lf 134704738771141) (lf 87970460073998) (lf 134704738771141) (lf 134704738771141)) (lf 9335178535360133824700)) (node (node (lf 3422724115) (lf 864777994168942620) (lf 3422724115) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 1062965520469164052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 801730904363253796) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 105014166282395) (lf 7379454321087469649950) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 116012436029488) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1098968476816900132) (lf 16040911015) (lf 16040911015)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 927848737702264884) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 864790090944610356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 846758103201513484) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662517) (lf 103366038847538) (lf 16443662517) (lf 16443662517))) (node (node (lf 43432789794827) (lf 7526983229984559317008) (lf 43432789794827) (lf 43432789794827)) (node (lf 99517816152213) (lf 954873078608461896) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 103364831641620) (lf 1777863) (lf 1777863)) (lf 3187075)) (node (node (lf 117110136283269) (lf 1144006672784883740) (lf 117110136283269) (lf 117110136283269)) (node (lf 1432213955031851066) (lf 129756533358700) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1585320401457348688) (lf 97867272699952) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342661)) (node (node (lf 319523) (lf 7822257243650597011486) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 127557510332520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7181262891) (lf 1044938478649671716) (lf 7181262891) (lf 7181262891)) (lf 878300893047848976))) (node (node (node (lf 2751602697) (lf 1144016570873266234) (lf 2751602697) (lf 2751602697)) (node (lf 1351139265060569100) (lf 1135006070466150452) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 53331750412305) (lf 738667308461096972) (lf 53331750412305) (lf 53331750412305)) (node (lf 16376463576) (lf 1062977062656868408) (lf 16376463576) (lf 16376463576))) (node (node (lf 13892837519) (lf 9297969740255699828752) (lf 13892837519) (lf 13892837519)) (node (lf 12752142486) (lf 9372081013107238862932) (lf 12752142486) (lf 12752142486)) (node (lf 1777865) (lf 765693304271880212) (lf 1777865) (lf 1777865)) (lf 3178773)) (node (node (lf 3825377289) (lf 1135009369000722460) (lf 3825377289) (lf 3825377289)) (node (lf 1564831) (lf 950367284521107492) (lf 1564831) (lf 1564831)) (node (lf 1990851) (lf 129753110380600) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 8412526037914533249156) (lf 9298086841542593069086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769480) (lf 846754804398145544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639757) (lf 801734195516145706) (lf 139104127639757) (lf 139104127639757)) (lf 102265520603164))) (node (node (node (lf 900812294115631236) (lf 112161125564492) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362477585) (lf 9371864826031473524794) (lf 4362477585) (lf 4362477585)) (node (lf 114912791199888) (lf 801717703244398604) (lf 114912791199888) (lf 114912791199888)) (node (lf 14020088513050675347548) (lf 8781695128555888640080) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10035389090457605734408) (lf 900799096754339856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105016045559979) (lf 1004392886252634124) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 936830091722686484) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 12550627467) (lf 954875276826345500) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 950357389318963242) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 747687701318516772) (lf 15638241477) (lf 15638241477)) (lf 3375473)) (node (node (lf 26940786663461) (lf 837761896110571560) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827885064449117683724) (lf 747672308692598792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452495) (lf 1071960076816597034) (lf 140203773452495) (lf 140203773452495)) (lf 139651063988252))))))
set_option maxRecDepth 524288 in
private def p30161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5429b8efe9e071d947454f018486159277fc15b1d193bf626b853c9df71a943d387a90e4e0daa776c2891a891e6e2898af11dda1e6c257879d0ece14f277cc35f05bd3bde3ce879a9deb14c419b817503251e7e3cf875909391d6e3ad876f0f461a0a779c1350a3612140b68c2f09a61272778cc0f1d151d663c987589ddf1214267849d1d5a3a2a776c52f0cc62bc4352879b0f3a1eaa773c19309721a92753c49d185f1d643c986ef030d30ae341853d181f3a9c3cd4c07817a03f237ec76f0df92fe6754818697cb1e743764bdb86d62bce37b87a90e4d2bc633186828efb061c37b87238f521baa38cc17903511c26291838f09491b2e03287090f2a1b2a2d0c5a109951c5e2ac855d02560a82148cc19182a00ac5fc81bd15e22bcc607877d0492095c12a8c0718562f6c60f81c90b8e3b8c044831906163aec7758be5005e0aac08f87191dce074438087950e2e0a443138723185d3b9e5798af1181e00ac5fc8257185609246038c1f0392171c18c825517b63b8c1858ebb0ace15dc77385ea9dd700f405b4ee9811202ba613c57b0bcd1df63be8c27183230541798c0703920bc4607802b17f23ba45ed8ee304ae30aa774c02b04aa2fe2770c1c91dc13b9626482de8e3300ac38c8bf88efb3b943be8c069dcf1a6c6174ee580562fe40e48c0f04aa095c5ed8c1f18560bfc7714c19981e306460f4ee38b8e3b8604482468efb303c015824917f11c8e34d85830bd502e6049850a816b02d400280b88e271c8c3be87129dbf137c2654edd8d2e0cba76dc4df1db316dc32f440d8a163a1420680b68e7b1d8c39e4ec1816e3aee20784210a153ade0928e93807a0502616c3a7003d30a61be8497071530660e5802b17f20954124825717b6301c61580891d751c66607821318311ba62e085e48d7f05fc0be801e85df0bbc38445fd8bfa1592177c6bf0e320bba35ec6bd00011b060f682368bdb05f418d44438d82000209dc5870bc900ae60c8c0f0056161c6158c1f049a301c2a481c504b22f6c044824705fe309c75b8c1505e2162c61786e903fa110c09d83691d8100ae0158c1e8277070c313828c8057303c31b8be502760084015803117b630a42f68c2b049a30b460345ed883e17b2616c1c515e22bcc04480b7083e30b209dc63717ca303c0e2813b185609641268bdb180e00fc04481e1016e0ae460a82c5185e0fcc0448443038a2bc4579828f0dbe30a4616c41d081a3a4c2e68c2c827718dc5f28443038a04ec5ed803f03c20b1415c8c2f182a17b41f9841f18520a3c36f45ed807e2bc457980b70bda1a743468e84873b0dfc20f839c8dbf0df42ba8497071904ee31b8be5181e092c60385c7027630bc34d85e48c6f071402182c303c104ee3178c0f0496301c0e285c70632110c5788af3025e04ec0f082b9182a18dc6148ed90dbe1e3a76cc37f073a17ac75f85251d8f136c253478f8836102c28546df8b8e1a342f24637823e189c1be8575092e0a3c1c683f3014e17ac33e86368277303c1258c070886071400280471d8e091c6148c1505e20df42ba84970386189c08f82910e2e1afc36f87350276029c1c646e98886303c0e285d118520df43c781dd03b60014010803f00862f6c5f2824b04b2301c6158c1f1d8e171c12382c5182a0c9c61785eb0aea125c374478f8ba230a41be8443181e159c2c3858b185630bc12c824d17b6301c60f803f1da2022416182b917ca305405b849700621ba61f9828f07191b263ca87168d8f059c36486e88c6f18dc09d86c70f1d3b5e1bf839c9dab165c2dc4ed38e761e363be878c851f047c31381c30e6a1afc38b828e9da3071401f81d89d6b071475a4ec38f2a1c222cec1c5008e16340ef44439d86305460c82a3038a0a9c1548be5185e010c2c581e080b30e0402c84430b3a0eba75bc24d1d6e301a767c5c30b8a142a761cec317ca0a8c766c1251d97010c0a041fb8aca007c0fd801f1d9305741714ec39d86301c15181c51d9215242a58c1f06060a8400a82469d930a8c0e281e1000a001c75b82a10ab2091a763c03f17b6001460781c504b2307c6158ebb86063aea762c659046d3b0e60c82b5185e0a8c60781c50b16078401f824b17b53b0617787170f2a1c6275fc37f008e16341cc4ebd86fe011c2c6839a9d77171c12346e189ba12a20f3c1bf03cd1b1e36386e08e73197c216c4c105c5109e21684f3084d1b4636887910e713ae631482a08ba30714023858d03b902562e88095048d3ade1818c1e9d6b162c31482a1000e07822f4c5e90a9217b20f4c1c1009e07a2751c7a90ded0f8602683e0879f14cc75143c5879e0f142654e5f9d6a186c30c8e5e9d6b386430a8e1a9d6717243034eb18cf219dc2b24eaf9d2206bc2e5c179003d0f862c981ea87b70f8425f83da8b93172c2e4850a9d5b1d9c3abc79d0ead3aae28a81850a763aa63768ea78f3a1d9a259c4b909661a92752c53307460fa423a84469d470e8c2254ea18cde1a7a74fc5350cea1ac474ec26b06393a6e33a862b05413a665fe8c09041e304274bc6a51d2b1bf43b787ae9d270c64123830b0a150c661848093048d0c5e18c8509062d3a460aa8177035d3a3e2ef85e10ac93a360bd81a89d1714ac267850f0a7930b66168c2b0c1a303a744c52b08e6135c2a04e878a2214ac23484d70a713a16043808b0a15) (ReplayFast.packedGroup 6 0x1a8e29786a6887314bc35144378a5a10e2219c52d086507462968436837b06f40e846db8ede1b6a379c76f0de51d1e3b7874680031e4400044438f2e110a39bc7970e6d1c0e3cb87028e971e1c3a546d98f0e1b62388c7930e211b0e3ce86c28e931e743a447158f3a1c523aec7a90eb91c6e3d4871a8e4b1c943bd473f8e4a1cfa36ac7630da91b363b186cc8a8b1e542a246bd8f2a1af22a2c7730a891d7e3ba854489db1d84276475d8eba13b2361c75f09d9000636180009f53199c0ba8fa8a023164c0f5c1bf03d514e62958538832714c40c9500f89ae14ee295853aa01b0054150478589b6148c3c246a98a5e1aa21c9c52507251c6629b87188dbf00c436f4eb983963ae275ac2c11d693a6e0e58e9a83c307140f041df838a077a1cdc37f073518b6247862c8633072418c412d892204b20edc1c503b507760e281dc83b307140ec44ab891612aa252c48b094912a624584a887e30e0c1f8439986fe0e62223c533088d0ebe1c083ae848f072412344498a661122222c5330889112e299844a889b14cc22646b18a6a1ac260acc1918290a860e582a0835b14dc0d641a78a6e069a746c5371d1906a629b81a8835714dc0d54fa386aa3e8a771c1c91dc502560e480949d2314dc748500b82b60d7c0d7c537035d0e961d284caa0130fa421446c78d8e1dc2326c11100f90e4e245864d0725401e29983a3099540162d483c0a0070ad415b8daea0030d540ad82de9fff125c5d4479f8c621e7a753c5211e851e0e3188ea68e8b188c3c187448e9b1e8c3b7874c8f3f1214290879e9ffb05b40c34ffb8cc614843414c2b8a5630aa3cfc68302721e7a77ec52b1df9032606480cf003d3a9e2908ea68a7b14ac29e4ff99e82058278fc5311e3d3df628d8f7c9dcf07147734ff7825e3d52336c66d0cd615927fac4f70a121a7a7f9c7930e893fb603182ed1fd93fc67b381609fdf13640b347338ee23d0c37ac7330de93fb628d813502c21b947a147a78f5214bc3d386a49fd714543338173067a3c5e78b8fe9896212bc74b4fe7821e108a7a6c61d086617547a64f5b8a6e0e8c23c8f5a9fcb14dc1b281a89fc702b400f449b890a126a7f0c1331fbf3ed41b84fdd97ca1ca27edc5ef079d3f6628d8fac9faf0e841e047838f261e0a7eac12f094f13742534fd386763f227e8c1c505993f3e2cc84ca9f9b010c0a14fcb8272061a7dfc2cd1f7e0b3a753c1391d4d1b1600087630d893f2628a816d1e4314c47904fc78af615927e2c15102c93f0e19d836a9f831214097849c8ddb1d9c3ce86ed03113efe02181dc9f7b02640c246d797ca1b5a36ec7330db91d3e3d4874e9f77165c3034fb98cde0c9c7914169806a02ba0b0c169096205827dbc4eb09c6061a7dac1651ea71b9c39544a78916129a3c2c48b1ea51c26245870889471e1c3c243938726128a763c48b0a4a19447634f7586aa056c7ba4fb3850a0dc27d8c16b030d129e32184a69eeb05ec29b8f751d193e362698f8c9d3337541128e989f5f0c747d1815b04c60b8a3b6c76d0ede1cbc1b84fad826a061a5edc53117b52bce19b815106d62bcc77a4fab8a4204cc7c186e502c93a7e1ab817b1d3e3e8a7d4c33d1d2f14bc74b4efb8a5e3bea7d3c26505b93e9609f813d003d3e8e29b815b02f606ba7d0c1731f053e7e292869e9f3b0fa42854f8b8a56144c3318f8a9f371bcc3b787a29d2f3a5c0c94f9989ea13dc18d4f9781a2046a7cac12f030d3c6627b84ef1e313e4e1ab8f048e3b1e7438e47318e661cc23a8c7870ea13e4603081669f1f0a241b84f8d826a05927c5c6a51e1a14f2780ceb11e013e2614982ce8a73135423685389f0f123c2854f0186a60c6c18e829f1e013e162cd85b89f0704cc0c34f81896e058a7bfc06102c53df609a8f429dcf16040ed472382da198c19e81870e463b9a7bdc4d508de14ea253c525094d3de606c8ea49dfb145477e4f7785160b7a7bac1af1ee703540dd4f338bde09da37bc7270e5e1ea43b786f70eda3ccc0c94f219e423bf237fc7330dfd3dc61498f6f86a60b7a7b6c7650f521c6c17a828b1df13dae6ac8d6f0566348a7b4c51509ae3bf40b28f678ed21b9e3c986e69ecb1c9c39787a90ede1bdc3b6819309ca14f25edcbdb03253c7678e86f69ec719cc33885649ec300f40a08015016d3d7e24786710c591b8624586e09ebb14d433a835d0d613d6e06b84469eb3122c29184a69eaf063c0db4f558916129a7a9c38f09453d4623b83e9084914fe289852b0e4e1d943cc836d0a7e18643424f4f8af617927a6c3e308553d2e04c81889e9302640894f478916128a7a2c76f0ed9309e2e08c269e8705cc0c34f41830e1b965f286e49e7f05b40a8877d03253cf60a88ef480ff05641d384ca80fb01f4001807e9e770a241b64f398dee1ea479bc72706d93cd62f786229e6712c429e4f318c7a191c797c5fb0c021592796c63f0c921592795c1351d4f12147534f2985260c5a793cd5906d2350a792c6650d053c8e149831a9e431d943d486f71e3f05440c94f178a5e3c5a78ec7a90ec93b9e2978ee69e3714dc1a68f1982b606a278bc53d0eca1ea4773c6f70f4e3b9a3cdc52f0f353c563d1876f0de6061a789ce8b1e230dac787c76d0ede1cba777c50f1ddd3c363b28f0b8f521e9a784c3551e0f056c782c29305bd3bbe09b8eee9dff)) (q (ReplayFast.packedGroup 6 0x9346cf518198ca373412c8d9ea2ff08446bf5153a1ee3e82721c1cf1a3933e667c8e431c1e09246d44e43849a09446c94d89802a052267ccdeb1bbe095c6c44cf39d0a454c0574ccf99e633e46d682b5199d33e615982b119f133ce7218cf3056e36828bed17d18ba0924639517d849e092c6c9517b98d2377c12a8d88a2f3161c0ed5177807a05228bac51f014e062a0c6c0a111d1060e0c184e5031945ce0e8917189c214ea8b7c5110a750d461a880c8a2db1444233853aa2d718bc3c25169808612aa8b3c043008e12928b2c4a30c41458e2ec85db149d44868908766a12f425c37c516189ce10ca8adcf4722b63d528afcd690c2235b28aecf551e8e04948adc0450281456627a84f706390eae7ac85e882b33a440ac81af0ede141c1d5844682b313240ac844707de007a8abc44b089213248aac507035d1c2626d8708a2a700f402084a4a2a3019c0688112819344fc06485cba27e06b40d581590b95453e06580d1003d45360368067003d452e01f911ea293135c29e5139836244e28a3c505084545160bd81aaa287130426483dc81a70eac0698446a2833c74807513f82ee05540d450418a1e41022ffc5ff071144f60a8877aa2771d9c77e503b82b240ea89cc34f01aa06b289bc16d1e3d44ce2eb9132a26b028c28f8188a2671994342475b8eb61272898c24704d619cc358512f8bba1a12894d129226244bc6f1513184920954636512f849e31da894cd9722523632896c24904ae37f2895c2511c5144a61258c60a24f010c892c58b03c10f4e271853c878f0f4c1e384caa247143c24e51218e92100288fc58703c144761c3849a97973d1429d4bad97962d741568bac9d2f13942718e96a23705cc2908188a23330c45ee80f1193d445e239900ea22b14547fe51138eea0daa888c2dd057e08c2887c1330ef5052e02f8160828b052c0038144a21b017c7fc510ba14a10da884c75d0dd5441e01f80aea20b023c00f5103869a0c8c7d1829305ba098c18b51018cc61e7a87dc343064643ea87fc5c7027543f609a851b17f143ee7e682930cbe0b7416782cd0086160411581dca1f33a9c87bcea91df943d609a90f38a363bf43b38be51ff92fe65fc8efca1e31b9c0b150ef8ee21b7407e50ed8a1e14ea875c5a50c4543a61a1832305260c5c16e82df0482090c0fc81f702ae007c79682cf00860b32764c1ed1d920b7414e801ea1cf09040fb801e9f9b13041a18f049f730a4c7dc82cf059a048c7e64f1782ea0cf43338f16a1cb00fc0f050e383da08ca870c1d50465437e2e08564a1bb17342b2509f817a427c0e850db84860c72849c0bd03211c1e0ba90928bff1cfc38345f98bfe17e42b250d98b0a0e6286bc16d032543561d784caa1a70e1421550d19ffa433e754853ca19b3d1429e50cb817a328a864c085015d431e33a86b0a18b0e8c22250c38ece40e65f28ef7207143062738400a17f1e8c7a2900ea17b0f943ae50bb817a065285cc3a12039118e28784cf08c60e1c81f5041a082127285bc39b0b0a10a285ac1af2167036c06e801ea16319bc193869ea15f07bc02d50ad9e3a14ea855c29f0c5942a62da8564a14f163476b50a58ea21daa851c453203942862fa843703a212dc84fc4e9032142761d1847ea1373c2c3a786630bea10e425a8436a13317042f3509797ca061284ac5ef0871424e19e8f1ea12301041cc508f810a02ca846cff3077d3e061e183c1092e3e02845c519026e18c424e50898c863d1a843c15b06c60b7a842c4b702cd420e282842aa10307d42d1507f813210aa83ec3630d6141ee05d81aea0f3100483bc74b0de141d62db85b5073141ce0288076a0e3003c0a0506f8ea21bea836c66d0a1541ae20c80b29f8318bc7e050698b4a0f72833c03d015d41961af9024a0c70a5c316506189ce10e282fc4eb0d494176120831ca0b70c542855059866a415e0bd81aea0ab00540a050538c0a1122828c4b7077d3fde0068076888318bc7fb43f18b9211041f8504f8746111a826c3ed0849412e2c185e4a0930fac285479382ba1e4a823c15102da0642346c68d0a15411628a853d02da410e3b28ea3032141063ab87670a7940fe24d8757207b1d9c29d503b82aa007a81ccfb70d0540de2eb8620a06b135c2a05033874210da818c4e908693ab629d8ead093940be19a81ae8ebf1b143af502d8afe0e62815c4db1ea940a62908f24a04f07b413c502583da0b8a764c1f31d91408e04480b6a0431734123501f808e16340f0501d87ca10ca80dc2bf04560b8280ccbe50ec1405e28a900ea02b0a4c16e50139e8e3d5409f83989fc30ff427386849f07137432f4f7b81aa3e8a7b4c1ed05b93d96203850a9e9b13a40c34f3f81aa045a795c5b707b53abe1d183d69d5714d435d47a9806e00ec252405582ba0154265479d872a3d1a3cbc12f09511e5602184a88f27055c00f47918a5a3d323c3c2e91fc11c8e29087228ef714ac7b447758a563d92298c5311e7d1dce28d8f2a8def14ac37b428f85520a3a3b7c5371d5d1d8e2958eaa8ec314847c146a78a563dea03fc53700fd0f8610883e0832b14c40ca41e5837e07922a0c52b0a810a360e1828c847f070411f438986fa0e221c5c37d07150e361be838c886b14b421a449d890a127224cc48509311a9629786a4833314c40cc41918a6206420cbc531032d) (ReplayFast.packedGroup 6 0x130478e523f8d0a430627190c0a47b175c340523b86a6405291cc2470a92078291bc381091a132a91ac5db0c4148ae06881f72455460e8c1923504ae092470452359c7a09446f35233874e42ba918c1cb038e0b82917c48f05420b82916ce231c5a125c676522b874e016a484c46b08ce115448452298fde1fcc00f5227903e208400f522586b24512911c0d9209f11e4827511d82b60d7c0d64e5f8bea115431045178a2e44722abc557038e07242ae860704e5396672f8e58a26714748995131811e44c2585c34b161546de22e91b69d5b143c75651cb856a472a895c24922552f3e2c48bcea2ff02248bf4fe582b63f92845c4d3211540fe267850f207d449e16491268727136c1c9521585363d7a8b0c5f522c21a8a879c13921e51c7e17a871f0e3a1bf43d59214a44314e4236876b094618920f9c29303aa074c0f943f188b20e8421940918a1602441f8479f8f0613ac3cf521f82f614dc33785270a1547061f291c0a43b394c64383fb1c99486e26b84d3111d48667298e7b0566370290bc34506f139fe2ec85db11011d6e318875a97972f2c3d14e7d869609e2682ce7d1c5e183473f4cd9999e34141528cd897f701740894bf197e22fea90ac17524270cf4908c6a5241f12e40c9520d861e142a905d2091be6095c6f052098492094470d50bb867a42ea903cc751912093463546ed8a1e1bb4876520182e61dca8ecc4dd0949473680b8ea91f41466e09b81330fe542a60538182a06f056c17143ef99760ab465a41f385ba07cc0fa86bf1d620c6a066c0cd07de111a791c46b206d3c760f6835305c52f3e250839a976b16bc854477389a61dca343c28316c51a0634084e30d0d2d8e2ec862096bb403c78e819496930e6c2114b41a3d247ec2778ae316763c8c7714ae397362b8c5c24b3b868a3b8a1cec0410b0a0e72594c4111d7d2c960f682e09617131c81243e18ba6159216bc2d7098e3dc20dfc1bf07c12bee08680ae95cb0724123855b003d2b8e1248b5c934f002405b44ef97862e6c12b8b5c85af0b5c1b391e887ab00fc8c743d187aa2c8a16bc9a715f60d9c15184ef097a0f4457282b9057a0aec7aa91cd16760b5c5898b23164a00bc59481bd0e023b0c0f2804d009e2b8c5da8b0a9653159c2bc85770ae62f3c5e9804107392b964d38afb06ce131c29b81b715ca00fc59d82e103da09840ee8b2b1652161c1268b4095cb0d9c29b81b7167614dc0db84c705c209848ec83d59656092459443d195f60d9c27d84f909de12f40fe920105860b1c15d803d0c5a0cbc5a48ae516c6071c0fb81f923360f441ea8f470286005400e8eeb1d1e108a900c1fd15f60d9c29b832f036e480425e86450cbe0b44902c581240700fc0ee5201934e0ae459d8b231662080416b8b24934f0d9c2638537066a0b8c0f689a705da06dc59851ff821606e28fec3d500f50c7e133831ea3f72c1c5ae8255173547e6162865ea3d705d478f4b978b0247aa57dcb9715f547ae1178edd807207725cbc36723992dd62a885e696b30aec16f4afb95f62ce4595836704b2092c5a08b2916620da459d82ff1db92bb68f5827095d30f9433187ac95cb2bb45728b5104322ba2572c21f04262b92576cb9716b208545764b7180a6014413a4b4996922e5c5a8820116e12d268fc8b4904262dd28fcc20703fe2d62791c4fd09f63c8a8fbc04b00c947d62bd865ea3e707b411851f184ca0b92364c5131e2d0a3638086c9051947a629b91e8a3c3143c78b49a78a6a14dc8f085350a6e269c4ce8a11867a28424d3c5350a6e0cdc19c89a6a3df3f248f6c33505bd476e02691da976b14cc29b8085176947ae2cf8606976b04045da51e9836e2ce28f3c04f23b547960f98fa4a3c7013c0f251e193f2266c8efc33b140547762cb85330a6a170430351db8b2a07aa8ecc537036e2c8a808c04f2021475e0b68515030947562fa86a2a3a711cc2a051d182a20642876c4cf21d9473e376900ea39b14dc0db470f8e4a1c3a5dac05101c12d8e5b18bb5172e085c5ac51cb8562370a5b1cb63174a086c5a84b63842608845b151c989be01ea368c2cd09420b2a054c02d07121b4405451c7879a3afa8e2c73f0d9d470e09982eb0ef547061d08459086946fe06f8fa2a37b15f42cb85cd0c7a15928ddc2b1054e364a8dcd1b905620a9c6d451b99b6a0aac7204ab988ce2ae28dbc45508b62aea55cc45d08da2ae2844c4dd0a4a4222836c52720d946d626f865ea367135422c853aa363048c046801ea35f13542a051ad895a12dc29d8f1d032546ae0ad834d036206b23d6c45d0bea1eb421c84af096a14ec8d4d0a508651eb63d687af0ea23d1421984ad0a75469e28a8f110a79469663b8d9704b638a28d1c5b50cbd396e01d857f07a20e6272cce5b1c2e185c72c51a18b8e161c2f34d799af6353c30b8d78a2ff00fc05b4bfba2fe36cc6c2820d17f545fe8bf82010432300a8bfcc1b0406376a5fec4a30ed52fc65fe82170416088c5f84bfda2fe08741028bfca2ff45fc5f9519f9bf636fc1248e26a33b36fc64982551c4d466e01b807aa33306bc0da5197800a00540a151958006003c0a151938032002c05b51919c4236e412b8e62a31f161c0ee4ead899e3ab28c6c6dd0ee1462e05180fea313162c0ed51879b7a324412a8e24a30b3a14833503d97ca40f28c1cd911b9a))) (q (q (ReplayFast.packedGroup 6 0x65e7858ea3032d1d463a78ea3213d1bee37d91730ea212b421b52e3a01e150427092e2a713144c80750318676117c0cad0310eca0652970c7671dee48ce28993348f3b191c26e879ca37b01ac919512385d22bca28bc4cf22451266267849889a3134428b4ec986a63b227c0c4d91f0107ce0e281f299e7122c67951ad839246f285dd2e1084910d619e8175017a117c85d91ad0869496e289925b25754e1e3218784a70b16dc1ee538385824e063148652a6f319643605095873e12d484a844ca4e7144c99b521382ea3c2c7518667242541be19d85f50d513a5e23991171d2e15020cac0bd08be4de42a084e509c212b40ca906f24e50c7e18f831aa5c712c4971537f89ca403a971c0bd25c607429a3d00f1d164d1a9bec541201e3a5e25884af1d2d4dee22f9030832f06540cb84eb09654de622f900f20621d92907c45d25711e9e3d387268d533a8c78586a30d5213ac90753778bde4cf29bac58b0ca50f4e19d87270e5e1dd47858f4507a612ca910c5a92441318612c8c60a6e718c479c5371808607829b7cf6702c54db62e385e4a6d7160c3294395a24a0e540f05369853a0b7a9b3cbb50cbd4d961c1837f08554d8e2ec93618cc61a129afc60526794d762c0935b84563e129acc5450c65025e12080968dc71b8c3738ea30ed24d62990c46d26411bf67a286fd26b345242728f1ea6af13747ac524389ae490a9a1d2bb26854d562d9865ea0631d3c75180bd032e065425b9030a6a7135c95d535186c24bec95f534f9e1e1502995c35326563c029a6c4672181494e23c9252a69700fc873534989820b929a3c45d120d4d1622e8a52a6873a2c2a08473121d4d06236847311dd4cfe73d8e01049a38b2925c1cb24954cf606c847708930fa4224533b8bb24ce6332851325764cde60786848933143c24c53358cca4cce2ec8684a54f17649534f9d8a663e72998c39709494cbe05e90a0a65b106420784448bfb09c413b81f90bf94cae0fc8278a6531cdc3bb509f817a427a945c283251548d61419234a13f427c25b8436a64f18141f48475218945c68988272886b1bec75187510eca45c421a4f878aca3ac47c351738df63a8c3a8876522e546ce14e812ca11b116484691b2a64b128c79a53238a2a433c8eb532188ba2a52868c51521a1417635f905d003d4c7e2fa8966893b04d424e531d826a445298dc009003605027edc4791fb54c668ae8f5e9f730c9c7dc53179d0a02da98ac46d08ce2a4a2b9c27d2515009e013857303794be697c836aa6270494988c04302912f3e0228bcea61f0a041b6530d8e6248fa985c25b1a994b7e14992dea61311b42a051df866e477a983c3a1235e4c163b2874f21454c0e866872ea6030cdc19d8960a5ff418c747869ea5fb3c3c7454f959f2a3d5297dc1cb038e0b9297cc72925ef2f947db52f597fa188a788cf110a814bce10491daa4ff057493f522b80d2057491552f192a204dc4c852ef8396072418b4f9f8ca23e7a976c13712894bae16e81ed14194ba60978ea6a5cf034c35f52e5807a050a971c7530dfe064296fd2df062d4b862c285e4a5bf3e9c8635077a5ba4b2c83b90c0a5bb14842ee92cb25b73e6c34252d98c5e12a296bc5510bc929ce236845d14e54b562e38318a5a71754903825304b237823adc5190eb54b4623d838f08493c862898f20a487144c921405180a2007a967c02703794a7e53b929f14f942de85b8424a59b3f74965478b806e050a2a2c5450f154b2e28f80a703114b2614582f4872b0e5425552c787d211dc21452a7a54e1d9a962c28512714b0e0ba90baa58302840c4523f85020dc279cc5d90d01064e79c8192a173175c29080a308d6062437886f50e961e9491f445188a242e295fcf2f25391d7e0f6836105c502fe05f875ea57b0e3c26d8c2d00d20f62846d08d0ed1174e1f582430ba54aee289853ca3530e8422c91a8a5730a045b152b78c0a4a727f0c51d1fc14ad67ee8370a5670cdc1b08d62a0f3028c83c9134a4f30d5c93c52b186a6409a957c357218d4ab628e912e8c9f193c3208564a5570a0491a52a98bde431a616c38118594a9e77b8680a54b07b491d52a3860609ca94cc30325314a862c2857b07ad4a7e1c38a88a53b0d84358529b88d602942ed84008eb704dc3ad5299817609c2365c1bf009a1b2a94bc64f0c823cba362c6c50e194a561a9827887bf01cc1ef5293a52629b419d8a8ea5270cdc19e8ab4887710ec23e52919b5e38fc1558cfaa51f458c6bb528d80be2fa2853c047214d4a2e2ed862485f701cc11b41c38382070c17d52898086447a943c57b04714a1609282a0a507176c14180a518f14a0604a850a8807171c12343ff87fe1384201502d879640b293fc1f705c949f6092831aa4f7049416f52798c0a431a93bc4c105bd49d61d3806b07b949ce05e8434a4e349b45cb8d76a4df357c936ccc502be2fba935c2dd05c6055c1505269854a33da933c6650cc62a3a25ec4bd0a1549960f68270a4c7160c2c284aaa4c3114c8b750e7811202ca418c1c91062439a92fc1f5046d49762838446a4b7303c792525986960de292bc05f01fd42761ee909d07b549560c880bb0899494e1d180cca4a318143588505249f112422683a3090549360fc8f62a4970714165524983aa0b52923c511229149162c5869ea4873f147b39148a483) (ReplayFast.packedGroup 6 0x142483e542f81aa4472a16c51b026a0cdc2984f378676484c79b542b82ea064a9f8d3f121d950a60b6819306da12e439387291e162f947db86a4a84f19ac83154258a4244ba9a1c515014209fc9a1449b826a126aa11d0f71e85508628a8f42a83f06c4a06541d8096054c0b147558eaa1d3c228474d8e9a1a12956d2cb09d64ab2a0dd0f72229416e09794189ea70c4c82d449d8a36127235ecf5302c1026e04d86bd0e6a0e32a0cc64b26ad505e03b8290830b146c09a8184a21314bc28d848502e63df43339108a82b04d428a84d70e6614eaa09cfa51ea95046292850a9ff73e6c7fd540f8dd62f9478587670d4a12bc29e534381f6403a97ed2fd2685503606a9224a81705d419b8f20a81305d4790540789be401a95ed4050a0e13dc23d870925a2048c97180ab257a3e92a02c50709ee11ec1c880ad0849500e0e581c705b94e4e2b59392a80305ec33a835d06390f261e485b8a7ff0d9406f86b10a0a142422684c9035d4ff68598267227d3fc67f8853c817302542e380b9048d4fee11c823703a607bc82e53f981ca058a9fbc47f0f0a12029fac2a51c914fbe0e581c906414ca624782a0877b0ff430483bca5af0a04967c27d05062322896cc4901ca2fa2801d0031a39361e1298d86a257151c96b50039a66093c6244fcb8aee4b3a76fc1c7039209d272bc32f1a8538fe33382f49b1b13741cd4d839dbe16e2578caf1225a44ac6f14af19b2e37041268d8c9223035c8d5490f82f2069a486c0b50a4e3a1247ac219041a360a46dc8db19f5239e47382a90566368a473cdaf055a38fa46dd0031cad233628d8fca91831594758863f11630a6c3164025804a15a41dc849707164ca42d547cb86060a8221cc74f1e16407425a84388f93148499944b391ce12cc47a87cb0f9222c487488da916312cc47a88e727de230477f8377096623d447386b712224fd4487866327de2304458890d0a2a135c95d87671dee1a1457881330686056c17182a3028a33ec17582b319da23346698617045634329fac4b30d7223d29f7d3ef026622c29f7d3ef0ece2f9448691151161239e473890ca6070d2c7b4516f981e45ba473c4b311ea239c35c890e91cf239c45892e1a5c23bf238fc66702ea0cf438f50f9826643e27b6c521272d241e0998bf8896712cc48386b31221241e4868367120e22c40dd8fc911823bfc0ad8f6d11cd241e981890d0672241c4734f6da7de1d944588667242605cc7b688c0a7df4c0c8a4890ca607243428a88b0a19b4c0c1b64635895e43322a2c2e90a8a18d29a1c33906d512ce9a184b312214d1e3178ffaa687243c9a188e7121a144c91987a30f4a3d143989347261e0cdc4605343921a135c9a187710e620a041b882e905da4fba9e4c2e917b541268248564a68f403c9a3844f27914fce1738fb28a7f09b47d144b3921a243c28986630966239c19c8f17118214fc458815b1e1605cc35284af06be3ddc9a144b3921a243c2898907096622c2483c33b11823e8c8df80bb120e4d1c2fa845d27e307443b244b38cc614fc7518f0b0d4612cc2fa90d7120e46fc46043d38e4e0f4c37b8f0b20bf12bc82f53ef91b64a944664fe99fd24fb690987649e230ba426b8f10a7d72f9496553e985260c828fad04b23ea17929f3cef726c1423626a83a121194f960ad93e0a7c7114c8b790bd0ec94f860d48f73035d3c9e7938d62a7bf0d141235263a4c612ac7aa841f09b642421f0c48d091e13fc28083e09adf32fc6b782b51ab14f662ba93d8a7bb427c35853db8afe0e6a1fbc3f7076a0e229ecc49718523b4e7698638a7af0aac1578d2ca7ab15442dc4e479c8e334c6e182af1b45391e7238cf5055a344a723c2b70556391a9e9c0e918914f4600281dca79f15b40de53cd840206f29e5c15b0d6214240d753c986ca181406f9156a78f0cec2984f9189b23e429e2c177034d4f0e06f81bb2239120e9e1909d09054f0e26f8482a783048c0c053bf8bea07429dec50f0a2214544bf504382da410c80753bb838a071c11853b98a3e148456753b78a2a475c9dacbe50ece403a9cdc51d22412d760b68b5ca2430f9422985d72242403a07dd18d01f535766ae939aa7673aa475341df807216040ef53b18922122c0a4468d8d3a1a3281ec51d014640f488d41bf8ad606fc8d2c3890e6e1c2a630d1a518c14ebe25884b707813a760bd86751d3a3d720f9c34303e54eb62e78246a757391c6e182a51cad3dde3b2871b1eee0bd23d3c663067605b40c9836d09721e9a0e8c74f1e1607429d4ce951e3d4e9e28c9254a74b171c2e1831ca747476432953a185720c0c9ca82a1002a48e29cfc053045201ea9cecd951b66082c6c0539b9a3a34841108d2899a333441578db6a34b4e6c8d2825519294e6e12d825718ed31866e08c61234935769cd8217042635729cdcd4b04363502692cd2d196a125c69253998b4243529cbc1330a613abe23a8eaea6ff1dfc3c4874f1e8a403c2a084e1095a10ca85ec52d0a2242f2971c12302814186245848f0ca5074621b81d1096a41823a8c45f0ea21d949bf92e2a72b001c0028303048e1564150539387720e229a0c0e3268211c454c5391827230fa9c7c16d03251db6144876d222d4e3619d938b85d20daa92ac1350a61065e19d8196a2e705342649254a13f16cc2d68f629fd305d43338fe90a81)) (q (ReplayFast.packedGroup 6 0x15542a680131a6a1f648e48d8305da16a40318c1a90f73d143798f7d10cf3a2c3fb482da8821acc449888f24364aec3b887311a6a20b442ac2ed1f6520fe3258140901f05b47a08fc48fd7134c3ad46c9910e135c43d888925761d9c5f29443107e511444286c9101e3c246db88548d93336444586c910ce1fac443544599b2222c3648867110e511440787eb9fa61faaa22c6c910ce510c41f82d702b648de26e9236a8873364445887b11121b24433888709ae4aec3b887310ece1d5c845938d110a203ca20c4dd25b14bf617492fc90f7336444586c910ce221c3f58efd1fa61d9c4078be510f63dd442a487b86fe3df443d4cd9910e3364a2086b31111510640787eb09ae4aec3b38be506fe05b488a8761025e04d441f888520f7137432584a899b3221c66c88550d923e260bd835d27c9336626b8cd9101e1acc44492bb0ece2f9496c84dd110a36de7be87ea99b31b2443383371f921faa60ac13719f521ee844888490eb0c8c7c447c7999e336415382ab1b6d1b2635c86c883bf08bc0ef46c990f62214364883f1112221c267879f0fd51b2683d88550f8e203c43a86c9111121d63e3880f0fd641ec42a887b110a146c35a888b1e2e221a364c6b711161b2444347c7a87e1f1c005801302b60d3496c82df09be0a2c443887500ee01842378481182950fe0d8942ea0f70c8c3f5887b110a002c00e8143110e134c09a90410c5e3e2243dc37f21121374444907b0c961fac35b8f47110e222c291866310f63bf43b38ef7284941ee1bf90891112137483d52d98a6e056c91b507b910e144c41f837f001600743f5814125b2430a635cc5f18d60944644472182d641ea000c0010e413fe60318ff8a87714548e653eb8a4a3d1a389c10f01690cfe9f58766847f0cfc389823ea84f010c16181d89f970acc7e550c39dfa04cc86153838b164e0a9f8c2b9060648e2927c5ef249d4fa623991ce97af039c5eb539398ea317c1248c6aa6b33d149c452df826632f27dfcfd11f7d49568dc8d00a3ef3d1477e407b807201ea21cc5f50871471e22e85f527e145a61008e18a1231904a13449d893a126c2ba93589d3f3e8c0bd92af0cea3a7c13593e9066541962838422a05b04cc88a4be797ce3a1a7fbc0a31d0e3aa40c14f038d523c0a1a4c32306924b7a77ac53d09623bd27f7c0df22393eae05d8fa29eff0c8c90b4d3b826a134269ac15b20c934ce17481371f8934be26c8f7e9803459c8924be79d5244d23c6c2c5231100ae5cb802a8dcb1b940b1477984860c823bbc2e919791cee01493928e4b376c10b8dce8e1f23d4600463980c63fba319c51b24a916ae0b681511f550096a228be7049a009468e4543882640b2206c04108190a3e2bf9090804b00945f3824d1a8e34d45f38253049a16342e886371892350465c85431a9218546a5822f051d150e20991c7051f057c5f4402597ce0934a2280251a3907a600382a0804b00945f3824d1a9607a469a8be7049a160431b8d4102be32e20f4c02517ce09340f48be9172e352a0f4d44517ce093468e402597ce094c1269445004a0ec41dc83b303d234740218c4917d235240868ff7015d07a65f3824d19722f9c12694451a3a00941d983b90ae22f9c129824d0baa07a4a1d8d51092e31245f48d491a82043415a943f07e61b7c39d878d0bb218e20f4cd3517ce09341628d5117ce09346a08d350572125c018802507660ee42b88be704a609342ea8c4917d2352469f810d051e50fc1f9838c804b34d45f38253049a51140128d1d189200fc768943d05460b0c6a88d33197100965f39445004a00a40f4449f8e4a16aa0f4c1fd0ae2094c1268d1d17d208a469d8d2f0b261c3c0f440259a6a2f9c129824d288a00942a185931a3a3124697803f045250f46a08be91aa218cc15182b5055232e469f838b824a0502012c1fd1a6a15c45f38253049a511424f8d1d189234ec01f8be9287a354401285ab19721ddc161838a893f07f48b4857117ce07a4a2087770ef21cdc366838907e607f45f3824d288a3474697849f0452038c8fb8be8a88307f42b885aaa2d315c4a21870a9a7734746248c9f0072511a69acbe7049a350a699c0310bb24f62319c5710052510439d878d0bb218ca614c03118510e2e39b838a9a37148c8b44be7a88a346c6998d3717ce18dc2c086171a750e2e01483b907164e4c24983f3029200547754be7a8922f9c65b815f1a695126a228d1b172e34ec30b8d32a88f0404864544584ae0944699543b8b164394a1cd43b2871510e39b94418bb60e22815c5590ca51c3e38785aa8d3b02d424f869d1dad311e8158c4704923112815c2550496346a76bcc4f049634da34ed43f0d2e17a224fc0b5287e34cc6a1849f0d3a17a224fcc49049e34742c38d431dae1a6c24f85590bd53b5e2c386371972510c88f82b91a7e3504a208ed720563afaa20cd511972351c2559440a88735448b480471a8e125c25980a1014a25fa24fc637058a50f432993a3093e459aa20c497051e12cc05286dea87f50ec05a9438a87b0b14892543ba87609641298d32a87734f41258d4ca873312462a824d188d4e660fb9398a86f1cac7f986e7275e3e42a1ad0b30edd443e174910ea867174425446a986761aa28e7c51502e602848e74f7782e63dda8d3c339234d1d563aa84d0a2d3011c8b454319fca) (ReplayFast.packedGroup 6 0x2254428847b0fc220fc0a18857026a345435b8606912b03f440087e10d9203f4400884b1986145477e883f0eca1d9c42b874f17ca04d444a4cc38bea1adc43048959e9a0fc2425c80101fa135c42787e1099a20fc42b81350a7a1d9c3b88be50e620a041b68c19222a0cd40b593e5100920064008f7b20f61b242ad8555107e212c0db8cc302da3bf43b287671d461d3c5f2845d0c0e2254005854d0bea428405d92b103ba331c087855b0a9a0ddc35c85e518c1331e1bb8e72998741ec40084cd0d92117480787650ed63a8c3a784a30ffe1b24005855b0aaa15342fa90a10c0e02ec95887d903ba09f46ce862304363872425c00b20f6007441f814310021334364855b0aaa212c227900f0c0e1d943b38be519861ffc2fa906f198e1f948cd8f7f0fb9330e66188418bea41bc6638135026621a47bf8840998705b444acc191129212e005907b003a20fc0a186c90ab6155430390cb08ba330c6ba85f51095432e22e87ff0bea35d2400cf7b20f6002c00e87d7100220fc40a8143026a219e41286c90ab61554303886690eb16a47eb48019ef606dc7bd87d7001600747a0883f09ae20540a1879f026a4104400862f10e941ee7bd86b320f642f641084cd0d6e2024364845d201e1dac25192af0bde4ae283dc6b3099a19d435b86c906b64abc41f90bd20f61fcc77e8ea9215941ee41f90bd1d161d9c5f2907b263a1f9283dc5ef099a42b483d50bd8ff643d4449483f86fe002c00e84dd0a463d1c41f8872a15b05b41bf855b0a9a44540c4812f013221cc8568293202a1794132936509ee0c82856c1350ec2210283dc7fb203311747f6d37f257121ce29191d8909704cc439884a9f6740643b34ccf892e343a60cc5151f592f56a18826d03591166097862f08b112963798ea688a314941bf800b003a1144252487788ae432a41ed0f71ef911662908ea70dea1e94792445188b23d1a1ded16d214a11421c3c45d21da1da47f987670e92143c26a83a107ca0e1c1de930688b319440a044358bde470405d81c386c64f2a07ec1c3107a10d443b8bd508b221c428980fd0d92117c80787651d461d7c69a814d101205d484940fd8d92117c80787710dba038c005801300ea209c02f829109020a1c26f80fd25b202f4404482980c2017c4144bd58d6e10d243bc43503861adc43644598d6610d6364883d199e21dc22f84d70a821d949098c19086a3d0435c80e30016004c96c834d02b6137c16f807717aa11627a0c6b910413066364883d10ee117c66785131e2e30648e787d6983321dc364883d08be10d4071800b00264b641a6815b09be0b7c03b91cf0fce018422cc481183110d6364883d10ee070c667843510e2144c78b8458886b21dc0e184d7107a1b24667837f211221a4287843508b3202496c84df10c611643f24bd580c221e243bc6c9107a333c43b8f40911f192c3c24877907a4b643fb80e30016007400c801309ba137c447814300ee21dc09a8061015e02845ea4f41907a1b2440e8fb32585334643686b91131333e44e845f0ffe05cc28a8cce907b1b247a084cd107a22743ff817308ba333e80b91cd0ece212c5f2818710e70dfc097813520f6225241ec6b710791f1e3e38ccf05520ab4668483d9e82070c43981c310da1b243f284cd08b2218c26f8efd0ece2f9477b883d0d6621c241ec37f1d4e40a409781350c5e12a4434445986fe116485e9017239a422426e8767107a21c45f2864b1fd93d060e186c9215a3d04404853710da056c96c923709be218c22c87e5217b505443450ada15a3d0435086c90016156c00e85550c0e42f43dd87b702b64b6429b845d0bea48dc26f84b30286120409a8d14a17b50fc1a582f10ab600643eb845d0bea3bf43b281d10176091c13b50ad9e821f3ca1f881c9fdb4ba42544fb38dfe1ec46db4f418e0e1bfc3d886c91b6f0cf42964d8391ce4eaa66cd0ad21ad222e1588d52910f0dfc005801d0032004c40a9089244d133626687f70a42146c1f344cd8a261332442c6b90f8521ee19c852c905b114c85e87652711133628a850f1111070e41686c903860cdc79e86ff0f621334a1688870a5a17da266c1c31e7a1bfc3d883370a5a1ffa0e1c4cd038622243ff83390a5a21ec3d7452d8cce47520e1c4cd02e6070c2fb866707ce3bf428a876717ca14b40c445f786fe2254844889e8a5b1dc439887650e3605cc19c82f704960db21f3c37f1115070e1bd8f7d17ca1d9c77e889d0cce14b47be86eb0a3612140b9875d07ce2f9439486ef0eb23c2c38d84d306721a8c0e186a506d617dc32a849d85d21272266ccd9099a22143eb44cd8cca14dc0ad92d9246e133444787f3112a4aec19c835f1eed336666c87d70ffe0ce43fb8f1305da34d43ec4cd98cca3df43758be51e161d9c77e889d06724752433c5f5198d20b641688670fae1acc4108885910a1d9c77e881c910b0dfc5f28ef71efa3a9c81488851029219e1bf8337110e219c4448fc911172264844888e91130dfc005801d0032004c91490890ff5219e79e8ea30eca50b4433488782ea0cdc7908f3d0df23bdc5f2837f0fee3df47539029111e2216097862f0dc120b64168885110e3df45f287671d161acc44c48878d661fea442c82d09a622147be8be50ece4b6495d84df10ee34d47f6882e910b4b6426f87e702b614d4005848d0702)))) (q (q (q (ReplayFast.packedGroup 6 0x42aa3ebc03501122bea3e8c78d28651f1615e830502563ae23e0c25704b231123dfc5232661083e10787bf1d32088410f8c028f7f083c5ff8dcf0446376a107c20f0f7e08241058c1a8f7f083c60482111c31083e103820f041a3042392c7250f7e4e74103820f1b311c963e087250426086c6ea47c19b0235fc1108d848f7f07fc1029168835314dc28584c503511ece2a4902a8eef076c0ec8549000a091a3a8cc3d18860aa461d46c99af21b2430686111aed1b266a686091a9519fe2148481072210aa2f9c11923fa044a2f8c2ab1115155628a8b5c895b18149ff44898dd623321fec515218503f615f82c1095502fe09a9040816302c407e889d017e0ff2243c1330eed0ff635b886d0d6622642ad854d0bca0a042ec81b71a990f960db8d6a81fb1b242fa80b1017e20743fb83e50cc605440b686a101fa21642ad85550c0e0ff40c886f9086b3bdc3e443fd8cfa156c2a680bb2562179441785d904fa38ea1f2c0b119a21b242fa83e5016202fc40e833b01fa21641a986a10ab615543038d7087cb02fc060c367036d02fe05880bf01fa2164060837b86ce1f420b3c0251a990306058886d01621fdc35b889d017e1f3c364800b0ab600642aa80af0142181c14185f518f502fe05880fd1ef62162058c7bf016202fc06081671ef603f4364886106f6215c428437b89ae114c288853b0eca1d3c21a930682cf1b243df80b1017e030407e81670bea114c96c84df260e21420b3c0b11ef602fa060c0fd1ef6214a05fc7bf01fa1b24005855b0aaa15343a880bf10a611740608607110617d49bf816710ca0dec3b281d101764ac42f3919303ba20ac630827d064a2d8c440437ba01e14543f441678bea11741bf906f1e061d9443e938921122202060c6c908ba03f442986b70d664abc43288810bde3fb205fc7bf01621d4407e86c90f82059c05f86b310b902fe2eb84530a220f9480791210ece1d241fe802d0d6e213c3eb85ef0be217cc05f816d0fc102fe22983e50a22403c3b3874907fa3bdc3b28ea30f660dec94e866102a220b433f8191090e12242ba80c1017d059e3df80b10f821b2435b86b3255e17bc3e285d708a614441bf8381201e4c1c9bf87650ed2188430e874f0dce169485184b7095a1f5c43184df07ba017403981670442209a3ebc4531fd91f1695785ef0d6e114c3e288708f83156c2aa86070d921f043ff880908a64dfc9558453260e0dfc1c0886309be176c3eb48098a9a156c2f347ff8d92114c288900f0ece1d242fa83e50bb6100405387fe8f83156c2aa86070ea21f043ff816d0d92114c2888805867e403a3ebce8126fe35ec30e811120d11f0636484530a2203f440085f50d72403c9bf876503a202ec42e800b003a0d1413b8279256220c473f827d0c411d46364880d08a603f4402875110121f042f787c5a6fe4aaa3e0c453255e209440085f5110e1f0487647518d921adc41288011e81178e110821b17e50ef60b68760870f1d9c5f2902c868f46bc3548764832b13541de40b18f7e02c436487c508be0dfc1c0847f0fae065433e8347017a203440488870d660a241c390ed104a202c3b585f509be0f5c25190ea868f06543eb847f0026006407086c90f8a117c2ad85550d66181c65985f5104a220c0dc8876832b1f5c23f80130032038436487c508be03f42ad854d0bc60d1c35d88291962117c42081950ea20cd49544841901a175c410482988be02f4406882110124abc14485ef26fe3c8a3ebc47f0026006407086c90f8a1ae435b87d7017a2034412880110411f5e2a6855b0bc6117c73f8cb0868f15342ad85e310a6217440280bd0bae32c2058c7bf0f8a1b2405887d710522104433866f02f60d1c1928fae90cf117c44f88810bea4dfc91a484b83764892420c7bf0fa21f5a414c7d701621b243e2845f06fe0e0435b86b31eba11fc43888810bde0a2426b83bd26fe188c43c85a509be0f5a3ebc0fd06fe002c1c0801308fe1f5a058c0fd06fe002c1c0801308fe02c43ebc84b10a2137c1ec83d70b6e01d2058ceff08fe144c36487c508be002c2ad80190aaa06ec35b860701621f5c441900f0bea1d940e88c9b01ce38ca3ebc5131002448405187fe8fa7137c1ee47d183763bfa3e2c6c90f8a114c2ad854d08fe1f5c3e885e30bae20043e986b7037635ca400c51115d11f5e36487c506fe422425986b30fa6221422990ed0bea1f063b584a325551efe364837f10021f5c3df87bb0f821f4484484b30a1e133c41487c308ba14ec3b2906f0d661f4a414c8010f821ae43e847c190021efc3e086c910521f0c3dd851322921d9c5f2876506a619f483787d30cea4abc85687b69053144c40087bf0f821b242ad85550d6e1f4c41487650c0e1eec005801d107e06d43db8143108120a6364845d201d1efe3e088010706123490f87d109ae4aec3b387571e121efc845883f09651f5e43388010016004c03b87d70d92117c69a882909020a42433c8570faf1f0440086c90016007441f81b5028622543eb8815026a219c35990bc912b135c22f84cd0a761d94751875102a24dec84985ef066a05b42fa90c70ffd1f0640080fd0d921f04425885109ae215c40280bd02a241143f0485789be4b62425c0fd0d920ec424083b10f82117c005801300c2505a400c84b100203f4364800b0ab600742aa845d1986) (ReplayFast.packedGroup 6 0x19c40a28a3d026a239c65f46718862030451f875b0d5a1cdc0b98b6888631d6c356873702e61484060876108621bbc37a87590f4a422c87c8661155a1e748978aa2886303043ad87370d5a19a433a832d02662de427a81730d061e0c47381730ec21bac75186710ce6159409985210cea1424282866116662cdc65f8fe50eba4a144e68f6d02a2064419a8f2f03f235b4172843122e62aa23c1c6ad0eb643e439b468390da1a0c26b878310d12de60e581c92636338465f8cf505e606dc1b18d0696e7001482a4737818219d439b86b714511cde06086ad0eb61cdc35b816d0cea1d845f287671dfa29b25b4c4dd16c3110489d4737818219d435b8737136d239e28481b706c64f923adc0c10d6e2d843348675065a1ab44a9896b09ae1f943f186710ce6198427a925b0eb618bc4b484dd0cbe3d1c8ae8bb50b3a239a5b0c0c10d6e250a5abc13712d11ab633486ad01821adc4b64b4b8afe15f47a346ad8d5a030433486751696145435b915314dd2d2e35b80c10cd22aca5a3c1f51ec52bae2bf842295cf14548a946ad8cd2030435b8a408cb74b2c52740c18cb60cd406086690cea0d9c196867124d62bac0db8d5903da1ab419b82ed13311ab617689ec8cb719a433a8367065a1ab46b186ad06ce14249f281b6818319a433a8367065a03043388b4b03963a6c942801d025219c433986750a0214d43568ae724d6341c15a82b11cca36e432d858b168d2d2e334867506ce0cb406086ad15ce391415382a51a0e36e4021814102420b7a5a3c5a10ac903061b380c10cd219d41968b0d85d2356257bc95b066e249257ac2e919f503060608aeb866a14241b393e48d070074005837f02824762220c5210cc213d45f28ef7030e11043414ae78d5a392a39bc15b06c614249f047018b0e160c46d46c5a17617a231ac15b01aa06ba2cace0d05e6378a246c49126510b0e333833906d63bec31a872e842f1a6c82540f181e2092c0108c1b15ce085c2bd85c70d2e179210bc25501e216545b4861116c107fe02786c481e307fc078859505862f12105cb1f17a2125c5e641ff897647e4078c0f1172e096458f8af702be2eda078c24b004246841f990ff1632166c5cb81ff0b2a122c34b868f16ee2bbc58e8bc5179203c401192f3009a1c2c38687370d9a1b7c38041ff842e07fc1038b57042e082c104820715d62e5c5d94217842e12345bc85950c1a2dea246c48d042e07f412580210b8e161c0ee8005048e43fc1938b76891b085c5a3821316e5085e125802115ea085c2cd8c1b0392123c2468b0c842f2bd410b8b6104422d5a10bc213042e2eca57ac24b00422bd458c826116962dbe12c8bc09697123c26293a105bd2c9e27f848b09e2429c75e83cb08512c660e4848f091a171c2c3856495eb166c57a821f04462eca57ac59b16322bd41108aea9633151c0fe8edc961b171c7e34b0184164042380c0650e022ee22cac24b0b2a0082573c25516b51656262826504d20b8a2bbc5c1058b160c34785e4834306840db42c38c222efa0a4c4c505c100860108b4b02922e5c0108b4b170615dc247848b0b160b14349865282932e045738b8300422d2c2ca848b0922010c16181488f17122c24893108e030ec475e422d8b16197a0f3c7050e7a1b7a017c597005d00860108b80837f0ee40df407986b20c82017c48f091a15ec86f4021964e2df410981e700422dbc24587010f16014c2b6803502162c640178257016a2e341f98419073a2e245c38579037a1c1439e838907620ecc03c822d17151e2e3c587009083012c07580648f171e2c6318b188f17057c573470196fa0954580459582be2c622bbc4bb0cbd079e15182b105662e0c58c8b9104de079c580426f807a4ec20f3c1e704b62e320f3c69b180500860f1857700420a8c152884117060bf45bf402180421c0476185770402079c0f28595009e2e3c1378b0c8adb122c248878a804315b4010457783c61314171456d8aee15b45c88659171500869e68021005e31bc58c4051806a1234248808500a131be24584910285318e245849125c912f625d84bc98b31c3436a80c4988f09346368637186d31167148c7704a6378a621d2d3240e092c6f94c3da5a6386a61dcc3b04aa09641258d8e987730a4631824918dd30a6126825718b1306e12a825916c9304615993f49807160c8304abb957611ac23388fe957723f42398aba887f14cc261843f0a15236e46d91cb19a60acc6894311862248325ffc6bb0cb21a7a5f9c12502852d76939854095f74e4c57d8d950496362a57dc255049e3782574cc472005227e058837f09be16dc75743d386760f4a44ec03127b1225628d939691170d7474e435183620d420dfc029037d221e28a9042910b11a481e4571866e3fa205fc4cf017d126e269849a87ef15c41fb484189222102413c579104d220e10c8fca910321c49f8487d8b823d3a43cc575185121de01c939e90e30ae49ca48678a2a4ee23cec5230f39218676f932a90af149c97f41fba80607ea429c461265d0e56291839490a311ac9454841898a48ba418c4d5261120be26b8fc4905b019c7cb482b8a464b42414c2c31d95209e019838c8a3f145466c44e78a3e209c27484e725b644d2413c51f0146100483c874b09d61e843424825866e50aa406c1f905c5202e01a90c8901308ec79947ff8cee)) (q (ReplayFast.packedGroup 6 0x53c0a98813102205c400043bd955e28f41de89ca886b2ac44f28a5d15be0ba42d5429d8d421aea072c1311eea149c072829321220c9c3228dfd21623ee416685e1066a07d47e488151d1d03960db86b3028a0394558848714b903960728fd3047f121c4d740e59dfa1da437384d7147a272c0998151208a4c8c0728163017602645fd84b283a311740e840db8d72036c54480dd0d6e2a2a06ec4d70cc64aec21a876681b71ae4098879b2206051406d8eff036212cc7d1815b06860d9c28a86b705c629740998d3504c609b451082eb0d0633f466f8d0302e216f411f40db82b605ec77f8fa3036246fc05880db01ba12cc05d834305be34d497d82e3053a007c13181f90b4e0ddc26b92bb0ece2f943b280b10686456418e8f010a0a1c04529934521351c0609987010306026433f45a789ae145452d8a1f02660bac2d3479b82621e6c4e9c34328060a4c16e8323062e3dfc12181f904ca06d487d933d01623cb23cdc6b91dfa1d9c77b8be50d6e1e6c4e98a5b142b198c3e449d39dfa1d9c5f286b70f363bf43b38ef71c8a278c4bfc66317d11e6e56f89e5077a297236cc1b506f119560558fe28b774b0427587c8877f02840c14131877e2a842dd813113a50efe1df8ac9277a45221dfcac9277a1d9c77b83bf159a1ae49b18aca8b4f017c7f8456f9dee3c921dfc5a713a615bc1df45a782620efe35b8aa0826325fc56481311dfa1dc43988371050a2852098c2ed1429026e7c7872d0db21cac373828900c240247c8816101fe0efc2d3814f02a604c404d45bb92fe2b242b78fd3159915be2b786b3159515be564856f14f24abc2f7860520322b122b7d40b15911516331851309ae1e6c95d8f8b0eca1d9c3b886550cae3c2c77b87310d464d841b5856f0b76151250acd3514294026030943706e1400e16d939890eb1364031887496af04cc5ab4fed823600d408c4fe981a60fa47cb4e0b99d6387c1578e0a98d719bc03c4b8985ce0b0a127cb891be631ac1278db49fcb370c716825519313db67b68dbc98233f2c7d7825718213f2e15282a923013f1e15b8e1096a72c545a982af16d52c5e5aa8b17055e2db27d7cc5d1b2609646d44fa5a2fa45ea6c8cafb17060a941548d909f2f000c00680b69bf7092c6fd4f6d9bf209247124f4d9a4634dc1248d429e83384c64382591ca53cce14c85ec9bbf02246ef4f238cde0a6c320862c9e07042413c4dfd8012006c0a1924a934f005c4d341f59f7e0b3c0e981f50286055c1704c6d9c5a32641258e00970b384c67682a71c192c1e5cd8b8504962c1a622cc4518da37f41258c949bfb37f4636c259049a31b276fc015000e02da6edcddb19993b2e15a8d2c9d87122ca084d8b9da2076401c811299b3362c66c4ec181122b92757ce0b1b42095c7204e9d804a357a2e5d0b30b950326a01891101620322486c025287230ec59f890d220d336666c8d949d3700f401f87c69d33073c13e8d949ccb3b0c8ed4de7826a349465c8249196d30ee0128d3d187635326efc035016d34f60128d3c9877092469547c198761f04695825518a930ee68e930b18912e4661d8b909803149480f8c0127d512ae29284aa98e309646ef4c439bce31c412c8e0898833104125825319dd310661c824d188121c66bf887103c130f66218c3c9c8b04cca0d4e1d98023d1a70cc33d0c65361e0f68d869bcb04ac0c04d87846237940858c67806a3ba25c8cb9118b7316c12d8d8698b7316c1288c669bcb08c4138810b1015362e9058d8a9b2331941258d909bc3001c0958ec09b17362c1268db49bb7332c1268cd69bab095c8dc926924a9322612b8c83054a32226e7c12124f536e66dc8dcf19d60aac7054dcf85620a946744db99b2a46ec6664db3802a001c0574d9d82a2470a6c4c0051b1136660448eea9b1f0aa45a94b9584b22e526c2c2591b69360615b8ceb0492337a6bfc5490a9640341234d798b0218da6bbc58b21c935c61158ee69a2b07b4689c03903b1341e1288cee99b348246f04ccb99ca337412b8cca99a33b942264cc7924e34d449d4127801e049c86a4cc38506237a659c601255d147e0a884d70a3d32c623990ef1d1103ee23980fb1d112f560ad8bd505c5326e3d186f30305232e2398467119531ee149927e98f3148c26e8f4698c7318c10c821f1b31318e70c82151b6503960a88efd208a4c8c3b480e521e1300e289913308ce42fa369c3990951110e23585d70801031e06384430da52fa6289933297bb14549608f3b268605ac05d902e979b1d9c7434bb38cea0c825c8cc3b1b3637941278c788e6714543998e8a971f182c3098d4c971b05145f982cc9717457c6a1431986324a025c4cc6b04a6096c6c54b879d0a3baa5c1cb83170e38441528d9e970f0acc1548d929707387c6ca82ad1c152e060ad835f21692dfe7d2870896fb148481c43bf89b23fcc3739085077d2dd65ba80ef01ea2f725bacbe901da327a365c54716e9084610886ca96f718ec31646cb80461b2a5bcc02518aa34f41278d2a96d3148c8044b378b0e18da3a6c515276a060a200c4e909d61d3420048e7a2b60512060c6b701811e0e8fb87a28eb7236c9428d828e6f071c0e482728d5b000c838468382660bac886444588ee1112218c473086119c6233916f226510c6290900f08821d9a060c0c1086219a433a832d0eb6) (ReplayFast.packedGroup 6 0x115414291650de118ce3598367036e04d42498633144305141998cbe943f0d5c9578293202a09945d946338c660d9c0db813513b6287c77e876717ca3bdc7be89c31f6e1f2250fc13506ce06dc4ed851b13ce27047be86f513e71e9499a4633a1ea0d9c0db89f309260514319815102da04d428d81870dde1b9c7c683691971286656b879f14a927cea16815102da04d4269851b13e62a349d38361030e1bbc3738f8d02c60bb41b4805d13fe07b48888cb893e704d44edd2af06ae40542cf8f050982500c30285fb04ca02c479682811e4e197c65c8d7910fa30ea4bfc62f2479224e0b6851b09a604d4a1681870ee61bbc31786e70eb23f1426882ed13fe3b6c53a47799f6e060c1fd8b5c8dfb033c02d44e7a59a48fa22bc15b0c6a035491594050edd10d629085ba813711c404d414b9d621de42b240e582da05cc4df40018d720004072898c81f30bac0a540018d72000421a86fd220604c477f81b10966115c07c8a5b02663fda07cceff036212cc7d180bb08d2028c74387710dba03e402f91bf1dfe06c425980a302b63c749cd8a1888af10d437e91bf00023bfc0d884b302622b6c56a84570bae139a448c5050a0e0c6a37ec4350dfa25fc449889113c643a47228a5a93a716948da497f800204c437e8efd0ece205677b8be525591bf64f0816d15b6000409886b715ba198c96e4435886a1bf435c898e8dfb1bf421a898d09ae1adc4c8834d02b62634000813108ce175c8b688010ed6261c2518911096634d406f8939035e0a1c283924f0c411bf621a898d000204c4288895b124a3c5c35b8990886b1ae421a8a890dfa135c000813108ce175c35b8a8b0cc62d7221ac4350df91fce77e876717ca032a37ec6b915b62a1c0b98001026244cc3cc87a31d461bcc89a84b3287e1bf2065c173259501fe0998d2e8003032c1f98001150e01fc77f87f29027394c12b8dae80ff0fcc000898d01962a1c1bb87f31e12051452c813319f60bac03f48118c1e389a3f9c3f300021adc56e898d13c205b435c8adb0cc61fcc52c87610dea1e943e447f387e6000406589d3150d032e1f98001131a1adc56e8667019627840ad86b915b614843e487a30de60ef489c84b28197199c06546fd93c21c1c37e47f183061b5e36b80fe8fdf0dd471047af869638823bac5210f923e6c96046fd8d6e2b72065d2130f321f2435c8ada80ff34d450e40018262000411680cb12d20bc426b807f124a2bdc0a8867f8eea4c3a03fc0cb12d201fc26b86b3131e4aec3b887311a6a215449c40cb8d6e01fe37e89910cce1fbc3f984d702b6032c25984731d121d943b487710ed60d7c7858ff30dba128c69a8939050e017c65880ff017602640d784f70a06141c3d789870bea21d431089750baa137c03f867f0edd1ebe7529095200a25d2065c4d71322199c3f889690672204435187af1e8a20c40658540902317bc2fa933d130d1fc6a1f86fd8dfa26423f6d2130eca474c25884af1f511bf6492833d0dfa484c3d787651b6e3a24418898709663de44ba46af8d5e35b237bc515222d1a0e27a8505084915560b98515066e1bdc1b685a7031203cc07385548b4f1bac5f28ea30ece3bd22a2c46d16b908b600085150a8a2b9c77e87670ee22f9477b8731045a0d842d393e506c2142435886010bf612b4058815b25f605cc17886b31a6a061c09786830e023cb45ea82e320c606740fb92bf0ede075c3cdc32f05a91c0642a89f28b4f08b400085451dfa1d9c77b87651d461acc3808f3d0b4e278a380cefd0ece1acc77b8683955e169e33287c8845b3bf43b887310eca3c2c00085450262169c341835f27ca142477e87651e161dc439885a70d06056c1af87671dee2f9438d85151a6a4bec11682df05c607e43cd870124662aba380c6450e011e6e3b887310b7a21545104701852e0a2c0b9886915623a3c42b866705720be40c4823b01322e42341c9e51396199c19c887b0d463cec4ed85ef267a12ca2dec66706723dda116cae709ae08b451e89f305da469a2d3cefd0eca3a8c7f58f3d1561151600084358d6e145477e876717ca10d41de84b2886b3bf43b38ef70a2a50fc35c84351fd64cd456f44359dfa1d9c77b8515266a278a1dec173258108b65738a5c819711744ba8f79130d025e05583ed02fe032c04b41678d2e059a0fac5810459059622680b082a74d643d14001826200044ad81531eea256c0a9896909ae05944c792bb0ed6128c49281f513224abc2f78605241e261a1a0c7710e620ba491f41f58fe21fb419d854482cb054c3f787f30d6607d44a58f75132225a426b892502a20cec3ba816483eb19bc2938293064e19148588857059a17840fa4165a71625a20a9c6b901cb263c35b899101b7135c95d87671dee25fa000c00101b629ac26b80e515124aec3b8873102a6036c00080e5036e29ac1408e5681cb03944df8efd0ee21cc453581539a6a053e42a89fc81cb29ac7e986b31515000606d8f7501b6039428a813100020a4c77e876717ca1aec33a92af06ae405493b94030b3e17ec302826501622ecc79684f702d6141c90a865f03124afc2bd857f20fd000606d81b701ca135c0a2829d086a4abc1ab85ef1dfa1d9c3b58be509460ef40008a5b0c0a483c52940019dfa1da4373876717ca135c28a813305d233040c181651fe23f140c383410046))) (q (q (ReplayFast.packedGroup 6 0x1a8456445f7a5f212ba2decb4702663ec20a7c5f71dfa1dc43988f7b02b6053c1b582ed0b7a34d44fe414f82b60cd419c82e303da053a380c2e9095f3bec1b584b9095e3ed22fbcf7b05eb2a1c0b983390cce056c1af8d3505be287414582ed05ea1c743d243978c96404c5a5865e83af0e5c21a81d70e0217dc44984a72112011432184dd091614dc0ad865f1f9e0f142bf90750b71224e7a88efd0ece2f947bd80cb151517de33e85f715ba129c84480451ea921d69718b468c03119c300900e8e03075c56446018ece2f943a48ef70e01075e359836703ae18041b180c10d62056c97d8537246e137406a8b471e623a4427b915a90cf25fc3cb47a58e520daa300c4dd01aa0d9425680b102b64bec0e18a7905be180414b88928e0348f431785d70e021a123cdc44701611e5680f87948f2f119c2eb8b5d0e033f847db8295870a1e5a0ebc39710ce10d40988f7b03ae0a5469a8efd0ee21cc43808ae7029d0a5652c8adb150e44cc3d186f31f41075e21a8f7b02621e947bd8efd0ece2f940ad836305be0a5414b8a7925f6219c1b380d5168e12b40fc81f7038605ac0bc80b1003e17ec4f981871e5a075c097879a8f4b10d456d8a8722661e94398885502b61d7c50e44598e1211643c2485f838e07241384397886a21d456a867d07e61acc7a885f7094e42241cb812f1eaa145477e87670ee22f943988f4310be34d479d88ba9eab0d9c44d8b4725c63cee0ad880895ab149c1f9853706ce1acc0bd866f1ea2122c32184a7211213743c790b122b604845624abf8c5e4d5a43ac87515912236a018f3090eb03541b28e9126be02c41b38f3b26be02c41b283f3086a08b44468ad51a6a115c50e8abf10aa116c3958ff310e93cee26e879d0a462d1c0ad81c325f614249a88f3b1e62418c0a08f549ef31e142dc4f779d9e17927a8c22d15b93cee1cb8f3118f1134628d84d09e470e147914f3588e203fa3f5c6630fd53c96058914e9e470f8c2114f0f84b23312617cc2f05993be617f830305bd3bd619a8f049d3f029c4814d0384b6313a66fc503035d2b3625f865e937b0d9c5a3490d9e46191429390b11d1e16bc32f46d785d20dc224ec6f31ef905c636b83bc82df3d0c4e240c789d213ac0b8816f0f5a031a21ac435093a124c0a280e306ce06ec1448e9e893b10d4566890d137a127409a847301421d3224ec67d093926f6249835319352436566843501c60b5c1b381bb06be056c5a3911d05c614241318f270d2e243245dca0327e628d2404c35f05be0b8c14a81f728691dce19c930e8b7f16a42b9446385da350221accdf10122b3433e84350a3604d424e8e8b21ea02fc3b387710c5e2f943ab87311efa30647db8183093621544e288bb09d202641c2899b0f5a3b6c4de89b919fa118c4dd449d89a604d421a851b1a064f1c4e0881b102e05cc7be91090672199c3b986eb0dde2f9438d8f0b0eb21ca417a82f70d4a0dac31385bf0939340e4f4942d151d202666f851b06ce04d44048d35168e05ac0c38be50e521d9c42a8e8b119d202609a84350a360d9c06a8d3506be2d1c0b581870dd62f9438d8f0b0e521d9c7458855144a27fc19c86670d46202417b4cfd8a4e3d4266fcacd09260d9c66f8d03037633f274fc1351971340e7bd8d029caf3c3c9f94dfd867650a2681c367036e124c67ec13506a6326c0a28cb899bf124c1b38cfd0376337a67ec49306ce3dec0db8cdf86a6337c0a2813519820da465e4cdf864e3c9a64dc6451f7130be7e082ca97f70d4c7b446bd85da017c35e8f8e97d3028464d87c88caf0aec77c449d8cae12722dec35f0b792f560b58b4786be4f92268cc2f09a12bde06c926495bf0d4c1b383331e4d2b3621a8ac895970bb44d24ac986ce1aea562c17b06b24f82550c64124292a061b18e9e81af035c8aa8f5a94f30d8c81b4a75898a3a12539c409082e142a510c1cb0012006c0e2814305a127ce30280b11e5d276e5dd8bbf0c2a2f02449c5350bf609b47978f2d035e197c28185b327311df61448285119d198619b836d0e523bdc99a463189be4f7432f44358c6229cc4ed86b30cc23bf487a876717ca3bdc7be89c3086a22ea330c6b30efa181494e8661112650b40b989e70eea230a449c1350a362704474816d02a2224c0c38a7b0dde4c9c3738d2f14e91df609a851b0efa3df4a1686f513e6279a3bec9c111d22a040b681510efa424a4edc6b3026a0d9c0dd849313b62882539c36714a706ec50cc36517a91d565398a7514e6116c5404633950629dc3aa8a7c8c6318c431947798c9218fc79786b1168e09e2318c7791ef6294c1b1863502d643f41b1815b25f64d7c05884570c6a05ac69a813509a61acc28d8a791efa1bbc5f287731fe61ca43178aa114322b1431893f314452b1652489f593ea2ac622d887495430d8c31a850902b64bec9af80b101aa070c359836720c60b8c79781f704ca0cbc3b780ad03ae44a253cc9ff14ea0bb47fc4a5386c618d469a816b21fa29ec50b8f7d050a0bb495a40918a5202423bcc3671f120fcc09a84d306c61acc0ad92fb0926294c77e80bf08ce1d9c3b5862f207e2f942518f7d0ef2217494f8edb14020a148da85a51e6a4f72529c13506c61acc28d80d5095a18d469a81c302d617bc5298f7d17ca1bd439487a5226621545114a53951a2a044ff85d7030e) (ReplayFast.packedGroup 6 0x14c445f88b90a2a430c31785f881370d9c35d82f5018210d40a78091067e0d9c0dc837101360f9c44b8289253a18147988ad727ee11846a4409b886a053c04882f501360dc419f8367037205b44d7852101464abc1ab86050162223426e87ff0bf2268443f91a30a510dc621a814f01220bd404d833f06ce06e43e6891311ba1f3c0b689af255e0ba42d5876109b22f9447f87291e620dc476d877c81370cfc4d888c313ce148405189d50512205c40d82e902660dc404d872913a245ac5be42f5829e024421a846306ce1aec28a848702da198426e864b10ea1af417a855510ba216c1bd876d05da280217ac2f511d51af60b686bd09ba192c32f85a506c210c628a8289222e11cc218876b264a1ac235ec87509ba05b429882f506c2500c32584dd11ca2d843ce906313e61ac2330c835096516e62dc89e2890f14542438821103e278c462876d09ba192c1bd8aca890f16e4330887506c2500c26e864b0cbe169428a8289222e11cc3b584a30c4617bc35884f51e8e0dfc243466190ea192c26e87bb0f72121e1bd84868b73145425980a30459118e1b386bb10ce05b404884350cc2118c56d828902a221d40c983371519118e4338435012219840a785b909ba05b41b086bd066e118c35884410df247aa231c3612806192c30286ab0162418c2318289029a4e3a35ec361280621d432584dd10b242e41bd8a7b13fe506409786bc8b7316e43d2466189661f3c48987cd09ba192c43a852111d219841bd877c90cf02440a7843513c2230c40c89e7103a1374325852101462754a0c812f0d7a0dec4d1483597ce08b2300c0b10a6648da2b7c151279114c628a860088c70b8c29a84dd0916181479889f326aa4e6208ac22b04e102461b386bb029e045404885310ade118c41a883982a23f248878337146518f631e86470eab0d843aa929c906b024408a814f0a6215bc23187978182137426b81511dfa3f248878767066a0cdc41c883517ca1d2477b86b11e6217e44338a2c8eab500c4f9456f8a620d9c0db856f13662b9c56f89c28adf0d9c2318405865a101431785151dfa430c3b3856f13511016060853506ce06dc28a84dd0916135c77e876717ca1d2477b871d0f2e288429193570f0a31e47ce850b025e10147a187551acd28864dd8ae7135917e6060929d0c0a02c426e8523263217e24dec2850c4114c61b381b70a62118c4d7c367065a4acc5868a30934329344d08fdd0ec1268652693f3142d17e6060879d26ae4c6c95f453186ce06dc4d882e908c60cb46ac446386ce06dc56f411586ce1aec0a78367036e118c048853110ea045477e8fc90ee20cdc39889af10aa280208ac091029e118c26e864b0cbe14c41b381b702da145426b81511dfa3f245b090450ece0cd483186b101762f94a019115031204bc04c8f5909520dfc2bf8e5b0bf204541e5847c8a630d9c0db88750a623bf43b8873110aa26bc4d24531935e121e77e87710e621d9c77b874917ca135c28a864b09ba1e5c42a89a11336416c7a144638122053c21a846306ce06dc35d864b09ba21d42438a8d07ce225c57982ed06f6288a243c875135e148432584dd090e0bb44ff83371e7a14c437c812f1dee3d648998a16935f0d84a01864b09ba0dec7b48f2706fe0aec254448786c2500c579885906f6121c4ff48758c96137432f829306ae4abc16e94030f4e09945a584f717651e9e90a852993e64aba231c14f0122192c26e8367036e1aec40e881906f6118c4d14487850a35021bdc3610cbe468c2d78f691ec60a5c95f423f9fa610ec52e40e5828a08fa048c43501ca053c243822d01220dec0a88fc9221e0cdc5174091845a14541b381b70f4e119c807876701222f948168a5a81230d9c04886ba887705448874091a55e17bc1ab80c10a6a05b411683f30a2a119c2eb900f0ece1dac5f28ef70946062491e861d013218bc2d285290cbe3c9c25d84df24ee0c142858091087604623d3c22d13c626bc23385d709ae3bf40998b5d25ee1d9a243c435029e039419fca5906ce06dc0a2848685eb0cdc7e440e5886a053c17a80e50f4e08b419f8efc86f70dec4f147a7886a0bd40a789e10f4b2a1c19b815105024e3a17ac3670d7610d40a785b9045a0fcc1498367255e0d5c7c981b7202a500c0ae859f0cea17ec302826504da02c41908f2d0d7e485417a847d1fd916e614989e115b616e456e87a7050a2fec50e45b986ce06dc1ab82931ed22874231c28108c50dee60189be85eb137c510865f0b663cba0a7c14f086a1e941bd89bd06ce21d417a84b3045a3a1c3b38be50ee21cc4234815b17b90bd617a8367037616e426e85250c86456c1af913e8b732a1c52c8145067204cc1af8cc085eb19f41f385b905e92a2e26e864b282525fe0bd835912fd1e960a7843506f626f43d28a8a90eb129c844804506fe16e443a4a8b89661acc7a88add151605cc5f34a5395ce298a4dec9bd159127f67af89f2937b0d9c0a78a5292ff4fbc85a437b829e0dea45dc48b0f3a148c221ceb12091028e05184432171075e19c85150cce503c7a1414f886a053c0eb4893968e1c7627b816b1f29053e0a7871d0f4b1e942539089008a4b8c4de47a589ba11442dcd089094e190c29284dd091614dc0ad90910cbe3f3c918857f078a19b42b285b92026215c1f582bb20da0b840bc91e48e3b)) (q (ReplayFast.packedGroup 6 0x202e099863719da202c2f48d0f04ae09641268cd3187e208e8bf8ce0901704cc31b86bb197e33ec1758ced0bf206c426e879d26ae1efc0f0862f0cb2334c40582550472042c61f47ef814e2b3a2fcc6bb026618dc2fc81450002193c41189128bf304cc31b87ef16e6419c41a86470f3a17a42fc8f4118c2326402182a9028204946404835a6e231849b691288fdf33b43f780b50bf230fa3f7c873203e334c3f78255083e30fa417c09111ee06ec0508cbf1036313a411c28319d91fbe6698d0f04ae33b231bc0910c6e1fbc40bc6b9147d1fbe19987ef000204d428d83310c6e0ddc5308a5f0cc61f243d186f31dfe20167fe89b08fdf0cc419983771dfe0dcca01863714c2211452f89b10a42198c0b692dd149a148c26e87c90eea1e8c46e86f3012e06240a680990a62208a31bc8050d720cc44028637000205141a183771dfe04cc3278cbd13ce0bac0b68ef31446233415486eb197607b475187ee9017288c4d18a2502da202a31bc331100a0ddc1a19403102e13744178637104520be5b983431ec200f441f81410f264da2411cae90f8220862e391f4902f205c198880506ee04cc65c84dd104232d480f81f510e643942f48f0f18652086152824919760c0c65b4817900a0ddc4108331100a0d0c099881702424da2410c37725bd207e12c8c4c90372dcc83348179a8232f441481411a4200f412a8c4c90173fec3b048058266024419583331eea27340db816d100a2ab40a284d3112a233419a86ef0d2e1b9c6628fc5004a0bac18192ea900b0cac19980911eea06dc26e84a70c861494600915b22ba04845928a0d1007073c13e8d1c8fdf4a6482347d184aa361231bc1f50c6d1f3e95183788f9b0c0c5c847c588ee0fa49738f9c8f7b0a9463947bb824a45da3dcc5d90bb62a923d2cecf0bcd14ce291848b0a6611dc1f480d316d21afc7bb47978d72298a3c3d15d22b6055c16f477d894e28f2244c16d24261222180c301060a0b7a361c51b090a1d5c361846307c6434a3bdc77b1192018c477477b80c2017c5024729825e04d49ab80008df3148c8ae46d385be137435ec3771e363c6489f87c522b519de8288d2e8c9f134c3cf463d8082108a31ac2811fbd17f60aa817727c10b5e1f4847701a60b5a2d3caa11966149c74790b1252e169c32745f981423a7a2fbc0b50a4633ca2e9cf591d7d07462fa81d089a304d426845b99a8a0ddc3f745a78cf2174a2b7cc5b0aab0964614454382064322298d4270fa1139e1339130893719dc45841018202202a243c35f0c69118e28d849a87ef00a41fb4451800225a221dc0410a8510d69dd93fa8863217c2fe4405a5de41720f9c32303e50f9e0e493fc86f7446489680eb17ad0b1e38482c70f090dc60be86bf229e07bc13c42f5a07625fa0a6c1ed029a3b2216bc655022d09163ff8528847f3a5489b416185d205820c9c381070605920b7c4671009053e9ab86d2829b1ea48b3823081370d4ca0187ff06a648ec63d81f90d7e026a0a5c6bf117503960398f2a812302440a78435029603940a6819302dd075e174882e8327129c98d908906fe01145b987930c86149426e915d23dd05be253931b21120dfc0228b730f26190c29284dd22ba1acc097816f1ede0dec17491ed0bed05be253931b21120dfc0228b730f2604bc4da8efd03ae1dc44d4873110aa3c744cc414d829603940b786b302da129c0978193029a05b40a882e905021e1c27384d915a24e1c560419385ea29820b7c4a70d6627a4844864309ba04bc4d88819008a0dfc2928367036e2dcc8ae879305d217dc19a82e503da268c2ce82811c850396072816f02961acc11f40e582960d9c0db80e482df052c52c89e102da1acc56e814d867615ba0a5c2d70c8a052c35982450916137429284a72112197c5a5812f02de0dc40a683e71fa6064a1f3c5150b4e3d0a0c9c1931405053628a837b03ae266c17684d71fe21dec031814d078a26e21bdc515284627121b8c645064e0a4c7df416f894e04fc09784dd0c8a197c2928b4b08a2422484890750b5e0dc4a0d864509ba1144253812f0916145416b816f03ae200c77e85650ece0fac5f2871d20d90dc6322832705263f44486416f8a2a3bf44118767121a2f940b7424582961acc28a822d08ce403c3b887310ece2f94122833f82da4b2a122c9e5261e0cd419c8c9b137d064e176913c829719f41b383e70d66052c253812f036e064c122816d094e04bc17a8367144a05441768bdb1ab20c9c949424586ce06dc4f489a305da35642fb8327067227020c9c4a7027a04fc26e86450cbe14945a59089091641d4122864509ba197c84484a7027e41d40b6812f03260bd61408dfc83270d9c44d890d02a24a4c1408192848b191432f85af06ce06dc84882d710322ed4336890d10ae3a3c1f5882920da0604742824516f1052e35989e115ba05b40a58a1d050a0cec0c98f37029a3dc4543414ba54a2a1c1408f3681370a4c91d8353038e052a048c14f012210d417a809b06ce1aec19f816d0cc20dc4202851501820dec41c44058876237a1b8c4050f2e05b41ab84dd01820dc4218440581824a7426e85310876181405888d70f7a3cc42fc433f8a2a16e419f89b3118a0ba43b6433f867e0d9c20280c10a2a0dee95785ef09ba0a2488b84730ed6128c31183718b4a18f432f433f89ba) (q (ReplayFast.packedGroup 6 0x192c5f2871d183e287c4db816d222a04bc254857f14de1104603426d86c6056c53c8f09210e500c4a989f9109e0af477e85150ece1da45f28ff30dce224c5358fd9017e05ac64d81af14ca09b4318489389ba224a656c5b3213e301a64dc06308da16a47c04c7b85e20cba62dc5d9014e119c83b4c5989ae3bf43b38be50ce230725fdc6b717f5313660f84d718520a4c1ab92770cbe18bc626896d254e4aea626cefd017e1d9c5578815045930a6535895321ea26da60fc64b1f0530765ed822c980f1d54600c63f20c52fee952832e97df12f432f4bdb82e630621e1cbdb24650a561e1829502c52fa6559809113252f8e540832e9797144c919845d17952ece1b08bb2979b20545e645dd8bba029c290853b0ece1d2477b90c1284916ee29085ba944328844914bdf9326491c4188e8b130625e4163800097bb48cc2898bdb981e45225d6c09917592f5e61d8ae900020e746f34bb383da45c481346f786ee357a2ddc6f70ece2f9477b85ba975b43dc0c4475d8cca05cc3ae4b7d825e129c9784b69825e129c5ab4b6185da34d44964b5d8cc6199c4af4b4b82ea254a586c98b01222aaa4e7c9cf012224a2544c0010c961ca2372c16d02a21b92319ca83151217d43194af38bd21f02576cc4904b6347256fc87705c10bde33382f695bb2bb413b46038c06420256dc4d3026a058a56ac2ed1c292b3e28e89568dcb134c7ec81350dc92b2e2308c06958333ac70f82b71b2905c605081709397272c0488924957b024448e48a791c6024445349c7917a02444504921938e02444904abb8caa109a313d24d05b90a366aa8d2b17de35f4313828d11052ae669a89308e8b16a43a28ab0954305b44db45338506028465c853318912a1e9eb8d57056e347a508c99d142227e252ec2c712c52936135914494630cd44f24a25a26a2a922e5d13f0b9513b62768fac94430b1c4904a1d85be05ac9644a0390aa24b24fac091050a0a2445149e585763da24f1c3850e923bdc7f046878bea1184343451d8bae1472412c5d71dee14721adc35b17651d6623093be8deb054441244ed8dde1bd43ac84ec93c3054426b904493ab10bc23e49af81be06d2477c8ef135d274609e8ec68fa71f4c23e49a193421fd24dfcdf719c2125c70049af9cde307c1dc8e6690732ae441c49a3849632424d0c09110d5266e0aa93c48f370e041c1879a93332d6c5cc8255160925fe042906a81e303c45cc4969987e323c24b8c98917f30fc1538c80912f225c7138e13044a302a446c88d117e302a006c003001a02ba486c03f1b6605041ca48fd8112441a45fc8bf1c49226644c8d4291eb13dc832404d809a008a387c4f5210506ae0dd81aa8abf160476a41658abe0e0c4f98164840711c455d420184021c3c6ec42018402080c47a8dae84032fdc1008c1691df23bc73483bb183923be1d983b5184123a64748da3054e334a474c2a5056233d2466c8cd1b7e2fdc1128dae919b233410c821b18412336728821d182d22fe0768ca89177148c5a548b1a07606ba446c88d183e03bc5ef489991323282032c03f008e10aa011c02300c903c60788b0491372f245dc8497163922660758bea912f225c610821f1ca1225e1118221182d225612b8e7482cb0e040b2439987620e62446c0f501d632b243fc1c91d624eb243ac10f1ad5219e01c8053045201d242dc3cb1d7d2166239885881d30204074885a90bb0204580804f18b12166233885890b70ecc1fc856b0151216623688fc908b134c6994843a63e25ba41cd1b7157a1194563483588ca240a417c7170a15147628e9360904717642ed8ace902f264c2eb89809017096465c48058142029c48247ef8a9615642f247bf8b9e19ea361c1350a362f947de86c28e8f376c66582491a0d19de0128cc48a6736cc97244d980c213647f986e70ced13b624284631e4613b2051c0a3012e024440b40a3812e18dc299814516e6122c29290890c86137480f804522ba4b8c5d680a31d421a7c9d68af08db70504971927c8bf300946b540a38d12161405145338c6e025c29981330122129c67686b9155a17e434786db2296236a36dc09104fa28342fc8ab52722029c12a824b1546334c67085df203e447c6848cfd00da2aa45f185f51a22181c13285af19b606fc68645f99a1e17e412b8259049a149c6698823272117e6687825704b20934669939119c200fc6bb80891d4248e2299c133012e18dc35c882e8913350c62782551a4505366b58d031a45028e3c787a4812f12245308a5f0cc6148404b8a59026a1f245f487a3029a237204bc48914be14845308663012e04bc05187c90f46053637985f91009028e0978be911b9025e2448a5f0a4229843318843108a13743e487990f461bcc3a386db014617e44d8816d24264b740c48a31149a026404b85230f3a1c243df8533029a29244fa8a548147148446e80a10506028c52687091492018479a45f9812250fc51f44898d7618dc09987ef028a00042fc864f197e2b8444b8899036233ec67689e705d63bcc2448a230c5e2a3492088db0ffe468c32f90e5176a30fc121824b19c11fbe4058637106a20e42f48f611ad6313c2ec87ee90731e749b88d231a86092412b8d3726da35aa41ac80b09ba18dc41c85e91ec220d40fa8c60907317e435d837510164c6c3568637107e1e7441a8dcf0ca9) (ReplayFast.packedGroup 6 0x4d0428d87f11faa2ab2024c2b90092024406d832702de258414082bb12b6129c1cb891d0676138a15dc09109ae143c74590cd0ee20cec398891d10aa34d4497416f81b6012419482bb094e0e5c140804906da02440b7872f1e8a135c37a90cd0a8214442368a2086db024419c8337125505be024836d146205ba1cbc15b0cad0aee15d8397261e0244393872f1d463d147458f3d12490e5e0488339143d0aee048815b06be2d1c69a82df02d60a04145816f0e4e1cbc38d8f451d16264419c8e3e82df02441b6833910aa24fa0b3c0db0a4a122c84484dd02ce307c1e2839682cf036c29392310916129c26e82c7057604f45ac869705c2172c801404981b601241948167057225ba0b3c0db065201240b781bb11520c9c4a987ed02ce247a0b7c04901b60ca40b78965064e16fc359896e8b7f144426b84670a761dac25187651d46254c33384390e0e259c48f8b470a0e3d6c4b18d350b7e24c20b7c16f05731acc06d416f81b60124194896f01b60124194832712a605bc48f8f172426143c3b28451106229720b7c0db065201243f187e502de1144253813f1e7505be06d852700920ca43f187e51d161da47f9909102b6202469a8b4706be02b44989405101a258c7478ab1258e259a024c0490a2a036c1948327057226dc0b6860102de299a300c3f30092036c1948327136e17ce28a84a48573036c77e8ea902e6145415c404981b60ca402481bb02cf036c1948d3502b60d7c88e92cf05c6098c0b340498a2a012426a853d0ece2f942f980db06520c9c3228515168e05ac60c889314d517ce28a804909aa14f43b38be501b605cc15cc0cb030e04bc2538c1c8093036c19483270be6012477e876717ca0ae45358bd51fb10ae62539387025e42a4533404989be036c32285370a2a0ca40b98b4702b60d7c96c92310cbe140c5ac82df10120f1415c806f175a01222f9c0db0c8a1454193832914ca3bf43b38be517b6224c54b45cb87d211dc96380d30ca90f4e19d83d28b7318bc3259201155d13ae09a895e89731fdc048886c893b018c60443bda5260ce44e64323883a10320d6c09112c1062e0ad835f143a2d1a0bfcb9715d230ec080887d04e9036e06d818b02fe2a341918be882ff036c0c58be901b6062c0bf8ae1035a279c19e871f05160d2c7b485b904fa288a0d6c0db031606b44c9418b81b605fc0c583bd151e0c8c24e43bd82fe036c0c583bd093b2ad40488994877b036c0bf818b132a0cbc0b986650f924b743d182f115a105c6141806108e205c217bd33d1551062e0c5868483332734048892683170c8c275866301b6062c4ae89c10a4228540b687a325ba1bcc53d8fd91512061a0c5c4eb01b6062c2ec81990f32147499a868113021464317800109ba3d643ce82c705760d2c60f89e51f0a0b720ccd213124d062e1bb80db09d6127400081730a42198c2ec8a150f321e8c751871b1e161bcc0cc817301b60cd419e881d10320ef460f88c305ee04bc09f813d13ca2d640c5914f02ba02642f942f789ba192ca0c84a90bd2396c937419985ee1a8c352852d047617bc25c834b0b9609dc05d80d90332277224eca15093a1e8a275c6850646036c27581ad12b913ae06d943f0b9622cc1a783770fee1fd427545cb8cc628540b987a30eea4b7437989030ae73a9c197872889d7172c001800509d61e8425186871fde2622275d3350a1a1464545800089c70db41e9c72707a63a8c78584e509c6484217ccab70122265a15ec4670ae5036e06d868481f7037c48540db81b60c8c0bf80fb057a0c8c17c895f138614548a4816d0ece2f9496584a514f90be617c892927da2f7a17cc51502e63fac1978efd0ece2f9406581870e52275a07dc0db064605fc07d82bd932e2a4428a832f09ae433c0b980cb030e1ca456940fb81b60c8c07d895f035b0d340ad82df05720af41718b5906ee1c640d68f1904c6015c3008bd681f7199c1a6815b05be0ae415e828b05c62d6406d83771e361c640d68f1902d602ec131805715d230ec30080990bd2107c0008aa71a4a143c74587650ece1c6c5f282f90312092407d88b481b7036c2754aa7869a02b40644a7f899e04d41464601a462180454544eb82fe2b242754a1f9322024474587650ee23a8c3988f3d10aa24ac69a893e89d705fc5ee84eb06461922275c17f09d51a160bf86ba8c93144c4b085d91dfa1d9c5f28ef7102a1a143408a7f05a23eda252c16d22921d9c5f28fd9094a4452275c51312de176477e876717ca3bdc40a8685154e13ac7db8fd9094b04bca0c822c865f18bc325920100010bc639484a485a318bc394428da7664aea136cc0f142905fe1368367065e2fec0db835728060a4c93b8f93255e19d417882a3143e301c140817f0a9a19240fa8d410f26197c168887d007a00dc576828c97f709b41b38be2950314a431f87a6909f143c2ec93371d1509b635b826c8c3f3bc4919426d84da187c63d8a6c8c3f09b44368a8105260d5c33a92af202a06dc93b8c0704ca187c32f81f50af630ea318c5131855189e26f84410cbd187e1b094030c920af43138c0688830d84a018cac84db31ec5fd826d036e1104614829306ae19d4957901524ee301c2fd826503ea31347a78c3a8883135c60f85a5088225b4498895325764abc3b585ef0946176413e861e88833bf43b3851509ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c2518287069e0fcc22983bf138613ac548816d02ce118c2fa87630c660fec4e9861c877f027c745876717ca133c2428801138a05b409a8fb727c50ae600084cf090a027c0b982b9069e3a2c9f187670cce19945f2931d13d5036e1df80db11d50efe04f8a7f118a3fac48b434f8002027c1a7883d21ea26ea1a7c001107a027c28a826d094a270a136c649000209b474542b99d161d9404f8a7f13be484c56c42879d161d9c77b883d150a285454140fb8396071416640f98a7211b42d492f481ef1824719409f8572027c0dd8eff01ee04cc0488efd15ce1da447186e701f234d44fc40f78572027c0dd8eff0b71027e35b809e81973a44150409f8d723bf43b486e7019604cc07b809f0eca0ae407d80f91f4646fc05d8d35144e074450d40fb922e03ec7d140cb81ee027c15c80cb11be298c77e87651f4646fc05d875914ad03de04f80f701960a1c168cefd0ece2f941df428782b60d3c40682df039646fc058817b050e16f43238f0081ef032c07b83fd0c9e18bc00082879f46056c1a782df09ba457417186bd04c6456207bcefd0eca0ae406588e11f4646fc05d81d111b1027e15c80cb013e1b4c77e87690dce03dc0998ae701f234d450040f78a2a28cc0ad8173069e3bf43b38be505be34d44fb805f050e031c23480bb030e293c7488eb90e51027e1a78efd0ed21b9c28e809f02662b9c1fe864f01f23fdc3178001019613741a7815b1a6a0b7c37c89fa813f0d3c28e80cb013e0b42063c05f050e32c204fc34f0a3a3bf43b886dd0ed21b9c3b38be509ae032c0c785151a6a03dc1468837106627b4239828700be32c407f941d013e031c0c340f79a6a3bf43b38ef709ae032c0978135000203dc4f6888520522afc4f840f782b60d3c77e805f01ed147677e87671dee0ae4065871d15ce0ff4327862f0002056c16f84dd22ba23b428e852311c91c7677e87671dee135c469828d205244cc317872911ad136623784d88da723ac57388de85a33bf43b38ef709ae28d45318885051a40a41688a508b7b056c369415382a6147209cc1390e650ae67bd82b90b7a50fc04886b31dfa2b9c3b38a6f17ca1c72390c11107ad16f67bd943f0b73032c2dc809114523bf43b38ef717ca29048148ea722663164317812f26ae28e215cc15b287e2b1477e876717ca50fc28a85bd0572032ca1f85b99dfa1d9c5f28091145205cc28a85b9030d0ae6a1f8efd0ece2f9404882b915ce29bc38ecbd50ec10ae6a1f80cb05723bf43b38be509ae14540488a411452198c3188a7f0c5e224c51e45b9812204bc09a877c857302445218ae714e1032e69a82b901962d1c0b5851521fa3bf43b38be5030e4b2c09784a704590ae61af80cb01220ae428a8b471e0e05ac5378efd21fa1d9c55785b917ca137438e42b981963bf43b388151dee2f9428a8b4709ee05ac79c90fd030e18bc15c822c88d33a1c8c68468877f000409a83be857304bc16a82cf0ba203f207bc7710dba1d9c5f280a1057209ec39080f6851718bc145446988d2462a065c6b701950a2e14582ce8e6f3d74526940081971ae406540c78a2a031a397c5210eb91c669578bb28873115421c470781ce2172093c4fd024d0ca612c832882b31e6c0ac46ff80923efa101c0e304051bd6082897e8c6f012431b46d181224c02361c15d215d1a1e7f4800c819306c406446858092492233cc0490da119ae00089ca8caf01247cf460180923ca22e5c0490f9516fe585852c85a7012416942cf80920b3a16ac04905a90b3602482cc85970124165433180920cc2199c04906650cae024832a865b012419645558cd62dea137c04904dd14ce0248ed08a5f01245a0452d809247a221ac04908690dc639b837089db217c3bc44e5a4622022271c0151bc1115e0c988608803012442b43ff809230ba1e2c35f08ad0ef60248d8a872f139420041278922049a1b6c2b31b010ca6623855481930d3406442b98a424b02065d103019611cc15c8efd0ee21b7469a80db27d20a0c05092571401032e15c910301950c9e33c90da81f702ec0e880fa81973bf43b38be50a2a036c4758173019630740c3905b12090bde894840318c10b1e81381ed0577408413842b9869e06c40b74171809204bc09a82d50c9600020b7c04906f1059e317864b017e000206dcefd0ece3bdc97085bb142a23b2024c2b902ce01244ca80db065201240b3896b064e257419c82810dea249c663835f15a9059e06d86b301b60ca40248091064e29b455a81671546032c37586f11d46128c38389cd02de2a6426f80db0c8a0ca402485db168e056c76d8503141a401c13e8e5f155105be06d832901220c9c0248a6d01961bc43a585db014e05cc2688465155a0ffc3288385072e12aa0b3c0db06520c9c024809114da2ad4333852f02e6149c0b781bb02ce0b1c23d8aad0a361a5c276416781b60ca40b781b7037602440248ab5153214dc06d8329064e01240488a6d09721a5c0b88aad02b6059a0b8c5270cce14bc0b980910a361b0c276874308ee34d45548ab1141905be04880db0652012455a816f058e2ab409a81710a6623da0b8c04901b60ca4048832714da3864a1789cc82df036c048832900922ad41938a6d02de23dca1789cd077a1c1c37f87b10cce1a8c29685ef05ed05be04880db0652012454c832714da0284141806102e2) (ReplayFast.packedGroup 6 0x1ca4331c663109d061e33e81868db7243405a46d39026384a34ecc611dd22bc2340c9f30e31168639083dc88b30b0422c439795e231840448247275a17ec94e42bd86ee3be461d413da03e387206ec69d1d762ba2053c5d9014e027c09e867d0da634d4a1f848b02b614dc26e834d05c6168416f865f1ae21d642f486db016a22949418946814f04f435b82bd0d02029c31787831e71029e2ec867d02ce0d0c35b82d10a4603744ec8c5b014e119c1cb4681827a1adc15e816d08a605b462d85d90cfa059c1a186b70ec2148c168862f0f061a023b0c0dd14a11d663ce8f788db717a405a92190f9a0cc215ec2bd0da718bc28992a72291172e1758e98857b0d2c09e82d10a46137432f85130db606d436991490ffe0d2c3b584a3057a3c747b4837902ae172c34e42bd8b4a3b9c15e87591ed51b6e1a5813d05a2148c27b84f509ba197ca0186d30ffe1b6c1bb87591e3a3da40ab85cb24ca1be43ca806d23e51d662d28ee70cfa17a428991490ed6128c15e8c3b0f820c0c1208e9b016d1b6e26e83270db62ed43ac46db80160dfc36d84a88eb3144c8a4876b094619f42f485a51dce0af446d8f6118c10af64a382bd125904f609e83c389ba4b640ad864b01f634d4404813f051904f633e817102ce04f428983c3123904f61a5813d02df06d40b7413d8696144c0b886b70cfa059c60f85a50c9603ec26e914902a21dd43b387690ed61d8413e8ef71fe61b9c25181890bb248cc31289550fc204f43ac47758c96137476d8f6908b247cc16a805d025e118a3b1c0a312991d8648c892f1e2e24fa3aec68f05991d6623389568e9705b484b91368783018c1e046d389ae1b4c26b92bb0ece3bdc3b2874b24262b3a3a5c4d725761d9c77b898522662582369c6d312391d0e5468ae10cce279c19e8db70d464ddc56b4733871e11ec0724729a116254238ec64b18f11be606c8f248da719c449145b98002143c0b3895f0b723c5c4cb444587d211120b2c56302c9080e1018859106a23fa363c5af24bd1af628084fb1f9e19b2342c951013e2982327c8b701b62452324c94f01b6297a319ccd31b76125c6e145f38c2a389a2f6c2d5024a0b322e9c18f03690a2e1459028874b137c1d2453f94f214fc95745bd8c6e0de22dcc9e701b624a22a2cd670c3635a228ec167014513ae04f80a289d32d7c58a849716d5133e01b86da894b117423988ae890b45742f6915a851b0b5414682ce88d3135c0a886c72291118e26b815126de452222cc2bf0ba612a20b2c0b101b20592146c2bf2865061e0b3817186860124977819282cf1adc1468187013e270c28a816714fa119c807876717ca05c4519816d070f04cc8ba4171830e059c1468a7d01b6307c2d28efd0ed6128c0b8885111d505c606d828d030e3bf43b38be5013e270c0a8816714fa119c44380bb183e05b428a8170852b1a04317812f13c612a2146c29502ce061c146816d070e059c0c3828d02da0a5422c815388ce054a22cc45314590a560b38187051a036c60f804902da027c28a84d71dfa05443b3904517ca02ec92c81710369062626b846d03110a3604f89bb138a3bf44128766830f059c14681871fd62b4c0b9829517ce245a14ac187051a059c7f5817301b6145426b8efd15ce05443b38a63208a2f9460f80bb02e106260318294830f0a3404f81670fe6275a0b8c64b09ba061c0c4812f02e20264254885b1cb6045a146c45902ce3fac14684d715ce19c4528445982ce0a34573809f180626b2146c0db0c96137460f84d7051a04bc0b884a90b023afc0238edb03b901fe0a8807e87ff347c1538d20827b1c24915813d16fe19541f6882a82cf1adc0b343fd84b23892168c4dd0f0d059e0b382d10c922a421c3c45314690b460b3838701b60ffc168845914a50b4697082d114c611b4a1d4387813e271497089ea82cf0ff40b380db02da14541c3870907f704bc5fc43879fd605b428a83fb08c60e1c29c446394ee114e7d98efc87f728cc1fd8a2a82cf027c0b380dd1385059e1fe92e102cd0ff606d864b0f0a506409783fd07ff0fcc2f943fd813e0ff487b942087fb270c4dc83fb8cc6176426b854485a33fac56141838ed21b9c3b38be50eca3a8c0b6813502a2411c9fc818481b70b4435c800107f643cc0008e8b0ece3bdc35b818301b6238450a88de87f7000406d809f030622e435b88c7099e440435c88c48307000487a86b90002133c28a80db0d6e14f43b38ef70eae2f9404f83fb026a02fc87e84631f6e060c31784e9070a213c04c87ad014e277c4eb933d07d2036423b842710fa2b3422343fb936a4dcc4f541658a9a05921dfc0bb238d0d3e0248f3285730d1402482cf0d0a0b5414d829903a610148a7806703de10d413c82710b2e4372136c1b51efd036e28a8001099e3a2c3b3875704da064c06d4287848609c20c9c345202a18040fc826521f6098c12181931e5909b60e581c507fd059e04f8ae71365036e35b80da82730acc65a40db8272036c00090f5013e3a2c3b387571352422c35c89c28273036c00081671fd604e453f879682cf000435c809f15ce29fc4d940db8d720004267809f01b6059c41e8e8b0eca1d9c3b48ea30eae1b9c13689c309d6054482384632646058c05d809900ba045c23b8479253d09b6000883d04d9059e00084cf013e0ae474587670ed6)) (q (ReplayFast.packedGroup 6 0x71c1bf40178022005c1c04383802202443fc4017866e0b448919409108d004600886b302de024416887fd0faa0f4c9c64011812207240e580110fbe05ec635401182c205c4359837f01220b4400d8009002e00440a084a725fa48a21c0c0910fa9071e0e381cb06c6056c172437f81221ff2168c161134107ee0e481c5225105be0b881618016157400d81610012005c2a7856106e607ea0b2c1c9038e155c06c827082c315740e481c50a9e1ae42f28af081ff1cac37387271e163a8c78f905f1f8902c626f92a080ef13d48a3406180160724882401da2f2076401f8c44803328fc009c0911299002e2ad854d00ee01842f39193016200642ad854d00c2179c8c984c7001600740098ae503ba4a940f040b198c202961bb87c080c3018405280b080ef01840588077014b11dc2b1800b003a029203bc4b900ee03fc04887e90122119c33e888921da1dac251806108ce02c40058383003a158c1c086f9089a17bc95540ff86fe01dc84484b900c202c41c188650fca21a423390ed0ece1d5c9118d3b10c5029637c879a80ef1aec0b2806080eb04dc0b0406182de002c00e84570a1a050c2988091037601d40308cb880eb1edc22b800b002601d494687d880c314c4048801d0026002c00c850d245204dc3ee80490f6e05bc26684b9222e1dc436e84730376115c03080ff014a1fa444f807717d5018629880910f6e05bc25c8473037602c41bf805d02be01846ad87e709be11d416845318a1a002c00e8143003202bc0b784570f861f9443480a1026a30e2286c55b0a9a0dfc84485e502de115c41f81bb1cfe35320b7c00b0026007400c850d15ca05bc8df80b08a1b156c2a685310016006405784c682df002c00c80af02de131c2ad854d0a6105be2ad854d02de1434298c6b90bc905be00c800b0ab64f7c2a6816f03c114360058019015e06d43e044c7801615346228b910092078224ecd931b3e0abc666445785060a043e1443182060214833910705a50f0e1f58ecf08450efe1a9860087570a5c7b4438f87a63f0a1a6c66f0c86422434f8edb21b10c1e0fb8e7c86030a4c1668353013649dc0fa42f58ffe49049b342d18b6e427215ec5b521c10a7e3008265202909b612082f4847b0d7439b40dd81ba03e2113c5db039f2a8c0488980831302444be4171907602443ed4139933a024448c40f781ee38bc71a860b1c6d03de07b86150c1e38ea07bc0f71c6103e668286130c323a0a06ec6110c363a02064c1391979031e02e846280bf1ae402f40a9855a348202fc05f1a6a017c05486b7014e03740b3892909ae257c4cb85b91e2e484c288876513061504399846d12f102a605380dd02ce24a44af88b50fda1adc4cb405f8d6e02a406e80a70b72056c1a68167132e000416f82e300be24448d583bf1315017e00081671d161dc436e87690e2224f445a805f04f614dc19880c908e6031c07f80bb013206bc27b85030a12078c15180f9039a17449c182bf10ce089c5f08c13181a16a444e40f998c202e489440c9929e05141758c14815303740b380a712be02a449e86b709ba192c60f8997051a169409f80f9116a03244948f1702a20cf4909850d0a221b8c3a08f47130606241c7897881f3029c35b89970fda0f0c49440a9927a257c198894f039e0bac6d785d10eee344c0ec81db22f239346f78c17007e159c11e805f00c6321c90e80a881bb1adc35c80f9254a05c41a180f92806029c06e826d132e1fec7b49241053e07d40f0806d0d8216dc5da8979048620c423692650eca02ec06c93bf131509b680f80db09ba07d49b881e1095201b49bc417f901630ca0b8c34301f2500c06e80a702e21fec78e91f302ae01b48a686f9048249920b8c0dd01f2036c0b8837709ba0d0c78e91f321c6361c0ab806d0cb231840a083aa82e303e41a1817f06f103e60b880a701f2462468981db1dce46d40fa84dd01b6192449e897905d609f424e40f98686500c05380dd283e09b41bb82bd01f2036a15ec94f0b9624f207cc515057a21244d989f704fa135c77e89e10ed202ec7f980f914960b446308099021e4c8c0978709149e458c2338e3085a317a43c2879d257a15dc22b40f984fa03e49108ab10bde458c99e8a56857b0af472289a4857b073c1758dae84db029c15e826d01b50af64a78803127909b61a180a701ba507c13689b313ee05b46ae8efd0cb21d9c1688be50a46196a136c515100626940b6890681bb1adc06e910304d9037635c80dd014e22d44cb82bd1d121d9490b81b51f4602ec0e891bf13150af606e80a7116a0a0c4cb82bd06ee3a243b2874f1d4611cc05382830ff60d0c77f892910a6262c0f68f69248205fc0fa87cf053e0c0c6a4843d08610af6053894f116a24f40e7805f05d636546898c0881bb03741a1809f0db103760538325013e06d406d84dd01ba0af480f81f5027a1b6c9b881e10a4612a401c88050cb2120c6248c530c36314215ec1b502ff0c941a181ed1ed247cc871830302fd037606d84dd013e06d41a180a7064a122c29880dd098e0af46ae865905a213d429185f715e50af646889f7014211cc099874c81bb06d41a182df06023be415e830707a20372053c6b7014e1c6428980db0bb20004745861f0ece4f9c4b047198686500c0c987188cc7198c4a847218df209da38cc0a700023a2c3b3875701b6) (ReplayFast.packedGroup 6 0x15cc00080a302da5064097823f151a148478a8a14847f063c19e8723047e1d0a2b9c18f0ae61d0c0b68a150f461bcc7ec457382da1eac5f28fd882eb0c044ae8b5d02ea0cf46db86a326ee26220bac95d02ea0cf49d44301a87e249c180943f13d10c0610d943f1362279c40c8a150f461bcc0c985731381002e005830085eb002c17a426d801609b232dc00b0d790ae600582b88cab002c404444180161102313c00b0c4d1926005887e8bff002c3e245f1801622c22d3c00b0b4d0b5e00582d68137002c04d44438016110a1b8c00b06e1172e005943489cb002c27245bd80162a2a276c00b09d90f1600583c48b73002c32a45ab80162e022bcc00b2299159e0058f308acb002c95e4435801610d22b1c00b20750f9e00583e6880b002c202455d801623021a8c00b06a107ce00581f28ab7002c7c34401801610022abc00b0f25153e0058bb48a9b002c8364531801646c2286c00b235913a600586be899b002c33644c780163cb225cc00b1ec510e60058eb087ff002c3b743d180163a3a1e1c00b0ac9007e005801e877b460c66c82a919f10e2e6df88951c4d0db60058aba864305040a2804527d50bae34b86ba84370a8c05141e79392024449141bda6422a6422d8aa8819303240de82b11d9506f66b082b71a41052e0a585f107fd06a60198332829732ec65e82a5196903260648cc881b7036c6c78b6a81b70a941598bae80670ddc01980db1e9e171c1b98ae910fa01241de40db829600cc1bb80a500921adc0de81a901b506f635b80a5009206f40f3901f166e21cc000805f132a1fac4c941e7837a052c0198afb00be438c175893a837b1adc0a5803306ee029402483210353148c26e813d15d1052e052804921fe171c82585e50d6e1e74198830301b605143e340db80020c8402486490cc6253202bc05719160ab463f4057854a0acc6424033814a108420780330b8e4b54771830b20963d3c5f740338092452c052841f08320ddc02b904b1e9e17942b380db014a0fcc0198d471a3a35246a0814b19e238e415881a882970db40d48d4a806702941f9814b0436092469c80330c3637c2019c249042600cc6718ce706da06a2019c033056206a40de81e71c0d086e693861b1a51052e0a58dc70c3637120a5c2491c0a186c70140db80ae179402480a50f3a051202bc049014a107c20c842122561fbc2a485c100ae0cc406d865926d64e8c0a58ba1174e183c5d240db8016170c05283770092452c02b833100120f4406d803d04de3aec35686be81b701248a5841f10e600040d18ebb060a1f1c10d80db012f1adc04b421b8092017c4a641a3973a3ffc58d4057866201248a580a5083e0dcc1bb821b07a2015c245802104de000412484e880af170c052840f0842068c2e0841f083201241e1830502fa3a4c00580492296029400487c7050609dc13980bb00ae195445288dd13c222e2190c0db0c6d086e2e18549014a107c210837322561fbc024936b274600f40a584fd07160c820d4c5790066086c1d985ff279d052e005803d00121ab40a541a3a28a06a40d18e8c877b35c41394383891a20ba194c2ff00490c9640f8d4084770abc6b041df83be08ec153832919b908ee6388c6883bf31041268253054e31ca052c2c3014a0c941c140a7987a029c15381de82a7054c11d8e41055e398212fc04910e108ee0a982b5054e3922053ce0f1906092c6f540a586ee05846af86b906620ddc05380a502c2012411d8d77224e50e46628303054e355211dc6b906620ddc05381611afa0ad41548cc51aaa08ec181943884bb098c089423b80923d820efcc4119c9054e68c8cf705523402053c16100921ae48b183771a9a0584052804906ee029c11d81df02a508ee1bb80490d724a3a0a9c0490d72458c05281611af249ba053c161014e0ddca1c8161014e054c1bb80490d72458c62a41538092186c2d2828302c2029405383770d72458c3648d7304d608ec46e8cc311ae054c35b88e0847732940248113077a34540398d3108fa10bc38340a786e61ae4024825b014a14cc04c9163039a1adc0538a4f14c6491c3b287670e2a1d2412e825f269a08ec661843915ee295a12dc04906ee0dcc35b85bd129902960b080a502c2096c25c837700921ae48b18f6124da377c61d44b984b6058402486b922c61bda1c1c05f1045096e0b083770f82058416184b904b60c0c1c1837700923d8465a82a71a3d12e60b0845786ee30ea1c1c2c302c2336412d83771a41096e181825a87030ad48c1437f85660adc680435b849a2d42168c5db0bb229f2161c6b90661096e1618d9905a20d6c12d87bd18e90d6e70782a51c350b4612a8c88858737546dc41c7969e306c57e41719706304475787d119160ab462f416f9b4e372c1548db082c31ae42f4401b9b223e92008c909002211742308902802324244808473158d0026168801102c2135c0b7886f1076071400d800903961f8c0a0809f0266201c0db8cb519760a942d5416f82c2004441d82d1038a006c00481cb09ae1f8c0a08b69013e145440381b7197632d4152880e82cb02443ef40179d163d9c422401182c205c41c182d10a26004404887df09ae0ba429e876d0eca1dc43da8ea30e620dac19a885f02ca02ec06a80170faa05ac8e840178392072c1ad4011802202443fc801705a205bc28982e90586))) (q (q (ReplayFast.packedGroup 6 0x33fa1c6c2b1056e3972172d14305c9088e1118c6281cf352462880e719450626233845d03120e320ecc1d91552118447b41d988e6117447941bd837a02440ec438d88ce117454f436b96422c441558b2c81ff03fc891801885eb4e1c49942c3856a19da12dc03903eb07d40f040ff858603fc12d8019002e0bd4048825b00320ba41c786b313210bd612d809100320124004836b131e0ba4289935324860e3c234877125e2017439892af0bf61b5c96281ed1d8a0bd21b5c25b002e006212dc09104b6263217dc1ed0b6e0bea12dc01902a20ba409b84d30c6903fe161825b0122012400480ff255e0dac42a893b0ace17ec17a436b8e5a128c07f92af0bde02441b3804900121acc1c6856724f217ec3ce82f51312205c0e7893b08aa26f207fc01905d202441b3899506760dac07f812f094e1aea12dc25b0cfa0d9c199425b87da096c19a801905d20e3c048899709ae431c048836700320124004838d0c0a17ec2b3879d161a0bd44c192611cae24f21f6c6b300320ba41c7815109ae02440248b7d0c690e36957856704890b0e1b3832d05861acc36842c38122257412dc01909ae0544174911280330b0c02480190586096a04bc6b9012e253214acef708ce175c14a42c387da027c1c6816d0a2a10cc16183fb094d0b0e161805f009228f41f6809f21ea0e32219c05f06650fb602482c307d9109e359833085870b0c21383671eea0cb2161c427031e10cc1618525094e190c0248427031e0b0c26e836711ce05545624433884e063c024809112821acc342866706720b0c253812f16c212ba213c0490122109c4a8838d07a60cec987442786ce1acc19943f18d66253a1d0ce8b12950b0e1c683a1013e01244a0894b05860cb44a186b30d0a0ce45b08f1287430e3404f804907420fb602f894287430d9c7ba838d80920e34024805f13610e364d5809112350db64a08091145103de536809112b903962b186fd003d01d60e2858b0cb2131c11b803903c100b62c386e8800750fc00186bb005a011c844803f19fa149c03a80490d2e13ac213842b089e0f8c07b828106da26244bb80e5129a0e841748433261a1d4a1b6c4eb206a1dc4398851706da1b5c4a2436d8eca1dc43a7873107e217d424c40f7871a25ac4b38963108646a48764075805a000c35d8047007e33f403a8091013e06f455a8a99155217d407b8a0d04fa1d1207bc09103a6086c51f40758006138403a89630b522ae203ac4e10d7600b4023803f19fa4224001845903b20a042ef807501ee0fb43b287710e9e3c2c398815b06da24cc4bd897305da21ec1b78ef512a90db62d48937127e0e842fa903310f6458405d9059125d03de1a08cfd01ed0d064a285a9125903de1a0836c80eb011c01f8cfd03b2074c03a894b01ee1b5a03ac1d921da1dc43988075093217d428bc6d71291126636b868480eb43b43b486e70ece1d5c3b2874f0a4e18842ea842b0e1e0f8c34f862f0a2e126497683f1077201d44a445df8d7600b4023908900861384001898d12ee16a449d81d30db62bd44a644e18d7600b4023803f19fa4224001845903b213842ef828112d5177e023803f19fa177c22c81d90a4e0a041c68963108643b41d090a50f21177e140896689c31aec293908919fa189431185d501ca1c3c34f862f0c8a13842fa89491dde261a270c6851dde264222cc1d90efe3c2c22c896b132a262443d93bf1f56257222cc7891e8a1dfc3a790ed1322261c4ba85f50a7213841f843ed83a60db60ec903503b226244bb893b01ca1d120ecc1d91312116c4bb41d988da11744b941a78c4a2ff42a040038d7600b40238039000e000c0e2847b08b20db41ed85870b5a16dc1e88c0103b503964ca85f5131100b635d802d08f6137c0728645034e3b642e841a788f6039432281c5034e3b6c8c740e5a03e03940ec40f98c0e037207bc4d7269d00b607b8527038a00b40d3912501f20fb4055842a81f3177c07c4253988638f41298c7c8bbf158c39140f98a4e03e20d3c5270092191407cc69f1fea01dc3878105021e02ac2b181a6805b03dc84482eb0d1e1a240e2911f0b0e07742ef83ad01f20fb42b18407081e19f41f98ac5223e02540168bf31e7e07142b18ade805b0a8c63686bd005a0a041c6c451013e2ab2016ce230aea3b4c1c686df005a30e207cc5270a6e03e4285817902ee007a1d6c4bb091e1bda07cc0cf00ce10041d686c281ef3af435d81c50a6e196c80f40dd81ee037430b80f88e472b1419545338a4e17440ee853300ee491238fc03f0072045a38cc091013e2aca38ad01f084514167108c8d049637d222cc50509ea00fc0238424851b1374325828d059e0b542db84588cb71e7432584dd0916056c60f865b1f9e1002388c6450e130a4c16782cd0086002a145c72324261c7c0978799051507e60fc84c681370b3416781f50086026a1a1c3430c0112a6254866c8e0f243c00f46f78a9e197a379c021173209245ad46e3a45a26fc1268ccf1cd51b6e09b894c8db30a4c16646bf80be233a35ecc6d245a25a41258ce1092e37da336c5210001198e1548d2c8ae7233c04f88a28aaf08348ed4521a45a25a412c8d0f1cd6125c73d43019ce236f412b8e2485e335ac69182571a8508fe2e683c282eb155c17140a382ea2b844ca8a8f0146499c3e4832f05e21e8a0bac1750602) (ReplayFast.packedGroup 6 0x2c3c420827510ce2bba1b5c14722fd096e10580f1809203c2105c4bb04b60daa0d1c4090416068c57c82b516110dae25d84c307ba16dc773420b88122c7c15a8bd08347175412c840916360ad45d44147838a122c24884bb07ae11ec34d86ad007e452c6bb8ed121ca160493a801f028e022401081a3000206ec1b541a3841609340d146ad8d3613fc26184f1097610ac88f917900724e1234dc3d708f613fc24884c309e212ec02486ad0856161c36183dd00723b74351806b045200840308b190b461a6c28184c504d246641bc46c380921a8c01085ad16311ab61eb8419009211ec47e85d68d4b0084351cb0504962e6234dc1bb007213fc278836b08562cd4024911e87af130c25d83d9172e0f5a1aec35d00050dae1b586a32296012459a436b96422cd400c826f06560ccc1b58b1106060adc0128b430d362cfa351c8fd004a2cfa331c46708e622b2307cc930c22325a1fdc3fb0c36184473943fb8c1e389200dcda116aa006a02bc3fb00ae198c00d468d9bf2268c71245e38d7a0002298c12b02460b3a10bc4e9011a14c410b81808aef447c38a4225844a178a22bc4570ac218cc894868f0bd210647b685770d0b196432d919e8c1f183c71546398cee3b3c7bb85e70d123aea319c63305aa1584894803d171a1bcc57184570c7219dc2f48689262d196e307861b1c5518ce2b084570cb6115c2b091290c6619de34a84210bd1196e8948f61028a18e620f8c788c6744a4931912900020e7491689bf049218ca2b0c6b90066115e22b8af0894b15842528461131118d6012926e8c570afc942446b9196285c23588ce8c4b189422d846d14a91896524845d1489158625288b28a831ae487f44b5a75a142a02dc4c50986124402d449d816a02bc21080871d0a1a247bb43f18b0e010c0ee43e38b8e161c2f543c1832e250a1d0c41901690d9e05d89e0868f017c3b1434184ca2bc20d7c2ed0c71069e2e385e6832f02444a6801301220fc40488013032e17bc30290191291065e00980c12539004e04881af1236254400983a1128a13542368831068e15c43b285ef0bea25040cb894901760d9c99e89470502176c0d392b106810d9e04881af06ce004c48d895107422514236857112820d4c19d81b91dda22921d0c1af002602444a8891b07422294818894907460f043b28767032e1aa43a480bb0bde3a94226894707c6144494d43c186763a5a1d0c01301220f043b283a10122004c1e08765248e251c9c39353129d0f060d7809112a2246c0cb906f0d5202ec7ed8948835f06bc1e0836703750f0604881af114a0a2400c8d42835f02442a0895106ce3dec1b6866706720d7c0ad894d09ae03540d78503093a1d943b48f0b1fe621ec35186a5129217bc25a940722ae34d44a28341089e0f04496449d801220c48b6849c8a8302444a684d7018241f4302894908ba15043b887311a6a280a24ec947078a25121d6c561093903ee07d83ac82eb500c0ba414f89ba053a136c1c904d90d2e151875a858f0d2c16344998092126214fc353053d131e31584c6847f072411f4623807e1bd207dc0fb001110d61a7843489c7124427144e582b61392310ca95012225ca2efc00d07fd175e0108b990aeb09345e04567988a441c5784499893202522b1c97901222a6a02dc05b003d145e15f928889c33b8404a85491691131e18a87be81e72d6c5e082571731039e07384c7186203cc64f44c781de4f4a257cb751a92328c0758bec893b131c24d4499852622421c4cc231816095c5fb421782560b3a0efc09f1261029e893878d0092077c349838927064dd42ac8d770032085c053849d06610e263498049203e449c43980a50665077e24c84af0b1617541c49127003201246bb81df203e1ae402f938110e6208a257d43d000a22043c68f6905fe0d2c195449d85fe3da2234cba3174a142a1c4c49906ee01246bb838908d11266349833288d30c946af440996062e545db4389a24e012480f869b009217a4185c7ef10e64daa152c17b065508fe2cb823e82df23dc04f88a881b7360c199801b01b6360c34b8fca81b71f1c06d8d8305463a6c1998f6106560514971866f064631e200dc0570f8e0a8c00d830b1036042c68f401b80ae0a940b78bf51b5a1f1c1518b830812006c74d83890c3236a21c4cf61043e0fcc20f8da50aea00a41da83890e7e1b3c4208ca70a86347a00dc16f1706006c08b826b0c2636aa204c7c70546206c185c0571b063ebc34b81a8854b015c1518d8301b61f1c18582a508123e945c18faf0b8e05842f3928725ad10261518d8301b61f1c185805700363ebc96a84070d1a06a2152c2a31b06036c3e3830b054a015c7d7811306ee360c34b83328617002440d86ad1ec202ac20b8409083216e467c81230a160c2c9d642a5854a3a6c08290c8854b2e0c152808f1b063044131840305fe0b72152c01b19f23a6c37a4057854a0acc06d8d8300ae3a6c5c18257049239246f6902325aa3b8c1858eba80af0a9415980571c21116622c82b3054a2ec222ccb6d05522d5202bc25500ad10ce0b68515120e00621fdcb2316620a9459743efa392197a1f6c49d07da33a41568cf087db0aac7e34223950e0fbc664421d98c6088c10e8d94815335840548d52845b02441168aac871f10547b2438d871a33546e582b51b610e361c68d170566)) (q (ReplayFast.packedGroup 6 0x239a127c7ff0785006e316823f0035036e06582450d761a641758659044a02a406d82a5049d05560aa88e6849f14dc02480090ffe40040ad835506060b8c2cd83e108862e4424380b481b7032c12286bb0d161a641758659044a0064127825301b6094c1818305172200641c0804904de1eec206908884a7006422c830304a62d9c1598bd284a7094c1ad8b4c84a70acc1288b92849f032c1128659048a0bac35d824f04a60c0c66c425380321f1c0978b831d320a0412c861906fe24c49db81388037336400c801b230509160548659009200241224225819602a400c8049066635e40f090e5014e1a5c00281711102054e0a9822504b214cc7054171814e094c00c40cb8152006402486b90662032c0b88303071a35e487280a704a730f425d8252871b1ae419883030ac10e061c0874682e3196406583770152006402481711af243940a9822504b214cc6a0422589fe1d420b8c2250031032e35c80328153006402485810af615f405486b906e60cc431983030f8e05c493b8d9911760512054c5b50b0215ec2be857f0cba16cc2a3854b019602a2142c2850031032e2a580cb0032147c142c1b700ad032e02482850d7642240a240a9803201243e380a9019214dc0ad82850d761a6434580cb1dfe123415084cb001e04ac4cd843f075d032e37080cb084d0a163598be28197006414280cb12650a1617382851581032e0dd80190f8e01241bf846d1e220e3419a81090195109e00c896b1262258c228850f0a721da47f986e719363bba054c0c9009213ac29f842680af015c054451f8092147c94240cb9f46032a064c019036e032228fc303094b3adc5c8422586ee015c0548018840b057c67640bd840a2c344b68ab3013e273c05e89e0840b2acc239896d013e273c28a80e3040a2a6c35384d50eca1da475186e702a2147c0c1904700fe34bc19a8aaf0176290409786bb28324942102cab308e625b404f89cf02da405c3b287671d462f9482380bb1d4a28920f5c04902f60d641a7826d06390766252809103b100c61d980dd0c2a09ac1328cef1956366c6eb8031040a013c2c991a503d50876112821c8ac70c045788c6101120f7c30c861b0c260e2c73c820b2042165c30382691f3222442ff8aeb0c91006e15982a9003514ce29982b5054e3842299ccf1055233a2129c253056a310466e45198a4604f227fc4ff190a0a9c64544ff856a0abc63f44bb814e006425d85191882093427f8c9c8a33029c25d8019188630dc27fc2b5187912ee00c824b04b212ea278c2fd218d12ee70484bb19ca30f41548deb024a20a225dc2b51be5124e0538d7718890dfe50680911275093e00c80491b6a1a4c730837f055a390418181251d26093a22dc5c30cf510ce14182810015102670982a91c190f7e0e281c915e10f7620c85e88517318434e863d016904fe30d922c823f2c3422d8562813711842388a948017002c259809b0546002c25984dd115205bc45e816d11ee3f246ce8453066a232447c8f690a4a190c8ae400b91ee047c249800b11aa3bbc317816f037205146b7400b91ee05bc005862f017e22a204dc8d50c96026a005c70911c6002c47c851911f622f478b88f6813723ec00588f909ba22a40b788bd0516238c149809a801723ec47b83dd0966129c454816f027e145445e8f170016238a1eec8f711f6124c28788a902de22f478b8fc911c60cd47dc43d99422477c09c43d78cde4eb21bec509017105360dd814c86d700fc299431986060caa0efc1df14190b261c18318823f047c47d41bf9cea06fc735427b91d24a4212dce231816389c0df8dd0841717342e08af083ff1fe4048886e8293342468583f9187d051e3b29246823f051c08f805f03763bfc4e380ff086622a208fc149114e05240a3811f115205bc7f588bc823f05241968667067207fc25984a7025e047a0ffc0ff138e00640a3850f1a6a2e242b9414980be051e35086371165047e380801881e30004535405b80b603c4024901e81e3047c32c811f03fe03c402d848b214e13fc27885d1028e052447e868f085103c602d848b03fe03c41ce89da81e3047c02d858d091e122c32982c901e107fe08f81ff0592016c24590a7082603c20ffd01f00b5047e25d865f023e122c02d848f092207fc31582a104160e74078420b8922047c0ff805b008e131459385d70ba23b048de8267204907fe02d82931db616720a4c48b0042175c1ce86a2828f130c25d847b07bd047e02d901f059e011c6374105954a020e048898280b7016c041820b009204141f8811f1609041625d820b0106041426183dd057e08a40a4411f96de2e62082c20b0106010c26285812036077202dc0830086082c0248147038a130c25d811f0bae4d2c04483d7020a043402d83dd038308ac902411f8106130c25d811f0ada0f7208fc08307e2051c0e284c309762e5c017822b07b2468431182748107020c204820a8107082c13d82c1009217541b5802104b615d40e2805103820f545cb8229163a2ee45df8bab161e2ddc018837d023e020c0ff8b0086d7082c1b580f08bab09ec25d84c30cb20f7213dc27b041601245e4427b841609ec204c049173109ee10580491772096c105804907622c7444d887900621cfc367827b07ae043c59a427b891612cc1b5803f041601240a383b10bae423c13d85872132) (q (ReplayFast.packedGroup 6 0x7a0b9c1730c3217ca0b9ce6f0c2e38920b8ce291cea184473c4155992637ec713414b8c1e092c3088dfe826f00fc2c3849c804b024c002850b026e016c240802482573b5c6a140c99ad6350c12c8c4e806306d42fc400d829604ac00d80c9007e072c043801f0a120584018851722960f540068155057206020aac3510005052e064801b02c200c428b842124c6107c8a583d50b0e00642df8001113618e2064c6b9019104de20584110f1e3b0c02d90b68193006c06485d1026e0afc0b0803128323b6c75e40c98036058409b80fd057e00c406440fd8a4603f209bc161003600c488f8d1b2512407c064c01921fe178a018d1270c520b043479375203e21ca00dc019003600c48948c61012f171c1624031803200c404b80c8824b185407fc61b1c51032600c803105e102964938129067a2652018c031003205845788089016e010405a87130036196407f4031803600641f980a515e213bc07980c9062a0c4c1918a730cb200641808af101120e2c07f90670c36388c2b5803081ff00641c58301013206c4085838904720f6c1dd821d1266284c4cf8e5909ae057c99140a78b9a029a064c019014a2bc404480f309de0dd400d8ee120424eb4053812b03021c5c0c781b100be361c0b48019071219641c5821d198e0cbc4ff40a794e6196406e40a5814a3b8c22b40a5814a00cc22b40a580361a3c1ba8019274a412a024cee3062a3aea00dc0490036058422b8c790066171c0b085230916006420f840b082247ec28586890d89025e1bc8b3b08ad012602484570d72006c89586b702c2171c01984c71e9e025c2078bee812f058400c899923f646747ce8eb3071e0fea02bc01924b1012600d81cb0d6e006402488db05aa0d1a024c01902c210848948145232e064c20140338a1213f428184f7062602e2012c0892099008633a93ac80370064578801b06260c54630808901e613bc010803d1dd60c8c63c8b8c8043006446d82d500be025a00dc01915e23184770855906960e5c02f801b05aa1d8a00dc0892042072c092803d20ce3b0437c8306803303fc00c838d01fe00642b0802100660dcc1bb801b1f4e1b2200cc019008603fc02480a506e60504092814524ee146200cc0ff004200cc07f8377003200941c6814a804b0064053805704a2009406440ff80420cca064c1371d3901e601c911e80af08ec02b8cc9054e355a02bc2a9056a32ea010c1550d2e1a4c0108b91003203240d483bc80431ae40aa80570d1600840218225036e0cac414812500f1008634986990d2e1ae402b815500421a2c0b8803f0a8606dc01f832b0092002429b82a51d0a4c5c883835d0be1008601081cd01fe0cac01f85431f4606da010c02100322e448c1826f0e8e0adc5b2824d169d055635c805702aa1a4c19582ff009206dc2fe81731589055635c832b02aa0064349869704a2054c18482ff0092055402b86b90012022401f85430be206da0aac0570d721a5c34586990d260124004801b00320cac181830907da091412b825916a62c5c0aa840d0b1e02a421986170c32043c6e4417389820c8202bc6b900ae0caa07fc0190092071c3c581a280af088c12981730d2e1a643498049001209b4012830300ae1f0480f942726e2010c5b99151003e04840a28f4707262b7c12e934880af1a4c345869702e6088c012830300ae1a6400c80ff07da09640aa40ff84be088c0b986b90d260064024901f095605fc07f8b5684db0ca40b9425fa81a094a111c6b906561a64345817300ae097c012869300360064184826d1a522c845918223170e29cc30a8d2684db05cc01283090d321a2c02b825f04a61a5c34980490012006c768917f04da09bc142882d0b7204840b9802505fe1a5c00d91f10d910a165398b2b0c2e2cf2136d17f06120bfc00c826d05560a1408d8a7316862cb41578b1085572cbc58982af16890a160248d1505b908ee6a9823b197909b613586c884a705cc349801904a609b4012808920ce441c111426d84a6015c0b9868b0d32097e024802504a20c0c7708b23012a0e0a129c6970f82094c3498173003209b41288c5704be312a136c02502e5094e349817304a6009412c801904a234fc6a8825f85520c92129c6970f810946181825e82ab00640248c6515fe071c2b78c35055e055462e40578d7205cc1288019039a1a5c349805706560c0c69e4245848a094c72482ab1a31094e15b82ad19ed09166e68cd7055e36a2112c04925c505ce0b986970d2600646be8d2b056e0ab46628d55044a06a45bc42258d720c620d4c0491d6d05ce34b86931abe35f40248019056a0aa46628ecd1aa904de1618d7c81ff03fc09b866a82ab0c0c04a82c88253017c4ae40db81b605cc55040db9696247a065c03f0b020782054c9fd255d01662fe826c8037197432c82250196055400d80a900b103261c08cd8815304a4024832101b5016606583328037055400d85b70cba196411280cb015201240048245065a3aac35d82fd09e2032482b80590996123c29440c981920cb418181a900921292122c1550036197432c82250196012469a80c9024a0c820aac01b164a196400c82250f8e19740658049048a055434c8332848b196411280cb0509006e065801b0655036e0ad80c88037197432c8225019602a412282eb0d761a6434580db1eea006c0648049024a) (ReplayFast.packedGroup 6 0x35ac01480310375013e1358af0809b00645784031803200c473c8e29009a318430988751ce1013600c8e29009a377404e8019022a32bc0278e29006239e48f3870d0daa184c0b88e7101864814062808081870064738822f10ea020600c8115195e038c64a8113010200a47ab80c2809b013400c803102e208ac2c0865903d1013600c8031038205c2018c019006237740c3804d045609949028c44809b006473a80311bba01341328c45021e03fc7384187803200c41a08ddc806300646b58019006206fc0878c4518c216040888c231c52394c0af8d0f26e2061c0c941bf803200c408a81bf022e2e5c63041bf837e0064578810b1846082c0e58e29041200a401882810032078c11886590db248644f741bf803238a40858c230062032c7298281032700641518209022a32bc02782ef03c900c600c80311ce9061e1b482691cc500c600c8e29022a32bc580870d0daa013c0718d6b030e325404080c3031e00c20c3c019021e186c73841158032045400c804d020631147388e2904d6184c73c4125812225c208ac1091ad503160888d6a813b081c729404d803235aa018c01907ca00a635b801900ae00a4026803104ca311457887131ce204940e08e74806300640148e2904fa015c1ba8e531bba00c405a87130206042c7388caf184604948f18e750e161c0c04e8dc11106196473d409da2fe09c2018c01900ae01340148e2904fa0a0c64a8c4518c200c413585cd022a32bc04e804f23c61c3436a80c5085e11543038e710b2e044423e8e7518460ec4108404d803200a4714827d0506394c02b8e7902e2184c7388713192a31840188b9710b604246118caf0102012c0ac8ddd0aae1c3436686d5009a03141d889d482b3006463085810456077432e8659008612a2014c01900ae38a41f98029192a31146308031022a39e40b886130b0239c423d935b003200a40188e2900ae0dd41f98c95188a318408a8e790c263c0c7384115803238a413e828304d609942e68caf1bba020402791e30e1a1b54062842f0c0e165c73a861b1ce2044461182370ba206fa018c019188a3254714827d0506015c018826b04ca32bc6ee8081009e478c38686d50ba6030a018c01918c23254714827d050605c45cb8c23006208ac6b886b91146233c0c388d0806300647148e790c2639c4141805706ea09f47298ddd04f2155c38686cd009a0ec44d7848080530064714805706ea394c0148e790c2639c4087803101121f5c8338c2302be343a018c01915e2097413b402980320fcc714827d0506015c1ba80311cea186c738810f082e104c7358115087a32bc0ac88fd04e21afc1148c230e760ee4014825282b3006402b837500363e9c5784115803238a402b83751cea186c738810f17822f0c240811500361a74578803504ca0b9208ac8fd007e441c86480870b922b72018c01900ae0dd42cb80310c0e082c2e6803f240a08ac2a18270806316942f780570062113c0878417082618743c087891dee3d1400c8e6b1c520a0c35c865d0cb239ec7a380010c9e12548769361122500c600c8e2900ae0dd45e0803109ea13dc20e85231cd6000432c8e7b092e343c01e81590d3a432447e81152409056600c803d07d202ac081904f17e62e3418d855f04560aea018c0190d0e0fa402b837507be108c02080310156040c827844727b612fc32c85bd22ba07d42b1403180320fa4211804107be0a2c86488fd02b200c20c1c0190a8903b600c81931cf5032600c80c881d70064445884a81431acc00c82af037608f405081990b76273a050c2af037605440b680a1012219d415982b50a36134c09a818503061d2c37586ef0de20cd475186e709461ac48238adb0bde3bf407680eb16c62aca15ac091155a2abc5e6822c8567006405086750a6a13742fb8c4e855f00640dd823d055a271c048816d11ee1acc47c84531e42176487e866111aa0cd46b58c1f0c02171c7a742ad9166017c0dd88a906ae0aae00c8f2683b3006424081d91acd0a9e00c9186850b00648938285012e44a2152c01911dd0a5e00c81b909110a4e00c8ae30de64612142c68f0032449c2c181f10dd20f747b680190d0909be00c848f0de607242e383c2827b00642928ec3097a14b409e8ae284db00645dd425f821e08e212ec03f2191094e8e2884084a300646b442458032032c8a58d431ad2185c6b5423b803217e211cc0191e99081600c82f083d307747738043059e0a4c0a74153803231820a7c019029e3b9c146858103ba00142e88f41188a14849d6824720424a742a88001003207142d28bff0d7613dc2008b47026206dc2ed9270829f00642c08c45029e1564123800503c20a5c167414f803216dc0a78ebd0a423d045cb81e902a60b3c5238a2f14b213541028a3d14b21ae499d8a5a840b00641408205181507a600c8c45038a153c2e78581047e4a7400c858103d22e5c2d785b7029e31140e2854f0b9e00640e98ebd0a423d040e282390d72100409885db24da13940db423980021aea0f4c1e903c1053e2c084dd029e0a343ca4225836e000c0dd42239c4a2044715421d8826010487341f18b064db20e6c23703e208e40ea8439086901961f58064832b2aac5528ab3032a2a6a0e5cee118c1071e04a84b483530c4425a41a38c1238aa0c9ce2d04b232620bfc8910129033e04290c9019e))))) (q (q (q (ReplayFast.packedGroup 6 0x15c053803f0a8623f493240a7814e00a209fc54f0d8e0eb2053c1f3000d017e23f813e800300a416082bf00020a347c1400d860e096417f400180520afc160800d00be074c0ea800107c23b6c1cd405f8ba21b841f0800080531ae4053805f0051006600c817e844700641114173803205ca0e5c0190395052e00c814a82570064095441b80321a92209c0191715055600c815487bf00641ef440d8032196a079c01901e5102e00c868c829300640a4440980322c1a105c0190415053600c814c880b006424443fd8032175a1fdc01911190e2600c838887db00642b343eb80321bca1f2c0190d790c0600c830087c30064290438b80320e2a1a6c0190699007600c801c877b006435741fb803207ea17bc01905ed0eae00c86d28753006434e43978032133a1cac01909090c9e00c8326872700644cc438d8032225a1c1c01911990e0600c889886f300649164377803222421bac0191e810dce00c8fe486d300646c1435d803231121adc01917fd0d5e00c8f6c86ab0064202431f80320c7a1a8c01925dd09ee00c827a869700648fd434180322b8a19ec01923390cce00c919e866300648ac432f803231b2196c01922510cae00c8f9886530064649432580322efa191c019191d0c8600c8df6863b0064711431b8032359218cc01917710c5e00c869e862b0064736431380322f12184c0191ce50c1e00c8e2a860b00646124303803239da17fc019192d0bf600c8e5485e700646b642f180322f1a177c0191b750bae00c8d2285cb00645fb42e3803236ba16fc019197d0b7600c8cec859300645cc42c780322e6a161c01917790aee00c8d628573006468542b580322cca159c01915dd0abe00c8b388553006418e42a180323082149c0191c4d0a2e00c8dd0850b00646cb425d8032389212dc01917b1094e00c8c4e847b00646a1422f80322faa10dc0191c9d084600c8c7684130064605420780320c5a100c0191bf107d600c8d3683d3006460241e5803232820e3c0191c2506d600c8c168363006472540ed803232a202fc0190002407c9c193130d7a43fc29040298d72017c0538001203e03b400c80070052078c7cc88910856208a076c019203e4a2487f813b0f661af2053c1b10d7200a402f80ed014e264c35b821a8363407c0b0928910e5068e12c8030831b006409d90ff0b86171458386a50a15053e00c8def049a384a09fc011014903f600c80310bb6059c30b825a814b00c400c83fd1921028e2ec8030807b0eac340400781461ae402f8007014e264a003c6b90d6e147400c81e3014a00f40ad8057000e04fc05186b90052017c69a82df1046174475a82bf01fa19b201ec0a300ae078c35c8007014a04fc01e805f029e001481093ad0d62029c5468ae1067a279a0a7c18d0146015c0f186b9000e029409f86b70a3a3da40f68eb5057e10b40a7865e831b028c02b8007014a04fc01481dd0b02162c0b386170032078c39c82650345059e00c8c9304b2389a09fc03f0a863b840448549058e480a052c01900be001c05183df03c6015c622803f027e0064622803f014a174490281b50032042c08788ef112e0f6c509413f8a8606c40ad85de814f176401440a5803231142a19264807b006401487af04b23232003c0070146006c01e82cb014a1ad41a340a5814600f4014801b000e02940b3813e807b00645788c611dc2173c04484ef01e6015c01e90671dd606c49e081c7014e148c5c6413f859603b62ec8a5e814b0064051802915e23184044801b000e029483382cb0bb2253a052c0190146078c8c8805703620e5c02f80a4800f028c00c82a300ae001c5788c6101e613bc00d827b1b0602247708eeb20ce05149d680a7021e128447a4007803200a4151901f000e0784892854b01da4a141508d7f002a311499f80b70dc60e5400040ed80320a8c00381e10a9244940768ee1267e10241268def055237a2076c0191e8203b420482a904b23202003c01905460014003803f008631147a082470ab20a845c28259117d04a600c827b050a360a051c6b9027e017c0b081290d6e00fc2c3936d005a078c05190c904ed04a60f2858726da00b4006816102521adc00c816703c6141432c80a302aa052c63b8e0d1bc60bcc0c64129803200342c3936d03c614140f2802d025219640aa814b0b29079600681e903ca00642c3936d02c20b3c80f88730bc507960f283f083d3161c9b6802d001a015c872843103c609da09fc4570032003435c81610b8e3b8c20181e90a46105420d82a71e9e4674825801900020b346c4813e83d3006420180931dc647ec4cc8095001a142c0f887ef059a030422d41e5801a4c0a0f1c37500ad064e006875c8027004c32285ed003244a4009804d083e422432292e505a905de24881770c71050600c8e6e822b2a6404f896280270064894801915e200640c980ad00261784347868915c61bcc31c81150282236a0dfc0191acd064e00c804d0d121a3c009852711b600641499128830f0064894841915e105c61d4860280270064009845722522bc420c8f6d032e28fc23988d48027006422b86b322522bc420c8f6d002628fc236845d047228dc51d81031d49045600c84e30246391a07fc9f9012224ba062c0191ab1030e00c8b34813b0f040cb809f147d0126019804881030064100404f803200fc02740318032) (ReplayFast.packedGroup 6 0x6c2ec8031037e04ec1ee840482b3000454d8963019a24840b681b70272135c2958a65056a434499c90fd1dfa114c0978a970eca1d9c51b872f17ca446c1fa9419152504e60008a99012225da092c091024225dc0ac8765027225ec09286b312f105660488977003640d209cc0911e16074443d80bb1f462552092c09112ee006c0908125032e3c244aa84d7179504a642a807c824b02444bb93890ee21cc49f98d3500f904860008620822b00040dd40ff85da01f203fc001053a002619d8091001220c49be804588e6198c9c388aa80130004253812f01221d943b492130dce002402281d707810116000876524261da48448385094e04bc3218091008a229c26c8edb12a901162539089008a190c292866f1f060d342d784008013072400483bf0fbd01f6000807d01220dfc03f876526a6048449e407f800201f4048807f127e045407f83390cce1c6c909818b12310486000837f09ae01f40488e8b206a14f449c8511126a0bd4000846d06fd0456000807d012201fc49f835301fa04e40db810386760aea07ec0011ee901fe000807d012201fc0db80fd255e0a7c49682e9018903f6000836100fe06dc09c807d01fe0cdc15d407f800201f4048807f1eea24ba03fc00106fe01f404884d70d664cec49e407d800224c41bf8efd0ece3bdc0ef807d140e03f403f86b3141e49e489980fe80ff000477e876717ca1d94751899d1f920cd40b683d9070e27bc3008499020501f600080fd1262077c4ce816d06fe14541f48efd1f9227843b28769066a02ec75186e71d4a2814236807d0d660f6408189ef026601fc9db8463024a2322081cf05053e45ca03ec0fd00020dfc49881df133a278405d8ea507d206dc08184770ef601f411741038002414c35d40fd80020dfc5048103089e077c4ce89310a2a05b407e88c906ce00040ef81b7126226740b6837f0a2a2eb408c4103800228240818a051262077c4ce837f202e1da4373876717ca14540b680fd119206dc0a88115140e048409291d7030a04bc0998a0b283227ba092c00100ba077c4ce893106fe405c3b28ea3208e02ec0db8f488243000426b8515211a2b6c0b18385141604bc43941158002405c3b28ea3208e02ec3b38be50a2a05b450480fd11920fcc08a847d01320462081c00103be2674498837f202e1d94751904701761da4373876717ca14540b680fd119206dc0a884d709be040c23d8a07022a0264089805d079a2b6c0b18a0b052a42245074115800205b48eb8185273604bc50584a7141d040e00081df036e06fa07ec15108be450484940f384ba08241da831c81bb00d401c815281a7000438c896c819b000408a40a789ee05ec05c4097800206dc202407b800247fa03ac265046d019619d83d306dd015e0008965013e073a014c001262a119c2368124803700040de401985ce06c2003c00f0b16001c1ae868f00021aec1ae813b0ce61fbc3aa4007801e001c2c581db0c8a0004007858b000e077400281db1dba174435d90ff0cb218fc01081fb13e61ac413080fc801f0cb404b8152800f0004003835d0d1e412c01686bb0ce61ac41b2800d800206dc09540078002001c2c581fb001e1a4435d90ff0cb218fc4f9803102ce1824006400f8002001c32581d30b1607ec00786bb21fe196454084e7012a13b4215842904c20e6c1e68236801f1914003d127203e21cc893901f000e003c29391250072162c0fd868f00ca18ec36383c2801f000489280050b16194c3d98553048e01d435d8265255d001e1ae868f061500060f1800f000e006c066800106ee081c19586b921fe10ac05385d0801f006c07985d102c2001c066800106ee081c014801900ae0d2480a8fcd1dca098c0ac82650b42003c43b844d0fa5003e0798161000e006c066800106ee081c00c80dd0b9a09ac08b82411dba034c2a3800f0c0e488c03d40d382c20334052801b038a006408b871f003e034c034883881f3099407e40f3819a029c00d40cd8032001c1a280570206042c00d81c5019a032c902822b050e04fa066c0190d6e001c1a280570206043c00d803f038a03cc0b0917f1f2e3b7c05b872107fa0cc413884e906aa167c27d84390b163acc56680cc81e7006435b8007068a015c081810f0216006c0e280f30ba210841ea920300ee0d3c2a3854905ae03e2079c019000e0d1402b810f0216006c01f81c5046e07340f7901f229613a403b82a904ca037200dc1e3025203cc0c98007025203cc337834f02a6195c972801b059503ce02b801903e2054c08780f3009a04a4044800706a214bc00d832b06ee0b341658eeb08462f3c2c4867925ca0d3c09083a5087107c622b812903e2006c1664129800e0d1435b8007068e015c00c801b06560ddc094836904f6054c0a284a11fce3d820bfc625054d017e2a493d480331ae4003801903c6006c103805f02a649dc410405f800e078c00c801b040e1adc044906704f60b2c1a3401982fe00642c081dd084219641d64019868605fc213805f0ba215040f18001000e0064195842a80bf10b42138343085e083c132826302c20d0c0bf842103c6000424c8cd100bd10be0b0842d084e05fc2e8848308d60292216c17f08423b742c590fb000d109e47e834382fe001c1a184219da200a21d6c03f00860004167428d87aa08ea0bfc1e302fd07ce26485a282ff)) (q (ReplayFast.packedGroup 6 0x640c8832d036e06860908002832306840198191065a16dc2e841a183220064110811d022e07a443e868303a6068435841e984420064019811d065a1acc0d5c003036d006600c85e8808f096c12581e88033064461380330816011c00c80cd01e606ac1da81498646092c1904019808e0644613803308160cb41d8828d003a0fc41518ec70cb20cbc1f281310032052433e840b113a184c18e428d8b6e0642023c0330442045c19681fb008e407c75f90a713a21be20c8c033065a05ec36085d0806708842e38033051a05ec08b858504c6023c06885e726da100c1eb8191052a06cc14f901e832306441c9429583f61e3c0d9804709d10a360198221052a1054208840708f6033414690ff0d120a840f0921f036e08620f0c5870b8e091c05c8005053e0782150c2b306320ee41924295a3420a360198287870606cc0f6807c81f715ec23d85e680670884019811702260a1c2e38f4f0af6179c003840703f60a34123809304fa01f42d780fb0a9a14dc0db428d8af6171c2f380071e9e09f403e80fb243e06da143c5c71e9e1a242bd85e7058e0b241c780a7036d00ce0198221023a09ee06a81b68067088404784030af6171c0fd81091e9e179c29383d7080e001c11e827d00fa153c2d7862d00660abc2ad42718a4e0f5c18b422180020a0c08a823c843f1aac0e9406580ca0c1c30b8302843308bc12883b90635028610480a105250856104825904b5084e08a80c883bf0d2c28541c7846e0562089c11306f600020dac28d0471069e2bd81a6832f065c30c860b060d065e0da825c82b3065c0ac810b00fa48141c641b58c1a0c220cbc15900fa042c0b7c16f032e082410c8284832f087c10982e482df06d41718215038d056603e823d02b20f540b740c584a208840624159806208f40ac822f021a18640df416f85d6084c0624159847a01f40a8c21f0189040e180825701fb0ed417740eb82420aa2050c3b9063901fe0df831b07660942032c60d0c120a4a022c99b0e0d006618a83f905fd005e03580cc80171d7c0e9400987460332000c0010016024445b8009116a22cc08a8513002e0b5c19c8f1705760d7c16540178002002c04888b7022a03f41a9810305950026000800b012222cc45b80450596005c259800900fa27d41768064802f0b2c00c8001001602444598711002e065a022c019022a3bfa00cc0010016024445b82d71166006416591e10ae212cc23680448033000400582d700fe065c000800b012222dc19c8d3506be006403e407f85ae00040058091116601fc45b8159054222ba03fc0010016024445b88b305963c5c90991e10a221d9425988ad111e20c4066400180020b2c0a8807f012222cc15684d705ae0cdc33f407f8d66000416581df02da0a1c26b827100fe0a54332863121a243f4317812f09664d5c338827a80ff02840ef4001800203ac16b40018d6605bc04888b3116a000430f84b28003000416b809105590006048832b05da0ba403e81970c963b6c00086b3024222d4459940b1141000619582ed00fa0ba40cb80910c963b6c45b88b3022a01fc00082a105950cae08a80c483b309ac196400180020762050c001014108960008224813b000404e429780020a5a09ec001027902f600080bc80b3000402c40db8002036a0cac001032908b6000822c820b0004082409b8002026a08fc001023d05be000816e80170004005414d800205320ffc00103fd0c2e00083c085f3000417c40f7800203da0f3c00103cd06660008198831300040c4430580020db20e7c001039d089e000822685eb000458642e78002273a16bc001114d0b2e00089c6834300040d042bd800217f215ac0010f710aa6000835a854b000442542a180024f0a14fc0010a590a76000886a836f00040db42958002238a143c00111ed09ee00088f084e3000447c426180022aa2122c001155908d60008ab2841f0004557420d80022a92103c00112a507de0008a6683e3000442641ef800225aa0f1c00112c9077e00088a883b700044b641d7800229020e9c0010d75074600089b6839b00044d541bd800229c20ddc00114dd06e610482e5049207a20d9cbf1046a01f2091c12325c906c600081b7040906ae10486130609064e26f8d8c8323122c02d8ebc8317081412280c8830b083410f8dd282f70a941ed80cc82cf00044ac809114d1058e0b685150df6064425884b7221614ea0b0c27d00f904e6392807c824b00045a34121800228647b984ad06ca056c4068a7903ee0ebc066875f00fa16a450c801b0a6a402c28184cb0cba018c150864d028103fe00081aa81d70004075403d857a00f2066c0ff019a02444bd813902c225e40929279255e04842f79018824b0004066809102c225e407f897b027225549a987651d463cf449084ad0249058607f80cd01221acc4bd40ff819a03fc140823c82b3117443d8f0d206903fe00080cd012203fc4aa8159037246fc09241598002033404880ff12aa3dec0db413b800206ca07fc001036e033419c835f1a6a03fc0d840cd8002258c066892102760564532813900023fac3598a9c82b3000409c84d7019a24844b1813b0e2228dc5b490d08277000406681b702b2000454d8963019a24840b681391dfa114c3b38a371dee04ec54e93470e1104ee0008963027203344908a9b1f920cd486386050bf6) (ReplayFast.packedGroup 6 0x4cc868404f808e024405e403d807a0304023809103ae034c17382350a2a07fc94e92b7017a17bc17a845d0002058c05d804f032a367403e875f036e05740ab81330b72118c02e8112809f011c0488235007a02f400081d701a60b9c024c2fb1b3a01f201ec047012200f411a80910882189c60f862f017e083a01ec361008e02440668049046a145426a853d0ed23fcc0ff80bd00024d7c17a8ab100fa07b401e4049808e02441068047012208d4066851509aa14f43b38be501a60cfc1734045a47601141df404783a6011c0ed83610555011e0e981b7022a056c1b1812101ae0bd429b899309ae07fc09280d5078a137c28181c31306132c2f7916d073e4c12022c709048607e2020d3d1080500ce019820b16e20cb4080827503da09dc196803523920b6c026820b0aa21524137834109960f241968035009a0fbc199868f07ba10341ab4033a3e605bc03e402f9ae635d43068d48804f08cc09c402182a601340118389011200840b4402380ba0062010c10b04090076044802080330064013801d0082107c2c2839d134e02dc8118087011617a436584cd027900760198027003219dc01181c5007e452c2c3829f008a043c0bd802f038218e42848087262e011c0bb80e5185a0072023c1b7008b009c00c802322960a7c2c3803f038a19dc0198159008a08bc18d80c3047a18e42848087262e10640bd81bf076a184c06682f30b6215940168123008d011633b8177019e046c20c83dd1f2e02dc3448a750089008e00c8033004605ec08782390032008c0bd8033021e06cc13284128047009c027868f0d12006433b803302b2008c0e481a7083200bc02491dd058e0b0c30982f0805f0b24136802f0c260c4a024c40f015a171c77181c90af6012475d83110bfe02a47dd83708047009c2bd804f003200cc1f58341002618e4613850704be013c00983570046033486280758312073c22a806584c202444c4404f806600640ac802707ba05ec79585b5019a4db401140478d1e0f44167829b1bc9008e07981b906ae008c1da824905dd00ce00c800100660fec0bd80270af60a0c16382c9047a18e40ce813a8067009c1d08018804f011c00c8027007e00cc86440478066000408a8380804f00cc0008283009a013c13283070062009c304838a804f05bc0238019006602d41c4804d0112419c16e83f300620a1410e831d07560ac401387050e7a209c32c8378809f0204118807c808f00cc000803100320fec0428047220e43241f683890082013c07a831d060e0fdc131873501023994145405f89f20a7c2bb4047803200cc00083fb010a0a4483382b902be086a019c0310032010c032819702e6165c02380ad015600cc2bf93db083a064c02f80cb009a082c0e582690c9214341ca405f806205cc0cb85970bb20f7c2de864b0d0e017c08f825d049a01d410040338062010c0b980650065011e03280cd008600c400c804700963afc30c80f280bf133402f40758b9a40843d38fba80cb010c00c8159006216dc0b9404b80620974180824d22fe0802023c0cd00320e24180804b07760a3c1c54043808600c40328019021e071c132823a8087006421d810f006217642ed8075008e3b7c02180832112050a023c019087602ac23d8417008e01340d8802101d5020e05b80890c6901d600c803f0409012e1c48031020603ca023c0190066043c11e85810032032c018860d008e053c17e8089047e408432c849a808f00c4306824d0b0200640658033008e043c0af82f305be07d411f85cd224e126c77040478032043c1174033819a00c407980330c320a42019c031019a03cc12b803301fa0c02019c019019a00c4079824d004602240ac83df0196065c2e6813f2041008601083d703a5008e19083b50401006600c8023008e1c3c003805f03a6006401981210095017e2938316808f006401885db008e113c01980cd044e46bc3b8873100be048402b809f130a0a043b986d712ae3c2404e405f8032012e0db80c88087020c15a403380320884021811706ba00cc0184043804600640a9835d0062010c0258ee701f20192025c01900620d742db804a8087088423d80190062176c02f8131089e008c10a815306ba023403a83e100860afc0ee85812286019413282e080eb00641ba80310bb6085431780750cb20e3203ac075142d0236018847b089e3b6c3178375044e01d60af8eac80bf006401885db0bb2088423d802309b6192c9f5810480470064018815306ba174401180470796012e03a8064808f00641ae80310442045c019c26b032d008e00c81531d7e032400ec225024206da00cc033065a006400e8b29003a0334019805f02aa02840a483b9008d007604680330032088423d85e90d1e0cbc33e832d0b0e42641d8805f02aa038c0a58211041203b4183804b0b22008c00e85d107e20a8c18e889d05b9008e2b481fd0046127c367408d80660064046822080bf006402f8033044211ec2f48695081203ec20d8ecf078e0234089819b036d017e00c80330442017c046c1090255017e019832d26ba161c02f8ed504e9017e00c8033065a4d7402f8587044216bc35982750b82181c23b909880bf0064019832d0b0e106c204822103f617a443e8f4f22561fbc20a84770b86017c76781d304561974358812704ea02340d28529030100660198221023a))) (q (q (ReplayFast.packedGroup 6 0x2026c04d000101260248000808f011c000404380860002046c0ad0001022e088800081070434000406d80da0002040c0d9000101de06a800080cf019c000407382160002038c003031901be0da812a80d7000c168401b813e006a034c00326d900b6001802c80c3000c374405f80063d3a02dc0030bc9016600185e880ab11d4066405187220332027c47b0199013623c80cc809301bc066404780e60332022c0710199010e03480cc80830e9c066402b89be0332013c1f70122255a012cabd03a100860d681bc803f05940f8401d82b6195200dc00300320d4c00d835306a2011426e848b036e0abc0e980550cea13a41cb835502ae46ca00dc4dd0f5200ec01b84f70a461b8419386470bd60372009c5b7019900460b98030801f0b345f982d48007000c00782130032003c06e80030752011c0078011062e007400181150475004600c800f01ba1914892400f8042003c2e382470126001404a801b0026006400180470d12004403c858703ba078414f91a1163205c401240118726077a007c00f004246840018019001e01e401c866f002607ec01081eb0276030c008829f008e10442038007003e3d4c16790892329008600980030041004600c800f00f2161c01c81dd0cde004c00180010022033403581150042012407340118762003c00c803900f219bc0098003000241cc0f5813b01cd003e0138013054e00ac008801b067a0e4c1a5866f065a029c3c780290766033400791b48023000c101801101be013a013c013065a011c001802708fe00ac1ac80df017900ae0098003052d009e00983930006101c90f82968037004c00c8b970006045420240138032000c6338019006a000c00080470036020c0098419083e103c02f8137172e130c02d8051088e0334013827f013609b2013c5030a022e745cf83b308d1008608a812a803702d4001c04d0006006c042832c80370134021804700360e4c1a580cb0042010c02680030af6171c0fd80270aba166c2cb9294804f19bc0108043009a006c001857b0b8e179c0fd8007049e19741a583930b32166c2cb85ad1f9e111413c82d9061e0da41c7817e804309ec010401b8086000c2bd85c70bce009c02681fb00421744773804119fa01f42ae85a71f7605842cd8059021200ac2d6801a805700ac0c28e1680b309e418680070dfd007e12080e5003d01262e3808f00c2099c1a78246804f000c0428043009a0cb4023834b07261a2405c80270462010c026832d0696011c1c986890172000c2bd85c70bce07ec131859b022e0f0c2038f530aa9009e036804880070084040802100ee010c001832d0696011c1c9868901720164066833d054e0ecc0148027022e098c06c80d1052a20e2014c32305de095418e40278042041c00182a700b20cb4013826500361124014405980060a1c001804700861a24037832d06960e4c05c8049865a025c1ac80588007010c2c3800301a60062001c0430b0e07ec01080470006102420d801900723b740338049001a1e940cd80c08093068400640038042010c0db812100064682021c04d008601240a982fb016101d60428152808701340a980750042033475f80a90086021405040438766010a024c021009a0d74023831707ae01d4024807782220062024c049014901d602681530042011c00383170cd206aa026c0810043022c010823a809300a492980748043022c067802122fe0812010c0190116012401080cf015a02ac1ef810d172e0dac2bc8073045208ec248802106d6075414f83df008e0f5c1388657013a1904893808d09c223d41a78443025a09a40f94049819e02b404580ab009202dc1384049819e022c023804d0926407c18b804900ed02de89282048117033c00c808b015602dc20183d701ae12440be82af1d75035e055810d01ae15e42dc807d0d0e01a413e801b04b9039614f849102fa06a41a740b78116033c2f080ab003200d408680d7008e004c1ea914b00be15e4248868f0a6218e2045c0cf003200d405b902301ca2e5c043808b008e1a243478bee81cb011c1a083eb0d123a1206bc083134d033e06780c881a701cc76e40cf880a034c06180cf0255034e14f80790031033e06784050cde0064120858703f600e476e807922a215e42748299063e04641c791a0819f011c065c689017103060ce819f07fd02f629b82a501fe0df42628cde816319148c4409d85824492046cebd0ca2407a041c1c50392004a027c3a3079e02c484c40478d2a1494293804f214e011c046809d0106033405083b301530c8c0d1831c81430a4c0d183288107149c02386950032020c279809d0192041c8278074813b1a54293804f0032020c8bf810b047502360278085972e0062041c6950a4e02d4109404f8d2a149c02780b50299013e02781530103042c00c404f8d2a0812014c0cd005211940e74047808e1a5402780190102044404c80c881030264109404f8d2a011c04c80a4809745fc11d4049821a0062023c6950a4e14940238031044e176c02b81e703c604c40b686ec808f149c0238001016a09fc1084047808e149c34a80491bbe0062024c04b021e08ea023c2530d2a010e0528111008500f60238091009e000401e82f9046a034c17385151e2e06ec0ff804503ae0124023809103fe00f417c823501a60b9c28a8f17037601140eb80cd09aa) (ReplayFast.packedGroup 5 0x15a010c15b01220d7c14e85cb00a605d200ec0090332024414e8037024a0074971400b8126002a00bc093001b002c03e80091a6a0662004c019031e06dc11e8009000600f414185d9010600c404b803f00190026013802b005e009411c8405040a0224011826b0012006400b8047008a0082004c0092659008e0128239080a00ac0138023008e011401a40258056009c012803f025600640238101037e03bc0f2403f800643fa01ac089013900960158027019208ec01f8089004a09ac011809d008d00be0158027006a00bc02580c8805f009c0158035005e06fa01ac239080a022400c80350136011a015c02b0082016410240418056009c02080c90316012401f81d507310106015800307c6161c095803f07320122015c1bf000600ac0e28041019208ec0448049203e163401290211502074a024c08500fd0106015802f805a184c179402b8472101410285c7083e017c03f4027801601f2012c02f171e353c30c8d7a80430f9c04a400b803e00845cb800b0479008601081fd00dd008e257808e8043007c10285c700bd007e062823c801705441174001800600f407b802110621d9c77b80010c5e3ce2000c0030002007c260800a803f008407b846d10621da47f980030046000426b801f0cbe468c2d285af03a63f5c25c80aa800303dc000802100fa018c418846d0b521da47f986e7275e06ba010c00101ee00840b3845d206a1dc43988129015e00840b3802b004a000407b845d206a1dc436e828900462b2a010c02b036e03dc0108473037e015403580ac804300240158025000203dc040804d0152111c2f7860507d2008401386a9028d00ae015816700123fbc0528093009900ae092850302b614dc01584cb024a142402480f708ba40d43b2874f0a0e13dc1af82bd02b6007c1cf80410b96407421b80270176014488e8093009e023421240498bde17d483e80208087012402183fe8003029c000809901ee081c04f802513c202ec233845d004e059c1f480a0814f026407b8207013e06dc0df4001840e026407b809f036e000423781be8003081c04c80f7013e00944f080bb1dfa1d9c5f280db036e14547a580008133081c04c802701ee113c26b80030bba00f204cc099026a02c4053409981ee027c012851509ae031c04c40b1825e04cca0c8304815f004c0f68047046d029605280df24b902b602c803081574adc0b340a98012013422540a792b60244078409981ee027c0548025036e026405389e08153027c9918024814f02ec08940a581be402a050c009088d027607180ae8137038c059409581c60382049c0e30229000608c8000811f046c000404f809e)) (q (ReplayFast.packedGroup 4 0x9cc5b881a5000e085a002c009002a101c20a8011030e171c162800f07260a7c002803705ee3d4c1694009802a0044000801900f200240c385c700b60b141b98283050a0adc3ce814505b9005600180a30079004600c8001083203741ef8011013a021c00a85ab00f50046000809d0112106411d40018006007c013802b0826008c0fd81d30a6a00f4013802b0022013c2f780c304a208f41de821f0c2e00c4208838f04320c6c033806d076e13a4000933905560082011c0230021007e03e80270056007a013c01101160062011c083003100460158011003a01840168585005e009c19e81d90052186c108802301d9009e0158011003a01842c2801900e6009a017c02b0032097415380730305009e013807f008d00ae01580850af6016c0348032805701d4042801900e6081200ec01d0446186c3098302804b11cc2308064801300241854023801203a2010c00903dd007611181410c220c2200dc471002f024c0df40098012027c0db8efd0ece135c0488003003200f402e8815002e000400d822d017e1b943cf862f0e12073200bc003007a3bf43b38be509ae446c99c8259047900260048018801b161c76e4009803a005c006808b00e600240cc809100ee0a741af815b024a0af402184f702d6141c0bc802100764764212824509a2) (q (ReplayFast.packedGroup 1 0x1e00380050039001e00280010036004c03e800b0001001600a841100121c7400c8009002a105400881fb000a161c01c800d045201c4034802d04ea) (ReplayFast.packedGroup 0 0x1803d000201640514001800a000400b800303a6001c00086050049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30161 : (runProg 6 (evenMask 217) (s30161,get4 s30161 0) p30161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h22 h30 h56 h64 h76 h78 h87 h88 h91 h92 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30161 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4204,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,Z5371,Z991,Z991⟩,⟨Z1967,(R Z6797 u30 30),Z1967,Z1967⟩,⟨(R u87 Z2831 87),(R Z7603 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u22 Z1216 22) 56),(R Z5733 u112 112),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6983 u30 30),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7837,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z380,Z4876,Z380,Z380⟩,⟨Z1495,Z6050,Z1495,Z1495⟩,⟨(R u109 Z2323 109),(R Z7253 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨(R Z665 u78 78),(R (R Z5167 u78 78) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6410 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7401 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3827⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1007,Z5407,Z1007,Z1007⟩,⟨Z1989,(R Z6851 u30 30),Z1989,Z1989⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7652 u30 30) u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4751 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1305,Z5762,Z1305,Z1305⟩,⟨Z2201,(R (R Z7059 u16 16) u30 30),Z2201,Z2201⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R Z5064 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1518,(R Z6234 u16 16),Z1518,Z1518⟩,⟨(R u45 Z2339 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3609⟩,⟨⟨Z758,Z5200,Z758,Z758⟩,⟨(R u43 Z1789 43),(R Z6472 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7434 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1082 87),Z5615,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2038,Z6913,Z2038,Z2038⟩,⟨Z2979,(R Z7693 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z318,Z4778,Z318,Z318⟩,⟨Z1342,(R Z5810 u112 112),Z1342,Z1342⟩,⟨(R u107 Z2230 107),(R Z7180 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3319⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5116 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z6280 u16 16),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7333 u16 16) u88 88) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3652⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5263 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z6586 u30 30),Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R Z7457 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4552,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1185 87),(R Z5646 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2059 56),(R Z6937 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3105,(R Z7764 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z348,Z4837,Z348,Z348⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5868 u112 112),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u45 Z2299 45),(R Z7218 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3418⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5147 u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6330,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2519 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3741⟩,⟨⟨(R Z934 u86 86),(R Z5298 u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1889,(R Z6752 u88 88),Z1889,Z1889⟩,⟨Z2777,(R (R Z7568 u88 88) u92 92),Z2777,Z2777⟩,(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4216,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z5375,Z995,Z995⟩,⟨Z1973,(R (R Z6819 u88 88) u92 92),Z1973,Z1973⟩,⟨(R u56 Z2841 56),Z7628,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1221 56),Z5741,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6997 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 Z3186 128)⟩,⟨⟨Z388,(R Z4884 u112 112),Z388,Z388⟩,⟨Z1500,Z6094,Z1500,Z1500⟩,⟨(R u109 Z2327 109),(R Z7258 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3498⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5173 u78 78) u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1754,Z6426,Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z7412,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4280,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z5598,Z1018,Z1018⟩,⟨Z1993,Z6863,Z1993,Z1993⟩,⟨(R u113 Z2928 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z269,(R Z4758 u78 78),Z269,Z269⟩,⟨Z1311,(R Z5769 u112 112),Z1311,Z1311⟩,⟨Z2205,(R (R Z7109 u30 30) u88 88),Z2205,Z2205⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5071 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1558,(R Z6244 u16 16),Z1558,Z1558⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7302 u16 16),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3615⟩,⟨⟨Z773,Z5236,Z773,Z773⟩,⟨(R u107 Z1827 107),(R Z6486 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2647 56),Z7440,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3881⟩⟩,⟨⟨⟨Z87,Z4464,Z87,Z87⟩,⟨(R u22 Z1096 22),(R Z5620 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2046,(R (R Z6920 u16 16) u88 88),Z2046,Z2046⟩,⟨(R u124 Z2987 124),Z7728,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z328,Z4789,Z328,Z328⟩,⟨Z1353,(R Z5823 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2239 107),(R Z7186 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3339⟩,⟨⟨(R Z510 u78 78),(R Z5120 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1602,Z6296,Z1602,Z1602⟩,⟨(R u113 Z2507 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5269,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R Z6594 u30 30),Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7474,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4026⟩⟩,⟨⟨⟨Z174,Z4568,Z174,Z174⟩,⟨(R u87 Z1189 87),Z5710,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,Z6960,Z2064,Z2064⟩,⟨(R u109 Z3134 109),(R Z7777 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z357,(R Z4854 u112 112),Z357,Z357⟩,⟨(R u12 Z1425 12),(R Z5984 u88 88),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2310 45),(R Z7227 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3439⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5151 u78 78),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1630,Z6338,Z1630,Z1630⟩,⟨(R u49 Z2524 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3760⟩,⟨⟨(R Z959 u23 23),(R Z5306 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1918 109),(R (R Z6767 u16 16) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7579 u30 30),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4229,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5381,Z999,Z999⟩,⟨Z1981,(R Z6824 u88 88),Z1981,Z1981⟩,⟨(R u56 Z2847 56),(R Z7641 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4686,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1279,Z5752,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7003 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z3196 128)⟩,⟨⟨Z397,Z4893,Z397,Z397⟩,⟨Z1507,(R Z6170 u16 16),Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R Z7262 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3510⟩,⟨⟨(R Z746 u16 16),(R Z5182 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,Z6442,Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z7421,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4308,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5603 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2012,(R Z6885 u16 16),Z2012,Z2012⟩,⟨Z2965,(R Z7674 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z295 u78 78),(R Z4762 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1321,Z5778,Z1321,Z1321⟩,⟨(R u43 Z2214 43),Z7159,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u12 Z470 12),(R Z5078 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R Z1570 u78 78) u86 86),(R (R Z6256 u16 16) u92 92),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7316 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3619⟩,⟨⟨Z811,(R Z5242 u112 112),Z811,Z811⟩,⟨Z1837,Z6528,Z1837,Z1837⟩,⟨Z2664,(R Z7447 u92 92),Z2664,Z2664⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4520,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1102 22),Z5631,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2050,(R Z6926 u16 16),Z2050,Z2050⟩,⟨Z2991,(R (R Z7736 u30 30) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u87 Z332 87),Z4797,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1357 u92 92),(R Z5831 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2244 43),(R Z7192 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3375⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5126 u78 78),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1608,(R Z6304 u88 88),Z1608,Z1608⟩,⟨(R u113 Z2511 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩,⟨⟨Z907,(R Z5280 u112 112),Z907,Z907⟩,⟨Z1879,Z6694,Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4044⟩⟩,⟨⟨⟨Z183,Z4584,Z183,Z183⟩,⟨(R (R u87 Z1195 87) u88 88),Z5716,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2068 56),Z6969,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u109 Z3143 109),(R Z7783 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z365,Z4860,Z365,Z365⟩,⟨Z1466,Z6006,Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R Z7236 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨(R u45 Z627 45),(R Z5157 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6356 u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7374 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3764⟩,⟨⟨(R u87 Z969 87),Z5344,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,⟨(R u56 Z2790 56),(R Z7592 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩,(R Z4167 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4234 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z5397,Z1003,Z1003⟩,⟨Z1985,(R Z6842 u92 92),Z1985,Z1985⟩,⟨(R u56 Z2856 56),(R (R Z7647 u88 88) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z247,(R Z4704 u112 112),Z247,Z247⟩,⟨Z1286,(R Z5756 u112 112),Z1286,Z1286⟩,⟨Z2176,(R Z7007 u30 30),Z2176,Z2176⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z403 u88 88),(R Z5057 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1514,Z6182,Z1514,Z1514⟩,⟨(R u45 Z2335 45),Z7288,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3581⟩,⟨⟨Z750,Z5195,Z750,Z750⟩,⟨Z1780,(R (R Z6458 u30 30) u88 88),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z7429 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4428,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5609,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2021,(R Z6905 u88 88),Z2021,Z2021⟩,⟨(R Z2972 u60 60),(R Z7680 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4771,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1338,Z5789,Z1338,Z1338⟩,⟨(R u43 Z2224 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z478,(R Z5082 u78 78),Z478,Z478⟩,⟨Z1576,(R (R Z6260 u16 16) u30 30),Z1576,Z1576⟩,⟨(R Z2456 u64 64),(R Z7326 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3635⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z5259,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1853,(R Z6574 u30 30),Z1853,Z1853⟩,⟨(R Z2677 u120 120),(R Z7453 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4536 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1111 22),(R Z5638 u112 112),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2054,Z6933,Z2054,Z2054⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7754 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u87 Z336 87),Z4831,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1398 91),Z5852,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7200,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3395⟩,⟨⟨(R u107 Z556 107),(R Z5141 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),(R Z6312 u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2515 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨(R Z930 u86 86),Z5291,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1885,(R Z6722 u30 30),Z1885,Z1885⟩,⟨(R u56 (R u22 Z2749 22) 56),(R (R Z7522 u30 30) u92 92),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨Z190,Z4616,Z190,Z190⟩,⟨(R (R u87 Z1199 87) u88 88),Z5726,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2082,(R Z6978 u88 88),Z2082,Z2082⟩,⟨(R u109 Z3151 109),(R Z7791 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z375 u16 16),Z4866,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1491 u30 30),Z6034,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2319 109),Z7246,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3462⟩,⟨⟨(R u109 Z659 109),(R Z5163 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1672 u88 88) u92 92),Z6386,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2532 49),(R Z7389 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5363,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1956,Z6787,Z1956,Z1956⟩,⟨Z2827,(R Z7599 u30 30),Z2827,Z2827⟩,(R Z4182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z5372,Z992,Z992⟩,⟨Z1969,Z6801,Z1969,Z1969⟩,⟨(R u87 Z2832 87),Z7612,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4648,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5736,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6988,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7843,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z381,(R Z4878 u112 112),Z381,Z381⟩,⟨Z1497,(R Z6062 u92 92),Z1497,Z1497⟩,⟨(R u109 Z2324 109),(R Z7254 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5170 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6414 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7402 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4250,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z5410 u112 112),Z1008,Z1008⟩,⟨Z1990,(R Z6852 u30 30),Z1990,Z1990⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7653 u30 30) u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z262,(R Z4752 u78 78),Z262,Z262⟩,⟨Z1307,(R Z5763 u112 112),Z1307,Z1307⟩,⟨Z2202,(R Z7062 u16 16),Z2202,Z2202⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z5065 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1546,(R Z6236 u16 16),Z1546,Z1546⟩,⟨(R u109 Z2360 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3610⟩,⟨⟨Z761,(R Z5203 u112 112),Z761,Z761⟩,⟨(R u107 Z1815 107),(R Z6474 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2626 u123 123),(R Z7435 u30 30),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4450 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),Z5616,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2041,Z6915,Z2041,Z2041⟩,⟨(R u124 Z2984 124),(R Z7695 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4779 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1350,Z5816,Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R Z7182 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3321⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5117 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 Z1599 91),(R Z6286 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u49 Z2496 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3653⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5266,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z6588 u30 30),Z1863,Z1863⟩,⟨(R u113 Z2712 113),(R Z7459 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4012⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4556,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1186 87),Z5652,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z6942,Z2060,Z2060⟩,⟨(R u45 Z3108 45),(R Z7772 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z353,Z4849,Z353,Z353⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5968 u16 16),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u45 Z2300 45),Z7222,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5148 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u91 Z1617 91),Z6332,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2520 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3756⟩,⟨⟨Z936,Z5301,Z936,Z936⟩,⟨Z1890,(R Z6755 u30 30),Z1890,Z1890⟩,⟨(R Z2781 u120 120),(R (R Z7569 u30 30) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4220,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z5376,Z996,Z996⟩,⟨Z1975,(R (R Z6820 u30 30) u88 88),Z1975,Z1975⟩,⟨(R u56 Z2843 56),(R (R Z7633 u88 88) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5742,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6999 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z3188 128)⟩,⟨⟨Z390,Z4887,Z390,Z390⟩,⟨Z1501,(R Z6108 u16 16),Z1501,Z1501⟩,⟨(R u109 Z2328 109),(R Z7259 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨(R Z696 u30 30),(R Z5176 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1755,Z6430,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7413 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4284,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,Z5599,Z1019,Z1019⟩,⟨Z1994,Z6870,Z1994,Z1994⟩,⟨(R u113 Z2937 113),(R (R Z7657 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z277,(R Z4759 u78 78),Z277,Z277⟩,⟨Z1315,Z5772,Z1315,Z1315⟩,⟨Z2206,(R Z7114 u88 88),Z2206,Z2206⟩,(R u128 Z3239 128)⟩,⟨⟨(R u65 Z449 65),(R Z5072 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1566 u78 78) u86 86),(R (R Z6248 u16 16) u88 88),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3616⟩,⟨⟨Z774,Z5237,Z774,Z774⟩,⟨(R u107 Z1828 107),(R Z6498 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2652 u60 60),Z7441,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4468,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1098 22),Z5623,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2047,(R Z6921 u16 16),Z2047,Z2047⟩,⟨(R u124 Z2988 124),(R (R Z7733 u30 30) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u87 Z329 87),Z4791,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1354 u92 92),Z5826,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7189,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3351⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5121 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6298,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u113 Z2508 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R Z6596 u30 30),Z1875,Z1875⟩,⟨(R u113 Z2719 113),Z7477,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4028⟩⟩,⟨⟨⟨Z177,(R Z4570 u112 112),Z177,Z177⟩,⟨(R u87 Z1190 87),Z5711,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2065 56),(R Z6961 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u109 Z3137 109),(R Z7778 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z359,Z4857,Z359,Z359⟩,⟨(R u12 Z1427 12),(R Z5990 u92 92),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2311 45),(R (R Z7228 u88 88) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3451⟩,⟨⟨Z618,(R (R Z5152 u78 78) u112 112),Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6342,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3761⟩,⟨⟨(R Z960 u27 27),Z5312,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1924 109),(R (R Z6770 u16 16) u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2785 u86 86),Z7584,(R Z2785 u86 86),(R Z2785 u86 86)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R Z5385 u112 112),Z1000,Z1000⟩,⟨Z1982,(R Z6827 u88 88),Z1982,Z1982⟩,⟨(R u56 Z2850 56),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 Z1281 91),Z5753,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2155,(R Z7004 u30 30),Z2155,Z2155⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z400 u88 88),(R Z4896 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1509,(R Z6172 u16 16),Z1509,Z1509⟩,⟨(R u45 Z2332 45),(R Z7263 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3522⟩,⟨⟨(R Z747 u16 16),(R (R Z5185 u78 78) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,Z6444,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z7423 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5606,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2017,(R Z6901 u16 16),Z2017,Z2017⟩,⟨(R Z2968 u60 60),(R Z7675 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4763 u78 78) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1322,(R Z5781 u112 112),Z1322,Z1322⟩,⟨(R u43 Z2221 43),Z7160,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u12 Z471 12),(R Z5079 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z6257 u16 16) u30 30),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7320 u16 16) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3620⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5245,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1849,(R Z6550 u92 92),Z1849,Z1849⟩,⟨(R u124 Z2668 124),(R Z7448 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1105 22),Z5632,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2051,(R Z6927 u16 16),Z2051,Z2051⟩,⟨Z2997,(R (R Z7737 u30 30) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z333,Z4827,Z333,Z333⟩,⟨Z1358,Z5837,Z1358,Z1358⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7193 u30 30),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3384⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z5138 u78 78),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6306,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2512 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩,⟨⟨Z923,Z5286,Z923,Z923⟩,⟨Z1880,Z6696,Z1880,Z1880⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩,Z4048⟩⟩,⟨⟨⟨Z186,Z4588,Z186,Z186⟩,⟨(R (R u87 Z1196 87) u88 88),Z5718,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u56 Z2069 56),(R Z6971 u88 88),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3145 109),(R Z7784 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z369,Z4861,Z369,Z369⟩,⟨Z1477,Z6008,Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R Z7238 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨(R u45 Z628 45),(R Z5158 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 Z1655 128),(R Z6362 u92 92),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2529 49),(R Z7384 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3765⟩,⟨⟨(R u91 Z970 91),Z5346,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1943,(R Z6781 u88 88),Z1943,Z1943⟩,⟨(R u56 Z2793 56),(R Z7593 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4235 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z5401,Z1004,Z1004⟩,⟨Z1986,(R Z6843 u92 92),Z1986,Z1986⟩,⟨(R u56 Z2859 56),(R (R Z7648 u88 88) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z249,(R Z4706 u112 112),Z249,Z249⟩,⟨Z1287,Z5759,Z1287,Z1287⟩,⟨Z2177,Z7024,Z2177,Z2177⟩,Z3202⟩,⟨⟨(R Z404 u88 88),(R Z5060 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1515,(R Z6186 u88 88),Z1515,Z1515⟩,⟨(R u45 Z2336 45),(R Z7294 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3589⟩,⟨⟨Z751,Z5197,Z751,Z751⟩,⟨Z1781,(R (R Z6460 u30 30) u88 88),Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z7430 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z5610,Z1042,Z1042⟩,⟨Z2025,Z6906,Z2025,Z2025⟩,⟨(R u124 Z2973 124),(R Z7682 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨Z1339,(R Z5791 u112 112),Z1339,Z1339⟩,⟨(R u107 Z2226 107),(R Z7177 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z484,(R (R Z5083 u78 78) u112 112),Z484,Z484⟩,⟨Z1582,(R Z6264 u16 16),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R Z7327 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3637⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),Z5260,(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,⟨Z1856,(R Z6578 u30 30),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z7454 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3984⟩⟩,⟨⟨⟨Z139,Z4546,Z139,Z139⟩,⟨(R u22 Z1114 22),Z5641,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u56 Z2055 56),(R Z6934 u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7755 u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u87 Z340 87),Z4832,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1403 91),(R Z5855 u112 112),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2270 107),(R Z7206 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3397⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5142 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1613 87),(R Z6314 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2516 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3713⟩,⟨⟨(R Z931 u86 86),Z5292,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1886,Z6725,Z1886,Z1886⟩,⟨(R u56 (R u22 Z2750 22) 56),(R Z7526 u92 92),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4624,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u22 Z1213 22),(R Z5727 u112 112),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2088,(R Z6979 u88 88),Z2088,Z2088⟩,⟨Z3153,(R Z7792 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R Z377 u16 16),Z4867,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1492,(R Z6040 u16 16),Z1492,Z1492⟩,⟨(R u109 Z2320 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R u109 Z660 109),(R Z5164 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,Z6390,Z1678,Z1678⟩,⟨(R u113 Z2549 113),(R Z7392 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3800⟩,⟨⟨(R u91 Z982 91),Z5365,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨(R u87 Z2828 87),(R Z7600 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z5373,Z993,Z993⟩,⟨Z1970,(R Z6809 u30 30),Z1970,Z1970⟩,⟨(R u87 Z2833 87),Z7613,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z221 65),Z4652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1219 56),Z5737,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6990,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z383,Z4881,Z383,Z383⟩,⟨Z1498,(R Z6066 u30 30),Z1498,Z1498⟩,⟨(R u109 Z2325 109),(R Z7255 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨(R Z693 u16 16),(R Z5171 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R Z6416 u30 30),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z7406,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4252,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R Z5411 u112 112),Z1009,Z1009⟩,⟨Z1991,(R Z6853 u30 30),Z1991,Z1991⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7654 u30 30) u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4755 u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1309,Z5766,Z1309,Z1309⟩,⟨Z2203,(R Z7064 u16 16),Z2203,Z2203⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z5067 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1549,(R Z6240 u16 16),Z1549,Z1549⟩,⟨(R u109 Z2361 109),(R Z7300 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3613⟩,⟨⟨Z764,Z5206,Z764,Z764⟩,⟨(R u107 Z1818 107),(R Z6476 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z7437,Z2628,Z2628⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4452 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1084 87),Z5618,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2043,(R Z6917 u16 16),Z2043,Z2043⟩,⟨(R u124 Z2985 124),(R Z7697 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z323 u23 23),Z4782,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1351,Z5817,Z1351,Z1351⟩,⟨(R u107 Z2234 107),(R Z7184 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3325⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5118 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u87 Z1600 87),(R Z6288 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2505 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5267,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R Z6590 u30 30),Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z7468,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4020⟩⟩,⟨⟨⟨Z164,Z4560,Z164,Z164⟩,⟨(R u87 Z1187 87),Z5708,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2061 56),Z6944,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u45 Z3115 45),(R Z7774 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z354,Z4851,Z354,Z354⟩,⟨(R (R u91 Z1412 91) u123 123),Z5972,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2301 45),Z7223,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5149 u78 78),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u87 Z1618 87),Z6334,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2521 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5302,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u45 Z1892 45),Z6758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z7574 u88 88),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4224,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R Z5377 u112 112),Z997,Z997⟩,⟨Z1976,(R Z6822 u88 88),Z1976,Z1976⟩,⟨(R u56 Z2844 56),(R (R Z7634 u30 30) u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4674 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1276 u27 27),(R Z5745 u112 112),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7001 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3193⟩,⟨⟨Z392,(R Z4889 u112 112),Z392,Z392⟩,⟨Z1503,Z6118,Z1503,Z1503⟩,⟨Z2329,(R Z7260 u30 30),Z2329,Z2329⟩,Z3505⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5178 u78 78) u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1756,Z6434,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z7414 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4292,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z5600,Z1025,Z1025⟩,⟨Z1995,Z6871,Z1995,Z1995⟩,⟨(R Z2942 u123 123),(R (R Z7658 u30 30) u88 88),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z286,(R Z4760 u78 78),Z286,Z286⟩,⟨Z1316,(R Z5774 u112 112),Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R Z7139 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3241 128)⟩,⟨⟨Z455,(R Z5075 u78 78),Z455,Z455⟩,⟨(R Z1568 u78 78),(R Z6250 u16 16),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3617⟩,⟨⟨Z775,Z5239,Z775,Z775⟩,⟨(R u107 Z1830 107),(R Z6500 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2662 124),Z7442,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4514,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1099 22),(R Z5627 u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2048,(R (R Z6922 u16 16) u92 92),Z2048,Z2048⟩,⟨Z2989,(R (R Z7734 u30 30) u92 92),Z2989,Z2989⟩⟩,⟨⟨Z330,Z4793,Z330,Z330⟩,⟨(R Z1355 u92 92),Z5827,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,(R Z7190 u88 88),Z2242,Z2242⟩,Z3357⟩,⟨⟨Z512,(R (R Z5122 u78 78) u112 112),Z512,Z512⟩,⟨(R u91 Z1604 91),Z6300,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2509 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3677⟩,⟨⟨Z883,(R Z5272 u112 112),Z883,Z883⟩,⟨Z1876,Z6638,Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7484,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4030 u112 112)⟩⟩,⟨⟨⟨Z179,(R Z4572 u112 112),Z179,Z179⟩,⟨(R u87 Z1193 87),(R Z5712 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2066 56),(R Z6962 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 Z3139 109),(R Z7779 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z360,Z4858,Z360,Z360⟩,⟨(R u12 Z1430 12),(R Z5992 u92 92),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2312 45),(R (R Z7229 u30 30) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3452⟩,⟨⟨(R u45 Z622 45),(R Z5155 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6344,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3762⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5341,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u109 Z1925 109),(R Z6773 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2786 u86 86) u120 120),Z7586,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(R Z4165 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4232,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,Z5391,Z1001,Z1001⟩,⟨Z1983,Z6833,Z1983,Z1983⟩,⟨(R u56 Z2852 56),(R (R Z7644 u88 88) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4692,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1283 91),Z5754,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2172,(R Z7005 u30 30),Z2172,Z2172⟩,(R u128 Z3198 128)⟩,⟨⟨Z401,(R Z4897 u112 112),Z401,Z401⟩,⟨Z1510,Z6174,Z1510,Z1510⟩,⟨(R u45 Z2333 45),Z7280,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3528⟩,⟨⟨(R Z748 u16 16),(R (R Z5186 u78 78) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,(R (R Z6454 u88 88) u92 92),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R (R Z7424 u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4426,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),Z5607,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2018,Z6902,Z2018,Z2018⟩,⟨(R Z2970 u60 60),(R Z7678 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4766 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1323,(R Z5782 u112 112),Z1323,Z1323⟩,⟨(R u43 Z2222 43),(R Z7173 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u12 Z472 12),(R Z5080 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1572,(R (R Z6258 u16 16) u30 30),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7322 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3632⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),Z5246,(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨Z1850,(R Z6552 u92 92),Z1850,Z1850⟩,⟨(R u124 Z2669 124),(R Z7449 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1107 22),(R Z5633 u112 112),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u56 Z2052 56),(R Z6928 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u43 Z3011 43),(R (R Z7738 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z334 87),Z4828,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1359 u92 92),(R Z5838 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2247 43),Z7196,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3388⟩,⟨⟨(R u107 Z551 107),(R Z5139 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1610 91),Z6308,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2513 113),(R Z7349 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩,⟨⟨Z924,(R Z5287 u112 112),Z924,Z924⟩,⟨Z1882,Z6714,Z1882,Z1882⟩,⟨Z2734,(R Z7507 u88 88),Z2734,Z2734⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4596,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5720 u112 112),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2076,(R (R Z6972 u88 88) u92 92),Z2076,Z2076⟩,⟨(R u109 Z3147 109),(R Z7787 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z372,Z4862,Z372,Z372⟩,⟨(R Z1489 u30 30),Z6010,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),(R Z7239 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458⟩,⟨⟨(R u45 Z634 45),(R Z5159 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 Z1661 128),(R Z6364 u92 92),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2530 49),(R Z7385 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩,⟨⟨(R u91 Z971 91),(R Z5347 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1953,Z6782,Z1953,Z1953⟩,⟨(R u56 Z2795 56),(R Z7597 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4236 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z5403 u112 112),Z1005,Z1005⟩,⟨Z1987,(R Z6849 u30 30),Z1987,Z1987⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7649 u88 88) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u22 Z257 22),(R Z4708 u112 112),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u91 Z1292 91),Z5760,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2178,Z7032,Z2178,Z2178⟩,Z3204⟩,⟨⟨(R Z405 u88 88),(R Z5062 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1516,(R Z6198 u30 30),Z1516,Z1516⟩,⟨(R u45 Z2337 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3591⟩,⟨⟨Z752,Z5198,Z752,Z752⟩,⟨Z1782,(R Z6466 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R Z7431 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1050 22),Z5611,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z2032,(R Z6907 u92 92),Z2032,Z2032⟩,⟨(R u124 Z2975 124),(R Z7683 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z309,Z4774,Z309,Z309⟩,⟨Z1340,(R Z5797 u112 112),Z1340,Z1340⟩,⟨(R u107 Z2227 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3317⟩,⟨⟨Z495,(R Z5086 u78 78),Z495,Z495⟩,⟨Z1588,(R Z6276 u16 16),Z1588,Z1588⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7328 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5261,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z6580 u30 30),Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R Z7455 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3998⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R (R u22 Z1120 22) u30 30),Z5642,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R u56 Z2057 56),Z6935,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7757 u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4833 u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5856 u112 112),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7215 u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3399⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5143 u78 78) u112 112),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1614,(R Z6316 u30 30),Z1614,Z1614⟩,⟨(R u113 Z2517 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3733⟩,⟨⟨(R Z932 u86 86),(R Z5293 u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1887,(R Z6732 u16 16),Z1887,Z1887⟩,⟨(R u22 Z2754 22),(R Z7535 u30 30),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4628,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5730,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6980 u88 88),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3158,Z7833,Z3158,Z3158⟩⟩,⟨⟨(R Z378 u16 16),Z4868,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1493,Z6042,Z1493,Z1493⟩,⟨(R u109 Z2321 109),(R Z7249 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨(R u109 Z663 109),(R Z5165 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7393 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩,⟨⟨Z989,Z5367,Z989,Z989⟩,⟨Z1964,(R Z6794 u88 88),Z1964,Z1964⟩,⟨(R u87 Z2829 87),(R Z7601 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4214,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z5374,Z994,Z994⟩,⟨Z1972,Z6812,Z1972,Z1972⟩,⟨(R Z2834 u120 120),Z7625,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4656 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u56 Z1220 56),(R Z5738 u112 112),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6992 u30 30) u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z384,Z4883,Z384,Z384⟩,⟨Z1499,(R Z6068 u30 30),Z1499,Z1499⟩,⟨(R u109 Z2326 109),(R Z7257 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5172 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1742,Z6422,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7411 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,Z5417,Z1012,Z1012⟩,⟨Z1992,Z6857,Z1992,Z1992⟩,⟨(R u49 Z2902 49),(R (R Z7655 u30 30) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4757 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1310,Z5767,Z1310,Z1310⟩,⟨Z2204,Z7071,Z2204,Z2204⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z443 65),(R (R Z5068 u78 78) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1552,(R Z6242 u16 16),Z1552,Z1552⟩,⟨(R u109 Z2363 109),(R Z7301 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3614⟩,⟨⟨Z772,Z5207,Z772,Z772⟩,⟨(R u107 Z1819 107),(R Z6484 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2640 56),Z7438,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1093 u86 86),Z5619,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2044,(R Z6919 u16 16),Z2044,Z2044⟩,⟨(R u124 Z2986 124),(R Z7703 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z326 u23 23),Z4783,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1352,(R Z5818 u112 112),Z1352,Z1352⟩,⟨(R u107 Z2237 107),(R Z7185 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3326⟩,⟨⟨(R Z509 u76 76),(R Z5119 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1601,Z6294,Z1601,Z1601⟩,⟨(R u113 Z2506 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3658⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5268,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R Z6592 u30 30),Z1869,Z1869⟩,⟨(R u113 Z2714 113),Z7469,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4024⟩⟩,⟨⟨⟨Z173,Z4564,Z173,Z173⟩,⟨(R u87 Z1188 87),Z5709,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2063 56),(R Z6959 u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u45 Z3121 45),(R Z7776 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z356,Z4853,Z356,Z356⟩,⟨Z1424,Z5978,Z1424,Z1424⟩,⟨(R u45 Z2309 45),Z7225,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3434⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5150 u78 78),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1625,Z6336,Z1625,Z1625⟩,⟨Z2522,(R (R Z7364 u16 16) u30 30),Z2522,Z2522⟩,Z3759⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5305 u112 112),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u45 Z1904 45),(R Z6766 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7576 u88 88),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4228,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z5380,Z998,Z998⟩,⟨Z1979,(R Z6823 u88 88),Z1979,Z1979⟩,⟨(R u56 Z2846 56),(R Z7639 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4676 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u27 27),(R Z5746 u112 112),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7002 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z394,Z4892,Z394,Z394⟩,⟨Z1506,(R Z6134 u30 30),Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R Z7261 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3506⟩,⟨⟨Z724,(R Z5181 u78 78),Z724,Z724⟩,⟨Z1768,Z6438,Z1768,Z1768⟩,⟨Z2574,Z7419,Z2574,Z2574⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4296 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z5602,Z1031,Z1031⟩,⟨Z1996,Z6872,Z1996,Z1996⟩,⟨Z2946,(R Z7673 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4761 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1317,Z5777,Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R Z7141 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3246 128)⟩,⟨⟨Z459,(R Z5077 u78 78),Z459,Z459⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z6252 u16 16),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7308 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3618⟩,⟨⟨Z776,Z5241,Z776,Z776⟩,⟨Z1833,Z6526,Z1833,Z1833⟩,⟨(R u124 Z2663 124),(R (R Z7444 u30 30) u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4516,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1101 22),Z5630,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2049,(R (R Z6923 u16 16) u30 30),Z2049,Z2049⟩,⟨Z2990,(R (R Z7735 u30 30) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z331,(R Z4794 u112 112),Z331,Z331⟩,⟨(R Z1356 u92 92),(R Z5830 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2243 43),Z7191,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3359⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z5125 u78 78),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u87 Z1606 87),(R Z6302 u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2510 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩,⟨⟨(R u22 Z894 22),Z5275,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1877,Z6648,Z1877,Z1877⟩,⟨(R u113 Z2725 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4032 u112 112)⟩⟩,⟨⟨⟨Z180,Z4582,Z180,Z180⟩,⟨(R u87 Z1194 87),Z5715,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,Z6967,Z2067,Z2067⟩,⟨(R u109 Z3141 109),(R Z7782 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z363,Z4859,Z363,Z363⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5994 u30 30),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 Z2313 109),(R Z7234 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨(R u45 Z625 45),(R Z5156 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6350,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3763⟩,⟨⟨(R u87 Z968 87),Z5342,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1931 109),(R Z6775 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R (R Z7588 u30 30) u92 92),Z2787,Z2787⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4233 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,(R Z5392 u112 112),Z1002,Z1002⟩,⟨Z1984,(R (R Z6839 u30 30) u92 92),Z1984,Z1984⟩,⟨(R u56 Z2853 56),(R (R Z7646 u88 88) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z244,(R Z4702 u112 112),Z244,Z244⟩,⟨(R u91 Z1284 91),Z5755,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2175,(R Z7006 u30 30),Z2175,Z2175⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z402 u88 88),Z4903,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1513,Z6176,Z1513,Z1513⟩,⟨(R u45 Z2334 45),Z7281,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3553⟩,⟨⟨(R Z749 u16 16),(R Z5192 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,(R (R Z6456 u88 88) u92 92),Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R (R Z7425 u30 30) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4427,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5608,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2020,Z6904,Z2020,Z2020⟩,⟨Z2971,(R Z7679 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4767 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1327,Z5788,Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R Z7175 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u12 Z475 12),(R Z5081 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1575,(R (R Z6259 u16 16) u30 30),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7323 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3633⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),Z5258,(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨Z1851,(R Z6554 u92 92),Z1851,Z1851⟩,⟨(R u124 Z2674 124),(R Z7451 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4532,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1108 22),Z5636,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2053,(R Z6930 u16 16),Z2053,Z2053⟩,⟨(R u43 Z3016 43),(R (R Z7739 u30 30) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z335,Z4830,Z335,Z335⟩,⟨(R u91 Z1397 91),(R Z5845 u112 112),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7198,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3393⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5140 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1611 91),(R Z6310 u92 92),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2514 113),(R Z7351 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩,⟨⟨Z929,Z5290,Z929,Z929⟩,⟨Z1884,(R Z6715 u16 16),Z1884,Z1884⟩,⟨(R u56 Z2748 56),(R Z7508 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4604 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5723,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2079,(R (R Z6973 u30 30) u88 88),Z2079,Z2079⟩,⟨(R u109 Z3150 109),(R Z7788 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4863 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1490 u30 30),Z6014,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),Z7244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨(R u109 Z657 109),(R (R Z5160 u78 78) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1667 128),(R Z6366 u30 30),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2531 49),(R Z7388 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3794⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5350,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1955,(R Z6784 u30 30),Z1955,Z1955⟩,⟨Z2804,(R Z7598 u30 30),Z2804,Z2804⟩,(R (R Z4172 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4246,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,Z5406,Z1006,Z1006⟩,⟨Z1988,(R Z6850 u30 30),Z1988,Z1988⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7650 u88 88) u92 92),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z258,Z4732,Z258,Z258⟩,⟨(R u91 Z1293 91),Z5761,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2195,(R (R Z7056 u16 16) u88 88),Z2195,Z2195⟩,Z3209⟩,⟨⟨(R u1 Z414 1),(R Z5063 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,Z6218,Z1517,Z1517⟩,⟨(R u45 Z2338 45),(R Z7296 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3595⟩,⟨⟨Z753,Z5199,Z753,Z753⟩,⟨Z1784,(R Z6470 u88 88),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7432 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4444,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1068 u23 23),(R Z5612 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2035,(R Z6908 u30 30),Z2035,Z2035⟩,⟨(R u124 Z2976 124),(R (R Z7688 u30 30) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z315,Z4776,Z315,Z315⟩,⟨Z1341,(R Z5802 u112 112),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R (R Z7179 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3318⟩,⟨⟨Z505,(R Z5087 u78 78),Z505,Z505⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6278 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7332 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5262,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z6582 u30 30),Z1859,Z1859⟩,⟨(R u49 Z2700 49),(R Z7456 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4000⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4550,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z5645 u112 112),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2058,(R Z6936 u92 92),Z2058,Z2058⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z7759 u92 92),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u87 Z346 87),Z4836,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5862,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7217 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3412⟩,⟨⟨(R u12 Z579 12),(R Z5146 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6322,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2518 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩,⟨⟨Z933,Z5296,Z933,Z933⟩,⟨Z1888,(R Z6739 u30 30),Z1888,Z1888⟩,⟨Z2768,(R Z7567 u88 88),Z2768,Z2768⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z4630 u112 112),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u22 Z1215 22),Z5731,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6982 u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R Z3179 u64 64),Z7834,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4871 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1494,Z6044,Z1494,Z1494⟩,⟨(R u109 Z2322 109),(R Z7251 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨(R u109 Z664 109),(R Z5166 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6406,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7399 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3826⟩,⟨⟨Z990,(R Z5368 u112 112),Z990,Z990⟩,⟨Z1966,(R Z6796 u92 92),Z1966,Z1966⟩,⟨Z2830,(R Z7602 u30 30),Z2830,Z2830⟩,(R Z4188 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30161 ok30161)
