import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s43691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 900814488306286616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874309) (lf 116010825220144) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 101165807829048) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3211625) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672337) (lf 131953475846196) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770998050958) (lf 882793497022201864) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127393965) (lf 7010564480006927826982) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 13087637548) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 7822239229252087496734) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 855760899175481356) (lf 1728663) (lf 1728663)) (node (lf 66528305913909) (lf 129749620490288) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 105014032031895) (lf 1144026468625399884) (lf 105014032031895) (lf 105014032031895)) (node (lf 516127) (lf 9371954912317672259668) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 1071944682177413140) (lf 16980353229) (lf 16980353229)) (lf 17114816755))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 3288702989) (lf 1116992771199516696) (lf 3288702989) (lf 3288702989)) (node (lf 1044953874296258696) (lf 14966734898) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835915977) (lf 15839002732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825639475) (lf 113262583201856) (lf 3825639475) (lf 3825639475)) (node (lf 62128917192781) (lf 1062924286098276360) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 1062942977795948586) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 7084369478396991160372) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973286937) (lf 8707908114877520871436) (lf 5973286937) (lf 5973286937)) (node (lf 139104664461525) (lf 11946033202) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1062965519932293132) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 1062930883168043028) (lf 123709958095064) (lf 123709958095064)) (lf 14093884496544902529118))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 3288686631) (lf 94568603549726) (lf 3288686631) (lf 3288686631)) (node (lf 59928820162573) (lf 134154579509328) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 1044925280483147812) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080514063) (lf 3539327) (lf 2080514063) (lf 2080514063)) (node (lf 64324987297813) (lf 116561923440716) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 6124958620587021942796) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 1071950177185169450) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 516139) (lf 9150449851752004452406) (lf 516139) (lf 516139)) (node (lf 679963) (lf 738668409583337486) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 107764890763326) (lf 16712130791) (lf 16712130791))) (node (node (lf 12148056197) (lf 7527172381168909221904) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 1062965520469164052) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 4228177935) (lf 109962706092076) (lf 4228177935) (lf 4228177935)) (node (lf 1062962225558880396) (lf 720652915320127496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 1044925280483409956) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394254614662) (lf 94568939094040) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 7231862344203410636812) (lf 729111) (lf 729111)) (node (lf 16175186156) (lf 1062950674377408560) (lf 16175186156) (lf 16175186156))) (node (node (lf 10330573028832560988168) (lf 1116991674574110772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389042221) (lf 8265060189303468556360) (lf 8389042221) (lf 8389042221)) (node (lf 2056395) (lf 101164599672846) (lf 2056395) (lf 2056395)) (node (lf 13872496542763149099064) (lf 1071984262045827152) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416491657) (lf 12885426200) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 1062972118612672548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 93469226434602) (lf 15638241477) (lf 15638241477)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 1144008871808172056) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 14965932080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 1044939577892864062) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 738665108900970504) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 1044926379995037734) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 720655664502898824) (lf 13087703092) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 8855364983772758523934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 1062926485121531916) (lf 1630359) (lf 1630359)) (node (lf 139104933028083) (lf 1071984262045827120) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191210140627843072142) (lf 1135023667417153620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 1004396184519131144) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 738671705970737172) (lf 1040479) (lf 1040479)) (lf 8389615733))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 1080969471201902616) (lf 7315234853) (lf 7315234853)) (node (lf 7181279307) (lf 12348710968) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 747687701318516772) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187605) (lf 136352327729216) (lf 3557187605) (lf 3557187605)) (node (lf 53331750363153) (lf 7231979435594699227144) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 8707664936990316838954) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074117) (lf 16107724912) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115288719541) (lf 9150449850652492824628) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885013) (lf 130851279847436) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040563618513076) (lf 107764488110136) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 1004393985898496014) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958062240) (lf 9002812830075578630164) (lf 123709958062240) (lf 123709958062240)) (lf 115457101795695841518534718))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 4228259879) (lf 109961766567966) (lf 4228259879) (lf 4228259879)) (node (lf 100344827885064449117683724) (lf 15570108499) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 11006246948) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 810737552788455440) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 8781289767206029213708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695729) (lf 9003074050948594499626) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159251) (lf 1008913529518686238) (lf 12282159251) (lf 12282159251)) (node (lf 352283) (lf 7600959383852160712768) (lf 352283) (lf 352283)) (node (lf 104576584825608356753915930) (lf 8781397854696597929998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 127556100358206) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113556504708) (lf 7600977371862391160848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 122606956314666) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 855774099891798052) (lf 1597603) (lf 1597603)) (lf 3326217))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567661961254) (lf 123156845821996) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1695823) (lf 6272532570977943535624) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 129753378816036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898509) (lf 109964249595928) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 139653010145376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 6272640659568023879692) (lf 778263) (lf 778263)) (node (lf 16577896691) (lf 104458973855792) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579283) (lf 900827140743299136) (lf 10671579283) (lf 10671579283)) (node (lf 532543) (lf 8855365006862502707272) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 8560172033800502018062) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 15838576720) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101166211170440) (lf 14227767320) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217785703672605851654) (lf 122606686961702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 104464342564912) (lf 15906676901) (lf 15906676901)) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 918833285130780696) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 129757338239024) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 13154648132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3457393) (lf 11476885643) (lf 11476885643)) (node (lf 133602810945683) (lf 116560447045686) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843434569) (lf 7231889363602151653384) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 9003083055948826001446) (lf 7584211047) (lf 7584211047))) (node (node (lf 87970662170760) (lf 13087801408) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515577) (lf 9371900839435329765406) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 101164465455116) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 1099008059235991600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 1004380791624548364) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 9002749779680795328532) (lf 2089183) (lf 2089183)) (lf 139104664527069))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 1008916274136809496) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 14966833214) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 6789167521225479897124) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825639461) (lf 113263120072776) (lf 3825639461) (lf 3825639461)) (node (lf 942163) (lf 8707745983091911983112) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 8707718980185845383210) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 9150503893848021368884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454554312) (lf 87970460073998) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9298276040562678857908) (lf 12348686392) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773132750418740527108) (lf 138548129792016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624272032) (lf 1004407180038225934) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990885) (lf 104463537258516) (lf 1990885) (lf 1990885)) (lf 1148555360443678942))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 7449600049) (lf 123155906297886) (lf 7449600049) (lf 7449600049)) (node (lf 112713566560397) (lf 1071986468652433516) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 97867541135396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 918841536031588368) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 131955220676686) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 8707529812508821061644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992432) (lf 828760191729549360) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 819742003734659206) (lf 918841537910636588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532533) (lf 8855365002464456196160) (lf 532533) (lf 532533)) (node (lf 2056413) (lf 93468018163726) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 1044942872669454404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15503515783) (lf 8855364976076177129488) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 14966587472) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1062939682751217700) (lf 7047258181) (lf 7047258181)) (lf 3375377))) (node (node (node (lf 13490004103) (lf 3473761) (lf 13490004103) (lf 13490004103)) (node (lf 4362477613) (lf 139649520484396) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 639585919246123016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 6567806593440074252326) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175837705) (lf 131954482479128) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 765688905688498188) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1098982770468175920) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 1135014321366990912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 9298276015816687157320) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 9530114062) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 8781713156148537688168) (lf 2056315) (lf 2056315))) (node (node (lf 127555698213000) (lf 16912449560) (lf 127555698213000) (lf 127555698213000)) (node (lf 15503843527) (lf 14161330214) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 130852622024752) (lf 1892455) (lf 1892455)) (lf 3473695)))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 7315234859) (lf 1116991671687872536) (lf 7315234859) (lf 7315234859)) (node (lf 1044953874296258756) (lf 679984) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196222757368004680) (lf 134151156957264) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 138550679928886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 855758700152225800) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735147) (lf 855777391849898026) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 9297969755648862617644) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 107761535320076) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028021) (lf 16375513136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 123158188531870) (lf 86871082516496) (lf 123158188531870) (lf 123158188531870)) (node (lf 139650863194294) (lf 1004396184787566604) (lf 139650863194294) (lf 139650863194294)) (node (lf 12986944728738600517712) (lf 8707628896098669903892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105000063196))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 1135023662652096536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 129756532932688) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 828752495148138532) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 136352864600136) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 129751499767816) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 882798990822244394) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 17047249022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 8855392017465150701620) (lf 16711622837) (lf 16711622837)) (node (lf 1007709) (lf 6125057700878335901710) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 130854232637496) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274414894044026257412) (lf 7379562399781945344016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 14161133582) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 9932767252) (lf 1990887) (lf 1990887)) (lf 9408965512754617893054))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 7449436199) (lf 139648580960286) (lf 7449436199) (lf 7449436199)) (node (lf 130305886822541) (lf 15972810835) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 8707718976887310499876) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600770206283894702214) (lf 1144021517400522768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098979476296319140) (lf 123159530176596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729171) (lf 87970326118412) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 1071954575231434800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 878301994975412276) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1024053) (lf 8855446067257749012544) (lf 1024053) (lf 1024053)) (node (lf 1826971) (lf 1071934784022118414) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 127556503011396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15637733541) (lf 10603446296) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 1826976) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1071947981517602854) (lf 7852564517) (lf 7852564517)) (lf 3178773))) (node (node (node (lf 13490069641) (lf 3162467) (lf 13490069641) (lf 13490069641)) (node (lf 7583834161) (lf 112162266251316) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717199) (lf 81372987424776) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1062940778772693030) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015777091735) (lf 7527082316872943042590) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 9002776796880513089548) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 1062957271447273520) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86441664369572064459407374) (lf 1080973874818842696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 8855392031758801862734) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 87970862727188) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 130857722298476) (lf 1040507) (lf 1040507))) (node (node (lf 352267) (lf 954849988058529816) (lf 352267) (lf 352267)) (node (lf 57729259987013) (lf 1099000916034355242) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1071954578587369522) (lf 6912794663) (lf 6912794663)) (lf 3195173))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 1053936882281627786) (lf 954857684640038936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 122608297689136) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1062950677867495480) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 136351522422836) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071978770998018190) (lf 1062937482117349384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167116) (lf 101166210285606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520417992845) (lf 12080021539) (lf 88520417992845) (lf 88520417992845)) (node (lf 135802505322663) (lf 8264961087021922041886) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827015) (lf 882782497342357516) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 130849266335792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191075032088930599054) (lf 1008919579315667022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1040447) (lf 9372062998708729348180) (lf 1040447) (lf 1040447)) (node (lf 1135030266232471756) (lf 1098966279941685268) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114816747))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267629) (lf 1135007169977434136) (lf 7315267629) (lf 7315267629)) (node (lf 1044953874296242312) (lf 1062965522885083192) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016103) (lf 15973220462) (lf 16712016103) (lf 16712016103))) (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 116561118134336) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 1071931485487235080) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 1098971775351783466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 9150404814656219037748) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 127552744914956) (lf 8120901657) (lf 8120901657)) (node (lf 139104664461493) (lf 127555295051826) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 1071979316256817164) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764448) (lf 9932505108) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884496544902398014))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 4228259883) (lf 98966650126366) (lf 4228259883) (lf 4228259883)) (node (lf 59928551661581) (lf 680016) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1062939679261065252) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 107212047581200) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 639588116121894924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 11409162282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 918841536971112478) (lf 3691192343) (lf 3691192343)) (node (lf 417835) (lf 8265096208204882935862) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 8560027918612425900046) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 1044939574134571070) (lf 16712130743) (lf 16712130743))) (node (node (lf 15369412773) (lf 7600959357463881646096) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 1062972117538930708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 765702107344224292) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 13745036271623) (lf 13745036271623)) (node (lf 7449600039) (lf 112161729380396) (lf 7449600039) (lf 7449600039)) (node (lf 1062970472097464460) (lf 630578717843881992) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 1071946878650286116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 107213926793240) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 8560027917512914272268) (lf 680007) (lf 680007)) (node (lf 16175186152) (lf 1071957873766367280) (lf 16175186152) (lf 16175186152))) (node (node (lf 10330573028832560971784) (lf 1144013272338382900) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1423205656265392172) (lf 8855355999663247949896) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 1663131) (lf 8781505941087655018510) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 1099005860212703312) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637880997) (lf 13422362648) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172895966150788) (lf 14966620196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1044928582776586282) (lf 15638241445) (lf 15638241445)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 3288703019) (lf 819754091852234776) (lf 3288703019) (lf 3288703019)) (node (lf 99135164195684672269221896) (lf 127557509644336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 1071961175657136190) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 3375473) (lf 10403045515) (lf 10403045515)) (node (lf 7717937171) (lf 109963377180726) (lf 7717937171) (lf 7717937171)) (node (lf 62127843434573) (lf 8707601867903835865096) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 1071947978161913894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 720655664502898824) (lf 12215148598) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076626847213796245654) (lf 9371873817837565493278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 1071933684510490636) (lf 2023575) (lf 2023575)) (node (lf 136905641320661) (lf 1099005860212703280) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 1062965519663857672) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 6567779561946705330196) (lf 778271) (lf 778271)) (lf 8389566573))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 1116998268757737496) (lf 7315234829) (lf 7315234829)) (node (lf 5302214667) (lf 14161477688) (lf 5302214667) (lf 5302214667)) (node (lf 16175145189) (lf 91270471270436) (lf 16175145189) (lf 16175145189))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171315) (lf 138551351017536) (lf 7852171315) (lf 7852171315)) (node (lf 62127843385361) (lf 855758701360300040) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 97867943788586) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 16643981347) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 9298023803242437673012) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 134149814779916) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618382004) (lf 1044936275599687736) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 106115691389089) (lf 1004396184921784334) (lf 106115691389089) (lf 106115691389089)) (node (lf 106994141370981130044981282) (lf 97866467393556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204578889919))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 3288653839) (lf 112160789856286) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939109294114947084) (lf 15570985064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 878300893047848976) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 139651667968076) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 78074720927756) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722499121) (lf 129753781469226) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 1007659) (lf 8265042170506912530496) (lf 1007659) (lf 1007659)) (node (lf 1827037) (lf 7231889366900686536718) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 9003083069142965534782) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 8265060158517142978576) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 14161281072) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 882795697656070180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328842870677880846) (lf 131952938975276) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 61028331806735) (lf 639585917098639368) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 130852890460196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 112163272884248) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104703966975552176150) (lf 136355548954736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 747674507178983436) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 1044939574134423600) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 954870336271843392) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 8265096218100487585864) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 8781532962685419290638) (lf 6510321749) (lf 6510321749)) (node (lf 9187586568371679461560) (lf 1099009158747635792) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 127555698213028) (lf 15033171992) (lf 127555698213028) (lf 127555698213028)) (node (lf 13893181639) (lf 1004407181648838694) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 10738073648) (lf 16443547845) (lf 16443547845)) (lf 3359007)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 954862082686615576) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 130856044576816) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 127554087092304) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 123157516910646) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 765686708812726280) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 130853024677926) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87970662154376) (lf 13423108168) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953558581) (lf 9371954882630858309662) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 104463000387596) (lf 5973385289) (lf 5973385289)) (node (lf 134706483601589) (lf 15838576688) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123708011454609) (lf 9663873040) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 116009215295500) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 90169885884436) (lf 1826975) (lf 1826975)) (lf 1139548161054703836))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1144024264971190296) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 1062972120760156228) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 8707628904894762926116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825639445) (lf 116561655005256) (lf 3825639445) (lf 3825639445)) (node (lf 679955) (lf 107761266884616) (lf 679955) (lf 679955)) (node (lf 1144046262788374734) (lf 8781505956480817807402) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 98966046916740) (lf 16912769148) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622839) (lf 7822347327737772490804) (lf 16711622839) (lf 16711622839)) (node (lf 778333) (lf 855771899660582926) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927599370608674) (lf 139647641436176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953567392) (lf 882783597860782094) (lf 12953567392) (lf 12953567392)) (node (lf 1876163) (lf 9002893894868871446548) (lf 1876163) (lf 1876163)) (lf 1148555360443547838))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 7449485327) (lf 131951999451166) (lf 7449485327) (lf 7449485327)) (node (lf 130305886871693) (lf 1099008065611399276) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025301) (lf 136353267253326) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 738678309214519308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510795824) (lf 855781789896425520) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13745439023113) (lf 1080971124496269356) (lf 13745439023113) (lf 13745439023113)) (node (lf 532525) (lf 8265096213702441074752) (lf 532525) (lf 532525)) (node (lf 1810587) (lf 882783596853985294) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 1071964470836330564) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035927981061849222) (lf 9150539902853831098384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 129757338665068) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1098968479770247204) (lf 7047258149) (lf 7047258149)) (lf 3440913))) (node (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (node (lf 3288702993) (lf 100067638165556) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 8781289765007005958152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 9002776811174164250662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 138551552344088) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 139654620758136) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 7010528436916257636364) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 12751192112) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 8265069198701746569292) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 8707908115977032499214) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 129757942218856) (lf 8523849851) (lf 8523849851))) (node (node (lf 127555698196616) (lf 17046683672) (lf 127555698196616) (lf 127555698196616)) (node (lf 13893165191) (lf 122606955397162) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 134151156957232) (lf 7449944167) (lf 7449944167)) (lf 3490079)))) (node (node (node (node (lf 1335435) (lf 3244349) (lf 1335435) (lf 1335435)) (node (lf 3288703013) (lf 1135006070465789976) (lf 3288703013) (lf 3288703013)) (node (lf 972888033719779464) (lf 1728560) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803303) (lf 1310800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089970077883973778) (lf 139650191573046) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750395977) (lf 882780298319101960) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 882798990016774186) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 13825065027) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 9371756731943835041836) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1044912086343876620) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205973) (lf 9002839868166017318962) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1008911880453079184) (lf 94567664025616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 139650863194270) (lf 116007872364556) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457348696) (lf 801722100888240148) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703836))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 1144030862041055256) (lf 129753983303820) (lf 129753983303820)) (node (lf 42336231399437) (lf 129757338239056) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 855774093315014692) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557072917) (lf 138551887888456) (lf 3557072917) (lf 3557072917)) (node (lf 1728659) (lf 134149546344456) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 8560172049193664806954) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 878296495940796446) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711688377) (lf 9150666023434607001652) (lf 16711688377) (lf 16711688377)) (node (lf 761883) (lf 738668407435853838) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 134152767569976) (lf 8523800631) (lf 8523800631))) (node (node (lf 12148121765) (lf 8265006115321614434320) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 14966439950) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9003056024455457079316) (lf 1892547) (lf 1892547)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 4228210703) (lf 98967589650476) (lf 4228210703) (lf 4228210703)) (node (lf 130306960629901) (lf 15973736558) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 104464611000356) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927820697673220230) (lf 1335320) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098979476296319124) (lf 131955623329876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778329) (lf 10738565132) (lf 778329) (lf 778329)) (node (lf 132507124990184) (lf 11945787440) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573011789929414664) (lf 878307492533633076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1024045) (lf 9150666030031676768320) (lf 1024045) (lf 1024045)) (node (lf 1728715) (lf 1098956382188994574) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 129755526299716) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416508041) (lf 11543085080) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 1004396186398179364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 11141382182) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 900799099506311300) (lf 3195235) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583703057) (lf 113261777895476) (lf 7583703057) (lf 7583703057)) (node (lf 131405532684431) (lf 765699906710355976) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 1071947978161651750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389090457605750796) (lf 11543085091) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642841255) (lf 7600869293167915466782) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 93467883945996) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 1098986069003108400) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 105014166282395) (lf 1144024269602144328) (lf 105014166282395) (lf 105014166282395)) (node (lf 516151) (lf 8855446074954330406990) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 882793497827508244) (lf 16980386013) (lf 16980386013)) (node (lf 17114833147) (lf 134156257230956) (lf 17114833147) (lf 17114833147))) (node (node (lf 129204227498123) (lf 1008893184392282136) (lf 129204227498123) (lf 129204227498123)) (node (lf 40136939708425) (lf 14161362986) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1098976176351641650) (lf 16040927463) (lf 16040927463)) (lf 3227941))))) (node (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 128654337392778) (lf 1008900880973791256) (lf 128654337392778) (lf 128654337392778)) (node (lf 57729259970569) (lf 116011630624816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1071957877122252856) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333661712) (lf 138550545711156) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8781650092016033906830) (lf 1098966279136378888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 8781505954281794551846) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88520417992841) (lf 12080930868) (lf 88520417992841) (lf 88520417992841)) (node (lf 7010591510958326464662) (lf 9150404802561591132190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 76971183046668) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 655408) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8191210140627843104918) (lf 1080980469741125716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1004379691844468744) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 10738630676) (lf 794719) (lf 794719)) (lf 1144052860663513322))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 918839882200645656) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1071979319209607224) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 16375873652) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787531) (lf 3506553) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 1098953083654111240) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 11408900138) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 7822284277342989189172) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272277) (lf 9003074034455920082956) (lf 15101272277) (lf 15101272277)) (node (lf 139104664330421) (lf 134152364916786) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 112159850332176) (lf 352291) (lf 352291)) (node (lf 4362592305) (lf 14161117196) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 6789203541226405904404) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884496544365527102))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 3288686607) (lf 100066161770526) (lf 3288686607) (lf 3288686607)) (node (lf 100344827939109294114947140) (lf 1062977070374420584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1071946878650023972) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 10939924496) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 131955086458956) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 639588118269378572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 8707908131370195288106) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 927828389891956766) (lf 3691241495) (lf 3691241495)) (node (lf 417819) (lf 9150539923744552026166) (lf 417819) (lf 417819)) (node (lf 614427) (lf 90169483231246) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 1071961172301447230) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 8265042144118633463824) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 1098994317488193556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 90170691289124) (lf 1990851) (lf 1990851)) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3440987) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449403407) (lf 113261241024556) (lf 7449403407) (lf 7449403407)) (node (lf 8707854107422429315212) (lf 8707493781512778776584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 11006509092) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9346855575561) (lf 98966985670680) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 136354475212896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974931) (lf 8707601870102859120652) (lf 974931) (lf 974931)) (node (lf 16175169768) (lf 1098979471933243440) (lf 16175169768) (lf 16175169768))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7822347338732888768584) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 104463134605326) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933528) (lf 15570108496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15637717129) (lf 13690830872) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 1004396186532397094) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 11409817642) (lf 16443613413) (lf 16443613413)) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 864790088797028376) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 127558314950704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 12751994942) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 112162400469046) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 765686706665242632) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007367613317292) (lf 11140726822) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724123619464) (lf 13087719478) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 8265096195010743402526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002143725928598) (lf 1098955282677366796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320629) (lf 15570108464) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 106113677910161) (lf 1080987068958376032) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 1062972116733624328) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 6789140490831622602772) (lf 1843423) (lf 1843423)) (lf 14020088513050675347548))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 927851479636181016) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 104459175329854) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 765702099828031524) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 139650862661696) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 8560145008904202862600) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 8707691958588081111082) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645083369476) (lf 16644333688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 9150485879449511854132) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950553) (lf 6272559595874242691086) (lf 16711950553) (lf 16711950553)) (node (lf 9150688575524852891828) (lf 1062950674377605176) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 106115624272032) (lf 122605076348942) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 140204578824383))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9597689991) (lf 9597689991)) (node (lf 7449485351) (lf 113260301500446) (lf 7449485351) (lf 7449485351)) (node (lf 100344827939109294114897932) (lf 15570108511) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 8707664933691781955620) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 116562057658446) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 6051198665889813790732) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 9003083058147849257002) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282224791) (lf 1135014319085289502) (lf 12282224791) (lf 12282224791)) (node (lf 4228276267) (lf 8855337980866691924032) (lf 4228276267) (lf 4228276267)) (node (lf 1810643) (lf 8781415869095107444750) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 130854635290686) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282290311) (lf 8855355968876922372112) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 14966587440) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 90170691551268) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 9731907719) (lf 3408225) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567661961230) (lf 136350985551916) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 100949364644900102929465414) (lf 7010402333927667777544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 134151425392676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 116561319460888) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 138554572243056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 8781397853597086302220) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 1062953972912341040) (lf 16443662515) (lf 16443662515))) (node (node (lf 86871821664394) (lf 1008913531800387648) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523358271) (lf 8855392028460266979400) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 1044913185855504398) (lf 6510321741) (lf 6510321741)) (node (lf 1121531562716496056) (lf 15972810832) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 127554490237064) (lf 16107044888) (lf 127554490237064) (lf 127554490237064)) (node (lf 15503794375) (lf 1062965521677123622) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 127554087092272) (lf 16443547813) (lf 16443547813)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 1008905279020367896) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 130856849883184) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860044900) (lf 129753110380624) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 819754100241744018) (lf 131953610063926) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 62128917192783) (lf 8560054936911655288840) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 801734195516145706) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 8264952087519248678956) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901717) (lf 8707745985290935238668) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 1099009158747635760) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 105563922088080) (lf 810727101253746704) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200551833759) (lf 122606285062156) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 765693303735009300) (lf 1843297) (lf 1843297)) (lf 139105000128748))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 95119165653132) (lf 1008922871206674456) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893197963) (lf 127550328823888) (lf 13893197963) (lf 13893197963)) (node (lf 16712081641) (lf 93469494558756) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852204085) (lf 123158724870216) (lf 7852204085) (lf 7852204085)) (node (lf 1745107) (lf 1071931485487497224) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 9002866885365735079978) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 116558232961156) (lf 16913031292) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526453) (lf 8855364995867386429492) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 87970460336142) (lf 761939) (lf 761939)) (node (lf 8523817079) (lf 8781713129760258621496) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773348923200854310916) (lf 9150395787665754980368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953518240) (lf 1071979316391034894) (lf 12953518240) (lf 12953518240)) (node (lf 1876131) (lf 1071938082557263892) (lf 1876131) (lf 1876131)) (lf 1148555359906676926))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 4228210727) (lf 136350046027806) (lf 4228210727) (lf 4228210727)) (node (lf 130306960629957) (lf 1099008066416705644) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 9002839860469435924516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113810124955783) (lf 1080971122617221136) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 138552290541646) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 765699906978791436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488242360368) (lf 97861903990832) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301641) (lf 1135014320024813612) (lf 31337759301641) (lf 31337759301641)) (node (lf 1024065) (lf 9150539929242110165056) (lf 1024065) (lf 1024065)) (node (lf 1827019) (lf 78070694674446) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 1098986069003206724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416508069) (lf 8855446040869469945872) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 1310803) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 11007164452) (lf 7315693605) (lf 7315693605)) (lf 3457297))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 105565196386356) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644899552838074382) (lf 720657313366704136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 93469628776486) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398541) (lf 139651063988248) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669491) (lf 139654889193596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 8707628891700623392780) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 107757508788272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 954873085252239432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 8855365009061525962828) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 8781695092272004923406) (lf 8389369933) (lf 8389369933)) (node (lf 8389615723) (lf 130857453863016) (lf 8389615723) (lf 8389615723))) (node (node (lf 1400875) (lf 810734797835190296) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 1004410480452206634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 1310768) (lf 7047274567) (lf 7047274567)) (lf 3522847)))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 864791188308672536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 1826864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1062977066146562152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797121270329483274) (lf 3375481) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1089971177395601554) (lf 109964048269376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418185) (lf 74772159791112) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735119) (lf 93463857463338) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9150404810258172526636) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 1071933684510752780) (lf 6510288921) (lf 6510288921)) (node (lf 136905641205941) (lf 101167015591986) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1008911880453079184) (lf 98965710602256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 122604942131212) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 828743699055116308) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139104597410012))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1117015860944044056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 130856044576848) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 882795691481890852) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 7852171301) (lf 139651399532616) (lf 7852171301) (lf 7852171301)) (node (lf 1744981) (lf 720654015100207116) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 107763548586026) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116560313360516) (lf 878300893987373086) (lf 116560313360516) (lf 116560313360516)) (node (lf 1116998273120780468) (lf 9298276004821570879540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 680011) (lf 7010501416418004992014) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 882809985938522174) (lf 16712130803) (lf 16712130803))) (node (node (lf 11611185285) (lf 8855301925681393827856) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 1004396185324437524) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 7449600043) (lf 100067101294636) (lf 7449600043) (lf 7449600043)) (node (lf 1062970472097464516) (lf 16376291444) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 8560172045895129923620) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764490) (lf 1597464) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098977826827436180) (lf 136353669906516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 6272631652368769122316) (lf 729159) (lf 729159)) (node (lf 132507124990184) (lf 855785088431358000) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573028832560988180) (lf 1008905283517022260) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389140533) (lf 9298276011418640646208) (lf 8389140533) (lf 8389140533)) (node (lf 2056403) (lf 9529851918) (lf 2056403) (lf 2056403)) (node (lf 113643491687329514818043960) (lf 130855037943876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15637880999) (lf 12080021528) (lf 15637880999) (lf 15637880999)) (node (lf 7822338331541218279556) (lf 116009482977316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 93469226172458) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 116560312827956) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978770998051014) (lf 87970057420808) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127590573) (lf 1098969576328527910) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750792) (lf 11544059948) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642841239) (lf 8264952079822667284510) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 801717702841729036) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 13153894448) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014166282391) (lf 1080976073842098252) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228309023) (lf 9371954909019137376334) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1044923084413141012) (lf 14832804045) (lf 14832804045)) (node (lf 16980599027) (lf 134156391448686) (lf 16980599027) (lf 16980599027))) (node (node (lf 94569476931722) (lf 1144001175226662936) (lf 94569476931722) (lf 94569476931722)) (node (lf 57729796874311) (lf 116010422517808) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 11946688562) (lf 16577798375) (lf 16577798375)) (lf 3260709))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1116987273641295896) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 14160625712) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 12349341752) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 10738532360) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 104464745218086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417976457) (lf 12080144436) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 9371810767442782191646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 1044912086343614476) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 1062977062656868400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 8191210140627843104910) (lf 1080980471888609364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 1004393985495842824) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 6272631656766815633428) (lf 778319) (lf 778319)) (lf 2072701))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 3020201997) (lf 927847081589604376) (lf 3020201997) (lf 3020201997)) (node (lf 5302231115) (lf 1098994319904112696) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 6272640672762163413028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187621) (lf 131954281152576) (lf 3557187621) (lf 3557187621)) (node (lf 62128917192777) (lf 9127198728) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 7010564482205951082538) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46730922074131) (lf 16107462768) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242404404) (lf 8855301945472603127860) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14564368585) (lf 129751768203276) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618513108) (lf 104465953177656) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351843) (lf 113259361976336) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 14966423564) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095008) (lf 7010564470111323176980) (lf 123709958095008) (lf 123709958095008)) (lf 14093884494345342271550))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 7449485355) (lf 105563719991326) (lf 7449485355) (lf 7449485355)) (node (lf 100344237589254090412032012) (lf 1099005866588143720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 1098968476816900132) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301854223) (lf 13087408144) (lf 5301854223) (lf 5301854223)) (node (lf 134702591025331) (lf 136353133035596) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 8559928838321111941132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 127554758180906) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 954870333990141982) (lf 10671546515) (lf 10671546515)) (node (lf 1007667) (lf 9371900852629469298742) (lf 1007667) (lf 1007667)) (node (lf 1007643) (lf 8707610878401625505806) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 12751339582) (lf 16577880247) (lf 16577880247))) (node (node (lf 125906229502117) (lf 8855337954478412857360) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 122606687879206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 801730904363253796) (lf 1990819) (lf 1990819)) (lf 3293449))) (node (node (node (lf 40133852209157) (lf 3473755) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449600015) (lf 116559775957036) (lf 7449600015) (lf 7449600015)) (node (lf 1062970472097415308) (lf 720654014831771656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 9003074047650059616292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854093) (lf 107215269134360) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 138553498501216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679959) (lf 90169349013516) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 12348489776) (lf 7852679219) (lf 7852679219))) (node (node (lf 253979) (lf 1008913531129298998) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 8265069196502723313736) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 882783597659455502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 1071986461069115472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637880969) (lf 13825064984) (lf 15637880969) (lf 15637880969)) (node (lf 5302198343) (lf 116009617195046) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 101165807632432) (lf 15906676933) (lf 15906676933)) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 59926672416811) (lf 900818886352863256) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 129756532932656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 1062957274937262148) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3441009) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 113261912113206) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412361) (lf 7010528434717234380808) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 8781713119864653971494) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170764) (lf 12886237248) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 9150539910550412492830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9395634188) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 1071986461069115440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123705863954577) (lf 1135039060579942512) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 1071979315988381704) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 8707601874500905631764) (lf 1827023) (lf 1827023)) (lf 139105067245805))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 954873077803057176) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1071979319612260414) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 6567806592340562624548) (lf 16712016101) (lf 16712016101))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 112163608428616) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 104462731952136) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 101166478721066) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 9298059832039456702516) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 666610813397794830) (lf 16711885001) (lf 16711885001)) (node (lf 9298262528114529304756) (lf 1071957873766563896) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 136349106503696) (lf 1351717) (lf 1351717)) (node (lf 12953567416) (lf 1004403881503293454) (lf 12953567416) (lf 12953567416)) (node (lf 1925349) (lf 101165002326036) (lf 1925349) (lf 1925349)) (lf 140204310388927))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 4228259855) (lf 116558836432926) (lf 4228259855) (lf 4228259855)) (node (lf 130305886871749) (lf 1071986467847127148) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9002812838871671652388) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 900827137522073616) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716973625493) (lf 123159127523406) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 666609713886167052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 130853293113386) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532353863706) (lf 8265069192104676802624) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810635) (lf 9002776797980024717326) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 134153170223166) (lf 2039929) (lf 2039929))) (node (node (lf 15503646887) (lf 8265069165716397735952) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 14161281104) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1044925284241702948) (lf 7852597349) (lf 7852597349)) (lf 3326221))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567661928462) (lf 138550008840236) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100948774286038799349235726) (lf 7231763262812585050120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 765703199339659302) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398543) (lf 123158389325848) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015777091763) (lf 139654083887216) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 91268860657676) (lf 974871) (lf 974871)) (node (lf 16846348531) (lf 1071961172301299760) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 8855446071655795523656) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1071934784022380558) (lf 8389402717) (lf 8389402717)) (node (lf 1121530463204868280) (lf 16375513168) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1044936279761125512) (lf 16643981336) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512007) (lf 1071979318001647654) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 129753110380592) (lf 15369543845) (lf 15369543845)) (lf 3440927)))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 1080962874132037656) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 134154579509296) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 130852622024784) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 3195253) (lf 1155085) (lf 1155085)) (node (lf 1089971177462849698) (lf 136351656640566) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 53331750412305) (lf 93467615510536) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 828755793683021866) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 13691543628) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 9150395803058917769260) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385241) (lf 8781532961585907662860) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028053) (lf 15972810800) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 123156108132496) (lf 1134986279256260624) (lf 123156108132496) (lf 123156108132496)) (node (lf 105565935550622) (lf 1004393985764278284) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 765693305882492948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139105000128732))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 129753983303844) (lf 1117009263874179096) (lf 129753983303844) (lf 129753983303844)) (node (lf 8634004080183119200394) (lf 127550328922192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 801730896981262372) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 131954818023496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 9127460872) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 104465013653546) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 116560313360530) (lf 17046986878) (lf 116560313360530) (lf 116560313360530)) (node (lf 136902151184565) (lf 9298086853637220974644) (lf 136902151184565) (lf 136902151184565)) (node (lf 761931) (lf 10738581518) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 129754720993336) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348927598900822020) (lf 9297969740255699828752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 9530138638) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1098959680724140052) (lf 1925351) (lf 1925351)) (lf 1148553160883421374))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 2886000655) (lf 138549069316126) (lf 2886000655) (lf 2886000655)) (node (lf 121509793800333) (lf 15839420524) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930661) (lf 101166076067876) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 711647915559436422) (lf 1135014318145765392) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 828761849185206420) (lf 139651802185806) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002017000365523092) (lf 87970325856268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 1062947375842476080) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759285257) (lf 819754099167117364) (lf 31337759285257) (lf 31337759285257)) (node (lf 434221) (lf 9298113881832055013440) (lf 434221) (lf 434221)) (node (lf 2056415) (lf 1062927584633159694) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 13153992772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532105) (lf 9298275985030361579536) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 1728672) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 855775199403425830) (lf 7852564549) (lf 7852564549)) (lf 3522833))) (node (node (node (lf 13490004101) (lf 3539297) (lf 13490004101) (lf 13490004101)) (node (lf 4362477585) (lf 109963242962996) (lf 4362477585) (lf 4362477585)) (node (lf 113813078204559) (lf 666607517010395144) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 801731996492890150) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 10940039198) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 7379472335485979164702) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 8781415867995595816972) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 1044942872669356080) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 1008916280780783688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 8855446073854818779212) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 8781713106670514438158) (lf 15101305045) (lf 15101305045)) (node (lf 1024123) (lf 134155988795496) (lf 1024123) (lf 1024123))) (node (node (lf 368683) (lf 927828389891653656) (lf 368683) (lf 368683)) (node (lf 1646665) (lf 1071979318270083114) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 855781796473192498) (lf 7047274535) (lf 7047274535)) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 954863182198259736) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 1062965522482430002) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 15570567272) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1044909887320358920) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 1044928579018031146) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 8265096202707324796972) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901705) (lf 9395896332) (lf 8120901705) (lf 8120901705)) (node (lf 136905641074869) (lf 104465550524466) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 123158188531856) (lf 100065222246416) (lf 123158188531856) (lf 123158188531856)) (node (lf 139650796011678) (lf 950360685840629772) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457315920) (lf 81369229557780) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 129753983254668) (lf 1135043453861691416) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535388872717) (lf 130856849883216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 90165322580004) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3506559) (lf 1140973575) (lf 1140973575)) (node (lf 7852171285) (lf 113263388508236) (lf 7852171285) (lf 7852171285)) (node (lf 51132995510293) (lf 6051171644292049518604) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946225) (lf 1044928579018293290) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 878307491057238046) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 9372080995515052818484) (lf 516147) (lf 516147)) (node (lf 1007699) (lf 7231862345302922264590) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 8560172060188781084734) (lf 17114800375) (lf 17114800375))) (node (node (lf 15369347237) (lf 9298023783451228373008) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 950360686377500692) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 130851816718356) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449436175) (lf 105564659515436) (lf 7449436175) (lf 7449436175)) (node (lf 990904631520952460) (lf 5239505895649074839560) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 107763145932836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 107212987154456) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296204436) (lf 138552693194836) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974937) (lf 738667307924226060) (lf 974937) (lf 974937)) (node (lf 132507124990184) (lf 101160438923312) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84628054252196339615170568) (lf 1008913530995081268) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140525) (lf 7600977402648716738632) (lf 8389140525) (lf 8389140525)) (node (lf 1728667) (lf 8781451897892126474254) (lf 1728667) (lf 1728667)) (node (lf 13872496543862660726840) (lf 1062977062656868432) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15637733513) (lf 12214255640) (lf 15637733513) (lf 15637733513)) (node (lf 8412634141899923931268) (lf 122606552743972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 882798996190953514) (lf 16443580645) (lf 16443580645)) (lf 3375385))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 123157382692916) (lf 62126769446957) (lf 62126769446957)) (node (lf 999912930287337614) (lf 855771899257929736) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307497500845) (lf 11140464678) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605734408) (lf 11543273516) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505322675) (lf 9297969747952281223198) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 828739301008605196) (lf 2023635) (lf 2023635)) (node (lf 68727597867061) (lf 127550328799280) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 105014166282383) (lf 1135019269370642508) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341879) (lf 9150593983432754987092) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 1062937482922655764) (lf 16980353237) (lf 16980353237)) (lf 16980599019)) (node (node (lf 128654404575394) (lf 810742494416699416) (lf 128654404575394) (lf 128654404575394)) (node (lf 57729259986953) (lf 122607492284464) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 855785095008075832) (lf 15638257863) (lf 15638257863)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p43691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14742c28167218605ca870c7830f02172a86fc03b0266437600c80b8a1b712e43c086f4a1b3161424d85988f7f12d43df50d781a211fa86ac4b50afa134a869c4b509a543461e584cea19f10b422f50cd8bba1a126f4cdff074e37a2865c4b5099d432643a8872a083160431f86d92081431e08e8294a18b1dec3cb50c39f4a0572860c2411bc942fe0a09082a17b15ec3cb50718c4e41c285dc319075142e62c580c102ed42de386871d0b9542d613c83a8a15f1cfc2c887090e2a1dec85750b382ce42c62c5838102e542be3d890ad8d3e1a8c2e550ab862a0ba283bc58920ed42a645b886aa14f1fac0b950a58b260e3c851c14d030941de2cd886b116e1fac45a9076a14305ac064818290a30c7c428507b8a2e12bc83d48159052205284fc87310ea2092428c4af0a2e0504095815d0fbe1f8445b88b10fd621440b9853b098d427629786330ed941f683e8850a13721ac84cc8b71169425e31986e4a12b160433a8798a127162439d83730f4542464358a2aa11f0584159815aa11b162439d838b0f45422e28e859aa1131a543d2508786f63c7a83ac58d20e942161f58420915f22c445750838b160dac0b38172a103103c41bc851116220da83fc4af0a22131c7e08a2aa0fb22c445c507b898e057483cc85111621f8283bc17309de1e8a83ac52d0b4941ce2fd87b09f773eec45750718e7e164430d85cb0f061a7c3d8506f896a1c6c836cfc30b9541ae38487150b951fce43a87f2a0d31d0c3b445a58af61692833c50b0ed1419603080fca0c71d6c830c87310ea229282fc7eb20bb22dc40f505b8b221cfc3d9505984f237d2346c58d0d19415e39f90558e3e414e2948768836b00c40da50518afa0f2c268504f864a148c0b0504d810e3faa825c60b0c121432824c64b0d5d411e3a587b2824316fc2e181210535411645287e790ea1f9a821c087016141062ee86868407191404382310405401680287f8a02f180480b481b8c0e1aba05dc0910acd02de05b800b01751fee40d87faa07f19140ff42cd835a0b3281ec5eb0e5140ee31f823c9fa713dc27c8fd2a07317ec35742cd823a0b347f750378aee134a81ac743206714bc31c876aa0630234100502f8ace3e0c22880b8a05b002406b483190d220c2815c45308b6159a814c3ed0841409e2fe85caa04b0fbc0115023876e13041e35021835a16dc2df81d3002a0a7280fc1ad002600640e985b9053940760d085d9057a06ca80dc6b90d053f16293850c8edf010c7e247678ece13e43b750198c7e1a1280bc05703a540562c08796a02722dc44e47bb8b7e1aba003c7bb000d1ef63de8006913717a4342481b9136206a808c64d0acd225e44b88ab11010f8e1dd845907c50f261db85d709820f22807c52709a5403622a844f0acd1fa60b087c38f861fa2805c5e30dc922662b0846288cf1c1c096846711311e563ca85510f3940261dd83e2a00f01742865005915620227f6c1a71fd9400e1de805908f618141fa50018d063ffe32086430acd3ff631f86ae9ff7053c1864ff98c8a08027fbc3bb008a17bc1ef47dd877601142f783e08f7f14a426a44678f7e1f72230c4670a9e11827fac43108c51f3643487cc905b1f2c44d882c910f221c7f9c89b0ff53fc6327809304053fbe376829a9fdb17b4376829b001a07227f5c64b04011a362bb85250b451a2634485af0d193fa63e88fe7916e1faa7f2c5fb0c753f862f0863a93af179c3c940df89e21fbc451885a81bb037400980de938f1bb4165872c85df0b1c177833c9387270c7f28fe1093a121c4e849c393ae3f844e3848b1385275e4eb8b63091a2da24ebc4a509322d7a4e9c9b513a61c0c4eb4fe58956127c2498b749fbf3f7c7bb4fe3893a184c7af4b2d936a28640348b2c9fc327244e6849113813f7e7bd86bb1ef93f760f881e90bc618ea647c0930acd31b637685df0e4d31a67ee8c69191e09146364c69849e090c6344fdd993231ac12d8c8c9fb7172c35286869fb3023432282049faf181c31f86b69fab0ea445088a310413f4e2c687b10ac211f241dc89310753f462c6852b0b453ed62c684b50a4a14327d9c58d0a5a1692713c58d1f6906962c78fb28347068c0d081a51c4d105620a84110a193f3e32586b09f9b1bc40d682ff05393f2e32682009f933e6c0c58fc782d6008a211c3ed07de074a20ec42309ee10727e2c3bb099a17ac1f149f7818227da7e1c6490c8e159a4fbc0c513ed3f064368fbf916221427dec16b01293eee458886c888f109c223484b886a12123e0c7c110953ee6295858d1f62153c2d044e989de13a43d14fb78b1e0fac7dac42d08fd3ece1f584829f630fac2c6847e9f5f16342bc85a09f5b10b422e4fab8de60a6a35ac64b04091ace35a85b70d653ea62c5852302820c940bb8fa782c23e963f588b70fbd3e8e2c581670ef205d47d0c7a31f3f1fcc43a88be9f3b02441014f9b828e05a40c54f998bbe18ea7cbc6691f2b19ec2e54f9386a629a27c8c66b0cfa172a7c7c31306ce3e3614482e89683050c095815e9647148c18e875a8a670dc47c544db895e136c29984c694571614288856b0b3528865108b2316820c545944a21945628841898a1896470c7c18c8b229f1705140b94f898b0a12b428e859e9f0f15b42c284a31f0b14742cb4f83810a02242b34f81834206d27bfc03b0165) (q (ReplayFast.packedGroup 6 0x2c8e39b8b228a67162c29944cf8afe133a839c59120e5486e0c9914aa18f06b486345a58b2216921e4c02f0791405e0d49016a06306ac8185035866640d2826c1ab20993f660d58fd8938f17b44e34fef835a3fba7f6c2cb1fd9108e0d484229f9f181c7e74fcb83563f2a425c58f10953eae0d68faa8d6b06ac35a41c9834e07221edc3bb07b50f861dd83e08deb12e437a4f9d83563e72091c4bb0245074e0d481d283fb06ac0fe45a38b1a168a26bc4b509ad134625a84d089ab12d426a4437877e10da1eec3bb07b90f7e1dd83de88ff163c23f45a98b1a16a21fac3bd07e908160d5820483ff06ac0ff420183560802240c58f090111f62c7847c8907163c24144858b1e12123dcc5910f711ec62c887b08f6b16443da429b835a0a6a14ec1ad05390a660d68298852b06b414a4297835a0a5a0c4c5930311060e2c98182830b164c0c241878b26061a3d9c5910f651ede2c887b6a43314ac8f552178ef6416a90ac39122a5436e3a290da840706ac1014ff183563fc2909c52b1f5d3e6e2c98f9aa4231da43b391790e7a443a907c7830f021a8c83890b70ecd062e2c9818aa41b0a3c2e5520b87da1432904c1710a8a11ba7c2c51d0b0a058487a8f848fd314743f48a2aa40f10b423147e98fd221da871c14121c548163198764a40745043ad50a3872a428a900c14305d9133e25a8721099d41ce3a49072a3ff1c8438790aca3fb1dec823519b8256466a8fdc66322791e7633787230f3947e62c783eb0a1947de1c4911ea143164c85051f580c247ce1e0841aa3e310948f7c09708c547b63078418a3d716342bc85a2a3d3163429785a8a3cf183c3b64829905222ca8f2c7690eda1c3483851e381920334011459b8b0a166a8b6c14122d947861c1911ea3bf10b48eec57908b9476e2c5814102e5476625386d4a3af1c643b451d5a0ba0ea28e9c12521a51fae27087eaa3a31dfc3be85caa39f154c2b2879a9073228c41c5185a30a1d9a8e4c66f239147363bd9094a39715ec2d351c98cc6172a8e3c36f075147162bd9132a3871c4439190aca3831d7c44e88b5916e162445a87a2a37f16342d251bd8fbe46ee45b88b5235d46e643588b7116a46de3bc91b0a36b19d43ca51b38e861c641968768a3630e0c844c589211146be3bc9108a0ef41dc8d6c4e109be3e828d5d1850ec946a60b48fc68b4f16340c785a6a34f164435387b10f6a1d2c1cb51a58a361de41c29076a1af164c1f590d6a3471cdc3af50478b260e5482351a1812e112a8cfc5930d4e03443d88507090545863bc858922c146760558022898b12bc262519b8e0241ea2d0c58d0b4145362c5914c8fd7162c1d4881f104222dc45187eb114205cc277875ea3331a3c0d251978c7e44f28cac3c31eb1464e42187d0a3232284451888e89a714a42695041a0821e528c7c1a705b146363b685ff0a19462e39f8768a3130f0c20451278e2e449a845c58b21153fae0d58feaa30f05040ae51858db21e527c5c58b07163e2a891c4af024a131a873c58b224521561f590e6905321d442a47d790521f5a3e9c7e30fa5210e45b8842a307162439a91829ff3460436a416383563fe20acc16309c205628c1c6950daa1e9c8c0d099111545fe406881ea2fb1f8c41044d3896a134a868c4b521a1414625a90509123224c448506789f6419a8bdc5810cea1e4a8bcc7410c361d928bbc5810f25133e1e884cea01f12d42bf8725201d134e38b84d2a2eb20344355173903e0ea28b8c2651ab945be2c08798900f20a44034805912620128b6c7770e6a45a28b5c03f021945a61c28fa18b123e82183c523060d459e8a4875aa2cb1bdc3cb5163826204bc011516187061e8a8afc57f0f35457637b8794a2b710b42b3515985be0bc416e51578eb60afc0ae50638a3628ac3809062a23f16142b78773223d0c1e0ae90450eb50c16182850b060d45560a0907aa22344443ab4fa19f4205ca8a9c74b225b1644896515186520ec28a7c4af0dfa131a8a6c17320bf417c1d450a38aa6152c851514b8b1a169a8a4cfbf113d451e3098f48903322c440c5145895e0f0c261480d916e20328a1c89f0eb5404e809880ca283426444e513f87ce216645b885909e144f63a287490b9544ee14382e8a273427c1d451378a8e423289ac6f70eb544ce2c6852b0b41209e4148826a26309dc1d4512f917a21264498848a25b1dec3d9512b80d20582894c725224f15fc3cb5125850e050c17450ef8b160e2c8775123870e3e2a7c6c737062e3e32880c589220144862c287370ef20dfc88fc7a32136166a88ec37b1c19446e28f91198c261d7a88bc589071a422288ac2b902b5165e28c84a70b2d444e0688fb6a22313ac206510f8c4e441c2e5510d89da056a885c06902b544262c4873b2201441e331877f0f2543be3b990ef1f15441628c84a90b31134e2bf84d2a2071a5436a5037896a40da845d08b028221dc0b987f590521fd2880c3890f4543fe2b28796a1fb0af472850fb8fde43e617488119146204287bc15d21eb21bc3f1c8a30fc543ce32c8f7aa1e31d0439e85caa1df3e7c8464873903e209445b88750fd621cc0b9853b0b3543b615588b7101a0ba282ed05d116943ae13b8df4a1d3093417650e78d4e11f2872c591072606142b287b2a14f16140b3859910d622dc0a08381214d42a685487eaa1c7) (ReplayFast.packedGroup 6 0x21c29b0c4ed08dd4d7e2449236a6bb3e5c3cd535b8d2e1b3a9acc37d02ce487a9abc54502e14d5631f8686a6a701440f553518a5616a29a7c3c10dee432a9a6c5791f654c06293857f0cea41441e59300a6970e540c253498c6a1d9a9a3c5610f354d162fd86b0a1030f0c2b8908109894d0e8b384c6a6830e148ed533f807e0f7a414c4c310521e32976d2ed11794cf6236912f0f414cee88781f2a6731f8c96b53378a16061299ac63506721d9a92dc3e701864b5c41c840ca21b04ac92d932e881f103c20684c122194cce22585430f194cc61958e06a65f15cc0958703098d4cb61e0844ca65705343a5839506114b4e29086f709ae0f0420792d308154ca62768160a64f073c3a6860ca64b1d0c3b65323807201ea990c74b072a1ee298fc061083d4a060b39280a6171cd4985531d80f64c6e00a8132a6331c7c19c8768a62f1ecc3d883650d1e05dc238931590921fc2989c12b20f54c468e88566a2471bdc891529f8a3a04ac94f530f8ee61e82986c32302ba13bc3ad530b8d261e82984c56108c64c1e22e9305807e0f82981c57b0b414c0622e8461086200ec0585079a0f2056297fc42f0b954bf67cb92fb885e117297cc747051e1bd297bc5430f414bd62a387a2a5e73f9c84c9137a26e3e2a978c5cb25df10cc350847ca5db212423852eba5763d5a974c77325cf1cd43d052e581820e340bb8f9f0f45423684691411645411695f904523454b8e01a807aa5c3006409952df8f86230296ec03308bd4b6e2dc8726906f103c41b84c2a5b302347f552d78fde211c45852d5a57e411459151f38a2e12bc0a0858b0e6e2c8c44e889f10b23efc1f291f309854ac61c592b121194b4e276875502c14b46276840aa59f194c36952cd8ef24b2e39a87a2a5931a743d351d38dee474a23ccfc308f210da8d1c31d23454b1e1f5847ea58b45e48e88796a587110c36952c182860c540b052bf82860c740b052bd8e6a447a440c3e708dd218e30a886311014aee01c83dca5731bf4888c61322214ade13d80fca56b01e431b81130222107401f92b3810602e27e6c14f1f994ac645f92af8fe605da956c52d0b414aae27b85a0a5533f9c435859aa54f15ac37e8a2b1f833f0426152a5a136166a951cfbf10da166a950d12f08d921064208852a53f15ac3809274a53b072c0f6529b88e644bc3d25299898a3efc4368598a52f11b436787c18f82225294ac14700454a4e39a92918ee61e8a947c6590da54a3628e83c49af70f0c6bd522f8a5e18e4917841ea51717ac1ef5289885a11f2943c3e708e54a162bd914a8e631a5c239472b8e6216c439551438a2e1bf42b984c720f63efc2779142a50714b42d452818ef20df47d0527f8e6e145c25786fd0ae62c8c44e889f10b23efc1fd84c2a00b3e048028284a4fb109c237527b8a8a11ba93cc5d31f0149de2b586fd24eb16647e084c6a4e7051c09152718c0e074a937cfc30d6149b626b8ff705bd49ae3298794a4d30d1c42f52678ef61ed2932c7790f45498e34a87a6a4c31d2c3d9525f87fe216292ec52721a5496e83c815aa4b3041403988a29ff707347fd5257810e02e2924d2490ead49562bb85250b41494e32c86cea4a31bdc591523f90ce48fc92383c10dee135a927c6fd164549169228160a49b01142f781c8a48b1f8c922524ba0c20f12924c4eb0811491e3098760a48b21bc1e252439fce490643583c4a47f20e44338613081213ac3af523d8d4e48ee3bd87b0a47347fc3d85237884e11b291ac2c92467076418552318c1e1d82917c5070ed548b686590d302620f7a915c04307bd48a6216847ea44f1c5c3b352258d2a0e243d350b1828242c2904c6390839469e3b99116a34b17841ed519f83860704804516d91561b8a3e2c7430ed51ef6012812700d61ef43e2512187d6106281fc529207d443e01a803909a144161eb90caa14f1a5c369507f8dee049426a506f8bca179c3b28507083140fe2bb85a09fb71bdc329878c9f9b05240114fc9891619647d1c44508da20f6421883c9683186c88748b78e1641ba458c587241122ae31f8fda9153467c8d348738b0a21ca451c5931f9122860b3916c9127059c8d248898a3a429a442c56b20fd21462c5885090fb146c890487b80323f3243cc517168121d61c28fa290d3161488241b58bb606d22cfc1ab207d05d62c58174878b16142cf43b7876e0f121e3c3b7078d132625784c8836706840d941b9834206e2237c58708dd131e25784c6898712bc261459d8b0a16723d1c5890f4505e62c5817882e3162c0b841778b1605da3d2c5890f491e862c487a08f5316243d444758b0e11d2239c58708e511b62c3846c88e3161c23841b7834206da0d8c1a1036120d643a883490c722ac43147bd91561ef23fcc8ab0ff1210644988408fab224c3ea485b9146216a433c8a311412176458885c907f22c441f485f916e217a401c8b71005207640e88849067207441943e990d20fa23e3c8690f8d205e44488168fb722243ed45ab915216aa003c8a9000d16ae43c85aa90cb21f42d5486390f616aa2a4c8670a912186432854890bf21842a4485d90c61522278c85f09e1216e42d84f0906b217427843e9906a0fa2911c73524431de48b4c16722d1165e2c28596a43f05140b9c58b02e5487628e85998b0a1662868c5270afa43423d3c5890f4d))) (q (ReplayFast.packedGroup 6 0x4fbc538874b07224f9c53084ab0c26442427d83091ede31b47b253ef82821dcc39a92e4a7cf14ac3a583910f6647ce2a885a0a21b29bc2b9852d06621d0c3b4876d0dee183c884863914c1442628b84ab00d24422207ca6f0ae6276c28b8a411336297c2078a6d0dfa4ae4030806914c214ac8f9440f94de15cc4ed8517148205044cd840f14c212ac034910d14b60cdc9f38a710ee61cec97253e78a5a1cfc8c5876d0dee183c884c83707863ebc531440f94de266c35c92130d12298c25286591ed1027e5348a5f2212027c2078a0314ce29842b584a70b3221ac84c92151dcb46dc538440f9406276c2078a6714c22974536856b0c26166c83091a2881f299c5308a5d1456129c0a1886b10de3b9441c87e300d20cec0ad92c1024a296c38c876705be183c0f2840f19754ef63178766a213442453452b98dfa4b528d8c27b018203f2884c09f221214c43a78a0314be299c53793bd145621ac84c92b90eee4f6c8d88a70a7b70e441d752b9945621ac52e8ee501c6065c93b92a794e247de39d91f6a4ef0e4c1d752479fce4d62884c09f1406276c5338a6f14c228ac253886f10ce442437e92772572055c923510994de299c50189db145621b47df932f14b621ac84c890111fa297c9de8a6d22124a9c538877323614a9e3a1918b07224a9a884c9db145621b47df932f14b621ac84c890111fa297c52e8ee501c6065c9ed8a710ee644229edc73f23160e4c953c76d0f661c7431190e09dcb29747f3935914093296034861320892c761988b198f661edc8c5876d0f061e042fd85df0b951fa61c390b88f9f43843d84657945607e61be812782ce21ac7f3921e813f280c52f87e909f214bc04f89db14ce29a4536856b0b36049c435909903f24f9c53841f98b3621bc4339215225a29741c9831d2346290477386cd111104a613d8ee6824f0eac8968b1c813f29a452f8a0316321fa429784fb09f20fdc4ed8a6714de23ec47f8a6d0ad628ac37e92a710d621b443788771fce42647df88af10ce1f5c99784c727b6493c52d8129024e29c452e8391061a0c243bb828f0f1a196432b83b7105620c441987ff0f9e06c48588a05095a09ec65289c70e4e16bc0ff8e3503f2001c04f80bf01f5329609282df03ae3b940ab8ca4a793059c98fc38102e91fa63f48a689f170504095831502ba41ec3ef853b1fce3e2a89bc81310221fcc45d91368fd3297c9e487e9263e280c4ed8a6714e215ac515886b10da42647df93ef27e2131c0958a5b22c21cd48d98a6ca7e31bdc8b087330e6a1da453653ef945621ac84c8a71235e29729f6c167070a1de483b53eb807a07229f4c7350eb54f9e39a9160a7cb189431885caa7c3299c9f090908fd34c7c5018a6913b648543f48a6714ba15ac515886d10de3efc43384c7164604ac5368a5b0e32462a3f4c5850ef6485437b918b14ce29b452e84af14561c040a1831d0e6e21ac4378a5b0fd2216443387e300c20f948d1815d0f2e183c0928581083e467c16f531f94064c7c58e8a68a7c717943964b1d94ce276c1978a2b10d60c449f084ad06760cd452d8a2b10de1f8c095929f02ba050c58e53e1a1323f9c5028a5d226e29c298fca03263e29a29efc5e527bb18fc2e5531f875644b43a287490e66141c3bd87b5242e4854188931f0dee299c1888a2b10de219c3ad8a6ca63f1e5431f89db11fa299c4808a5d0b96050c2ee85e7263e1fa29e4ca6714de276c9e48a68a7b31d2c35593c0a7af469c9eacf9f26814f269ea93c901c615cc52f8a0316321ae4515886b10da21bc84c88af10ce4f5c9ec8a6d27b629c42c883910e961edc3d9855d0f06065c0a6830d23f2412c35853db8ee61cd43c687570d761e829ecc74327a520b641683b6a7af280c58c86f70dfa41a4536535781864d5c23853d594d2297c5018b19145621ac437909910ce29749278a6d235e29c439f93d38c721db29e8c37d02ed4f3e0b78196a79b030c0b853cb90de1f8c435880d028605740b0812500c20b6c0f8828703960baa9e4c9db14be281453493c794564f1643593c39fce42c60b390b0a7830e4487087b2a683059c9a053bf8cb2298a58fc38714b928164cd818d1481280e5028a030a3a2c7a502c5170a22281258cca67277a1d3c5348a2b10de219c19a872b277e1bf43808b18a77f0c443b08f190d9a3dba9dec9db14ce29bc5348a6d14560cdc4368a5b1f7e4cba9ddc83310014ee677e84c11b454ede52d870314dd4ed635586a90b954ece2f383dea7631cdc18b875ca75f05ac0698182a75b0fd42865281828a4a029d5c8ad0f194ea606188809083130c420844ca293130c8a48756a74f1ddc42f53a5906a22929d1c73b10b622ea9b0d36102e14e862f583daa73f18dc210539d8fea229a9cdc8a5273343242cd53978dd61ca29cac08301614e4e18b875aa723141c210538f8ef61e6a9c6c3eb08f94e2e864859ca7131a9c3d851fb8cde47ea9c3c42710bd4e1633a86e487bb00fc1ee53838ac6118a9c0c0c302e94dfe1f39236a53315ac288849b07864a629bec0cf00454a8e95184c6a6f70f842f38462a6f3015c0e95377818a11ba9bac73f0ed9479639f91e4a6e742a42cc53718ef64dbe39f87b0a6db1cec948536b8c5e172a95cc83910ce4ae2398c3e70e614da62f79008a6cf1cdc831536585ae31b416f53639092) (q (ReplayFast.packedGroup 6 0xdf47c6549d8ae641eaa4dc72b1c49430e0a290c3243d52661bd81f71d6d525e3c187b8a92b34ac78c821d1cd9524e0fe8cdea9233fcc3e5548f846a3f6411f548d908611c2a45c637083952262b7887ca90f19dc11f4cdf99be086c108822719e1337ea438cdf042e38b2a43c20b04423372a42c5b90e59520e68682171d455206020947f8bda0722a3ec613230545562b59154a8f715ac43e54718a3651c21fcc4af07f2213c42b8fbf10b21f0c44f815f07fe1d72a3cc677046d136e0a090c323b51326021900887f701a47c243f9895e136c26483fb02be1f7c3e18859114e0fe21fdc3fb080a216444e875ca8ef22ec8d754758a72166aa39c7a721361662a27c779289d51c628a8523146951be2b884c6a8db17fc2fe850ca5bf4b7c0af50fd8ad6131a840c49d210128c687e8a370a36148c28f8a30a1fb144428b8513146128de51b851d16fd3c9641f844a94071d6c591851514691fee2ef8a0286c706cc3fd83629ba7374c15590fc9ba73c947364dc79b8e374aa16d42d0b31371e1558dc6a8d717a411981c8a8d3164c2c8839ea8cf050c7c65465a1ee3e1a6fdc14302b9374e6e98dfaa8c7057487a859aa8c31c042b89342a8bf0f0c262545d8e0226da846c7730dfe4232a2dc6ff24071dcc90187a2a8b31cd439b8b46a8af1d6ca2ad0610b314f8629188670fc61d7c277815c960b15cc38193e120f6050458254538ae64f826e9c2a71ba5371e15e8dc698432f8c1538c20a8a314ec29c8fa09e4b0a9c792544fa1f21e8a40ac815118151368d788bb0fc60572a25c143060d51261bf8f8ca88f204c3f3815c94731c0437f8a38a88b2c8ca21d141235d43e687c88baa8831cdc90191ae997b32f463380f11a6150fe256859ca87b4ffc20c543b8f661ed43a291fb215a50e63918794a86f12244445309a38a15ec33a9309212950d633a8faca86705143f454318d1e1b72a17c3310e864272a16c8b510d550ae30d8766a85342a49ee5427884e031c98b54258b0204f633a845c826f04f40068136a8474d8c239542190d642648b0541f8a5e18cc20c53e182861c0c9f0520f8e7e1ecc90787b6a83b18040e95251a6b21fbc43392510f2d506e005807aa8331cd4a0bc0c110e950561c18f26a82714b4834c33120d131b62bd8c6ca2cb1dec8b24c6d8a5a31b2a08d1b91455503e01e80b0a81b183c881c27b22054a1e0468022a1731c643b34a038bba1e5244dc393242d20de322889a813f297c04f8a03032606444cd8a4113b629ac5338517106e4714530910914da42e452e921514e21cd428b84af0282162c3bc934102ce0e143f687ef0fe6216c45f83e507ce1ea4532868f08fa1094216885d0ae2298a85cd1c514c201a40a092bf0fbe3f9c3f448379482266c537883714da4a1c52e88a114e20e443a587b30f6e154434786a72266299453083810182124c1f390b928134c5423952878dfa15cc28b8a4102820c7483d812b250e296a9dbc77321194a1e39b831d02820df49ac87ef10ce1f8c408875d257e0cd4176860f00c2072c0f8483794de15cc28b852d1f5e298c9438a5d06621d0c84e87690eda298437b860f00d20f0c24f8836a50f29bc2b98517095e050494393b714b604ac9f0c31520f54a1e2968141120223f419b91e514e21dcc1c5873b0b161fa43f787f310b622fc1f287a90d1e1a74532847d140b153c2d04a03813e297c9438a6b14ce29a4502921514e2280c5368735145621ac84c93e0a8030c8c83153e1a42a45845384a03940a0cc45018a41260b0e3c1d74a03940a485453889db14ce29a43bc83310e86427453085850ad612bc501816726821fb47f3885d10d610949ee849b14c6160433a938508ba118c3139304940b29a4533856b120223f44ed8a0314ba050ca008a6d063a1cdc9f08a05148221f4538877b072644b43da84f90a0e1d1485686a706f6299424b93dd1f0a21ac0308069101a18ac5308f8d083e296c2f5833527954f8652e8a0314ce29a448088fd02de065c07193e10ef64d647f3886b27ba4254531848914ca1a9c3d891fb0dc1500652e8143120223f4a048a710e760dfca05940114b5502e38c8337269150263bd90af0e7e485c3d883ab2309501e37b8867164550160438200a8074bcc435540182560c54144815d05d220343ef50b9828242e29ffc03920114fee1df8566a50f027c52f8a6b14ce4a1c9538a7114d228ac4358fe727f629049fec38f27ed4fee9a089daa54f0e449fb528794de29a453389db140629749278a6d254e297439f93fb140a29041c987b70d1e1a9c5328497018a0cec9ee909d10d629844219286a7f71ddc39f85850ad612bc48088fd02ce4d643f68fe71f7e2174435932f084a4f7452d8337213a479453084f7091e45a453253f98bda1c9a9fbc32f075d0fe61fc875ca7eb07e42cd524fa49e4fce8308a2aa7e30e0c65753ef90ee1f5c07e53e7871a42e29eec56b0b3145a6353847c881f42a4515409f94be027c0c98191133629044ed8a670282145c207857b221229b48e28a6100d2184c9ee8a5d242a29c439a91690dee1d5c44e8fe7268145a63cb877122d14f7695f92470fbd44367cf87a6a21315ec9564c6d8ef61cfc90b87b10756462c3b687990e2a1c242fd93dc881f297c04f89db14ce06445208193133629bc2b9840f14ba443453686fd065e) (ReplayFast.packedGroup 6 0x7b257dc2011fe24042509d1e3288e06240c3814b1f8d219689e87b68f8701cc03680228caf00f4a3543f98f860fe419a865714fd20be04180da8caf1f0c19a865710570cec54147758d4e10b4371847d0c3e18ac28387ce87f712a41fd46578cae4fcc50987c3066a0cbc37e8afb14e50456012883f0ade161432c84a1085211141e3882b105e16ac3ed8775025a12cc08a885c885314f4213842910b2219402583e8a95b14742cd53f38f8652b232bc6570f860cd45424a1980f2044250ac617100320744004a13866a0cec32b87c307f20cbc1888a19142a284c5058a1b28e21cdc37e93f30eb5195e3e183350cae2772a55c6370dc551ee3bc942c8caf1f0c1fc83350cae29faa31c56108b936ce04686b48caf1f0c19d83350cae2a0a207c40f243d195e19a86570f8629f232bc7c3066a0cbc5398db30dee1f0c19a86571f294d9e1f980cf08fd3e56a3d8a868caf15ac7ca83930cae290a7cac909120a1dec39b851d062244b43da84f90a0e1d243a2879523f618fc7ca8a81227a29e43fd85e70942166443788672232106453b4db39b662bee9f98b2295f32be42448afaa53b018494e4db38f86229e19a832f14e5215ea55912c8f8736cc45383f928e2518c9b387010ad604ac2638fbf113e215c3e1930ca6cf229ca318db3065e0c449b389dea97316fc396548b80f2522aa31cdb3065e518c54889e902860d947c58f8d149e20441c988bb235e2b82a31c32f1b662a444f4814328c62b84a58d1af102a5122a31d463065e0cd419d83f9114e36cc54889e9028652c4a3883111b6e15a48ab54b3a35e2c42a58c733225a5162a31c3f91b6651c4453832f06222b7c37f856f0b3621bc433875b0e6e2a428abc59b10de219c3f191569b670cec6d98adca4e71cec88f4db3914e0cec6d99272a88f05a40a38184a4e70cec4f7832f152e15ac288831124e54a8e2b592a2a4e7050ca3148a787f20cec4538ae4876f4eec1db4b0382d249ca501c2970de61bb43cb48a787f227ac1fc833b066a0cbc4538ad9025651c41888a03160605743ef880d152651245744b0382862a4a501c70120f604ac1888a0306ca0e4c5818143288e3e3283dc35915cd280e09583111526050c83d85691b6d229e1fc832f15b20c44549812b02821c04a38815d0f86229c39b8a02a95747ec3724f958c7e3e52a52c5810d021e626d3c37b1b4d528630b806b0f8e220aa4ec1690acd526e04393d1806602ca9dbc489273f109c23852b9846e443611f90e9810e08127a7c6f7060d2c1633b879890f30e1c86143f9a1d20c441978335067621e41d58b0503223d3c88689d9149e291452c852329861c0409587370b1241ec1fc85711492484c525510d8b163e2c54889df15361454380812b29861cd483d83f90ae22a2c9098a8c9f17527ca5293589e9f43a4188832f066a0cec43c83ab160a06447c5872b1e9e295c4f88adf1532162c29194c30e0204ac39b907b07f215c455d921315913d3e37f92b91e9e27648868a4ea5732a444ef910da98604aca4e4f4f8dfe0e1c7a750e986220cbc19a833b10f20eac5828193032229cc4ee8a432986267453e8523095e43a48868a81273e2a1c7c5872b150a1bf495c8f19164603ac44e8fe727a14e7e1c5827b1de5443634785230e6e4e7c543838b221a1fa29cfc58b0d4e29ec3f487ef0fc6216c0b083e507ce018453b90ed8a564e7a874ca7d095e162c9db8a8121d22a1c3db87b509f2141c3b8877b1f5e43b49ac8167150a29e453d87ed0ae652c2874c38b0e6e44dc77990e91e994ede9db8a8707164f8e7798f4d0d8a3d1a9dbca7d0f6a1dec1be872b150a4a5637e8f4ea1db1a9c23e85610f693e2e2bd8db6960b2a0c0c88db3160a15ec6db8add152e27bc5798a552986145c39d838b02ba3e2c87687de9b6f44b43bd87450f2e4f8c3cc4b059b662b744f78b0515e136ce56e812b13dd360e0a5929490f30cbc19a833b2942360c4f7831115ba2a0c54b88790e064a14578487995ba2a0c0958517296e4d445638ab928de215c3e18879229636dc2bd872b0786101c6d94db79b6e452a517c5150a3e28ba6dbc57b0e5636da6c1cd8329660cbc18889e913be1454380873726a252dc4f189e50ae252aa6c1d4b3065e0c4429193b71b062a4456d814329361bdc37f8adf0af63f4455986132972431457054b98e6e5124809875ea9370cbc6c18a9102861cdc9db8adb066a0ceca598523062253142d18fd109f22acc309875d113a2034a4d94b9225a0d947c654c58af6526aa61c14302822912a60c7370e6a2a6aa5fd3370b46439627c84fb21c952ee9d2875ea66f154c2a88393266e36ee1c987b29b6736cc8d28dbaa76f52cc19d8335065e360c548914b0a9e15ec3958adf0dfe4d4455994b7158252ec4d485a909ee4edc56684871edd52f634787b0a76f11fc23e80d10d4e293c9db8ae0a9774d4455994b71582127c7b754b9a8922b826c1d4b302561c04a50833b066a4a143958d82a2bb19dc8ae513f8b0e44fa8b3c6fd22cd52de2bc914aa96752b419d8335250a1caca5954b580f214ac21054b3950a1bf471254b1884e2172a57c6770f2952b619a8a7ca9570f0c8b3d1670985527e0a2949ea8a704aca2954a98b7e1a1aa53c4370acd52963f98812a947031ca04d40902f121062b883c31081528619a8136a93f)))) (q (q (ReplayFast.packedGroup 6 0x275e39a91408fd3393490b87e926f236da481c20504691fa648189d7225a1dec2e091290fd13a9e28d8ea7078941fe44888709d4f53ac4384e718afe16048044903a0fe06ac0d481ad12063a9c73882491d2953de1fb863aa9eb179c2f5879499cf339c72482271a1d339e10d822119cd40b681680b293af0ebc4eb83f89c833904683821b19c5390611382211c81275e3bd857f2252275aa79c2df023a0a72672cce5042e089c7194ce599ea084467254c98016006409a54558012005409a544b8a361284a2b5429803a004405c4e5980aa0eba71dce3b0436088c72c4e3b9c7608a4776507fa0fe4de619a83aea65b0d0c75b50e98c9643a24c1c983265a25e42508972a65b129c24d897c930726344bb8491130549d62889274a0ff393483f51978fae21da862c511285141fe896877b0f6a1e6431f92171b6e1fa448292150512242a726c57f1c993e761bd8a729c9b0fe41d749d7a25a13e43bd87b5242e36dc3cc89d7232d1fa627c877b0afe1fa44ebc57f0e42275c86547e99c9a00743f44ed79c92339c1128e68869b0d346f24ed39f3a159a754d4550ebd3a0632581fe9c9b15fc3bd913d0e4243143c94e3795060a2454b4e2f9c5e38dc76b82091c9938de10782151c6d39de00c813a9c5f3aa474a821f1c5d240e481824304aa39da481ced304823a023f4c4f9120641fc89e80170fd1431627c94dd2196179c83fc01f004244f2483c0d10d61240e0078011227920ae3039378903b10640f3841a8fd304cc01183bb09a11f6628d859a80ab0cd402a89dc8cab47fc2cd42eb8ef615fca25411588e2019629b859880c71ed43db874921c1015683f83c1077619543f494c90a3a20ac1fc84bd06760cd41978311103a290c4828907120626745418a73298e1cdc0a190c514ee21ac436886f0a4e41441e9880d10ce1f8c8e98a791646468c95f815d0aa615a42bf84a300ca018c54286f9022a0bac176811706ca04b4a238187030a1f6402a800700fa008a83fc7e9299214741fc833b066a0cbc188932d01c62a0c53994c70286431453b886f0a4e219c3f18b2320fe0572a78c56d0b3153be1c98a12a9db15b42508598a1b315b486c40d581aa034c011487f807e215e04180b28cab0cd4197885714e510a604380b2822b20fc2c285cf0bee04542148617088a21fc32a85aaa98f14742548069078a43d495f532d866a20744ce51e3877217d41f488839106185a42bc33b066a2a0c40e87e929920fe419a831110ae43144359099235e2a1a862c51d0b360f144ce856d095229e48288a7690af1cdc40e87e9299214741fc83350622215c862875e90af050c40e87e9299214741fc83350c1e215c092932d218b229486483c5298e26744828909095a43148f18a8090af0eac40e87e929920cd418894e90fc62674482890910de3e24a63885715014cb63f494c90a3a0c4439b875b0dee0cd41d5881d07f24314a63886f0fc64cb495f54c78a3a166c2b78a84a8ef06a40d381eca65b1bdc28e899d150a01a41bd856f14ee3bcc2cd852721a203dc078878b10da135453c883f265920764158335103a0634521481d90560cd440e8a42a807010402284d0a37b16ec2e086b0a26b16d400785c702661ca4869481da98e2072880c5fb0c76285e2d786b0914f074c3a486070f71207619a832f14e60cec19a8a830fd2532428e83f9066a0c444538a17103a46f495f4a17828646f4a74481d8e6e038c28e831128ee219c3af87370a3a0c4440e85350b3621ac84c8a16903b240c48380250e6e050c28e8585097a219c42d875b0bea012c1ff85cf14ee01ac29390510f92474c53c881d0ad215fc30b859b150a21ac43686f90229285e29f9100914f0cd4543482b8fd25324415856f226920ae19a8a85142e0cd43f494c91056229c54393f5828a1cdc28d838b23fe51442cd51ffa37621aa8b2d4030b35285e8b28a16a3c747fc8f186e0a2cb1fa4a64856d226b229c415851b27e9285e1fc88a710561fa4a6483350622459450891cd142e1cdc28d935922321fbc5078867226a43428b2c8a710561fa4a64851b07f245943f7886f0b3614ec87351658afe219c8b28b22a8971e648f18796a16721ac7f390b2a497128444451d390ce1f8c8e951198a36129c9259118a0a3149c86890510dee0494a2554eb91221b4a792cf2510d914f629e846ca48f15bc2cc482b866a20aa3f4c33b066a2a0ca738191066a290c1fc87e9066a0cbc4ee85770a4a04948698a730dee2c8c5398995a48e227243cc7f110921fbc2c594ea8fd3539c19a832f14e60644521816703260c443f489950a4621e23f4c1450fd21fbc3f194e913b953ae06183e710b614f423754e98a460572a73c68d07f132962918ca4a3a7148c8e98b22a9cb150c23651d3a3a60572a25c7372895538e2f28728a9bb432ca6e90d2a9c33e443cc54df852e1bcc37887b2a9bb010c09951418eb645043d05397a3a24e5aa6dc0090165536682581d2a9af3e6c0a5818b1146158c1f9847e829714240a5847f29ab10d401154d38906120428494d18ac6062aa67c52720a153362938420a997080432586450dc1532619a8a7ea18b15fc86254c787260ecaa62c03b007e1342950c69d07ce109c95087a8a8d7184c7ba4a13a88e284a9f9d1d10f314a766c18182a473183c94e51e38ef647ec91c4fc78bba) (q (ReplayFast.packedGroup 6 0x25444aa897f0cba263a4a8c9510cb2197c4a9495192fa196c4a85491917222bc3c6544b8a4a15dc8655401877e17041de85bb280147761dd83bf23b9510e1dd83bd0a5601e420d541f8f0a159a7afcf5f1dfe1afc7b054018d5e11f29c0c6af09094dae2b28798a51f15b4a255281870a1e8c934c4ef02e5475e31a81f0a1d3004400e8f4b017143160d7822919c9210624f8840a0ef4074756821f1d2d407610482151dc13f5e1c293809e970eec1df94249e4b15b424484271e4a4f72778c3bf077a45a26d2c3bb077a507a62dc52909a13156095892098a343140b94c458256369261fc14d061930ee0dd81f293030e4414e497b930225ec1e1898a98670c94a744c3183760b62617c73528013096065843508fd3076a8f86830c821ec260ac4a5251d30462bb84d09807188c9b54bff8bf6191c2e54b198a5a1cfc58c4bf78cb61b4a5f7c58d0b26065a5f5d24302ed2f8e3fa88c125912f8629c854721152f7e3fa88c10f492f6e291944323452f4e5e9820b04362f6a5e9cbdf04222fca5e6cbcd043608a46084bcd97be088c5f04bc9891e2a721f1c03f0bce0f8a5cacbe3043630725c8cb91000e2e1452f8bcd172a082c1118bc904062f4a5cacbcd04422e525f4c06101fd2f962c78593178f002400580e09777074c0f74ba3875241743d34b9790e60ea25c2c3a10b22164c1cd8ba2961706ac10085c10045251600780b88ff3021c0fe40d9805203623e6c16723b517ce03587c70ffd0b9e2db868685170b443cb426395220dfc57041b9805201fc06ccb8f0371026e2ab854b1609001e06c8b970ff2025c103829f037608fc19a8235170a098c5dd800704a6316a003cbe31d6a1ffc3e687f7012e16342c98c1504ca2fa40038bcd021a065a003cc1500fe00a40d0858f0b22164c0ef8c0d0ba617cc04d80c1018a02fca348b0b128a0bec34c800717fe0a2c2d5426385ce02345f281e881b32e5c3fc8097037608fc19a8235075a2e14131808d01b12f0e19b91d6976b3fcc75a4bb18e764a0206cc58f0b260b9c0f4810501b1098e1318bb0970b55147a581ea84c72e141288262970b2e146014bb1976a30bc1278c14972316345c84bafaa061e925d6cfcf03d92eae435834524d12ea62b793ec97470da46184b978b1a2f645c8c59303312e3ea48809a971b15ac9f64b89818e05d25c3c36b0ef215bc83b4b8584a609345d882e717d52c2635b86dc960f0da41c08383160d1fe660e8baf0ff206ec5848061170a3d2ca9e81ec970b2ebc62d4b09846e08d42c78593170a020c07080dd00ae040c5e3824117911fe65d78c1d0376163c2c987f9046e08d45c28083161203845c4805704822e1a5c2c58f0b222e147eb8b8d175609045d44b8d848a3bc25c2cbf7048a2ed2584c58f0b262eb2404c0e301b91fe65d78c1d0ff208c45d18b850b1e16442c98fd7172e092c5c8808d17851fe65d78c1d2a8606ec103829f047e021c5c687f9101243a45c78c5117ca2ed4125824f17de30bc6128b090d9630fa584c24b17de163c2c98285018203140ef86dd161130962c8859307420e9c1ce82f718492f962c78593178701340704bbd8b1e16443594baf983a550c5e18baf17c92e360d081b5036206cc80e802d0ba617545c64baf84620a7c5de82070b1e164c126825304a22ebc5dd80dd01c630cc1424baf8b22164c1d08c3b17522ec41d3839d05ee2eba61dc58f0b26037408182e7178d30ce36286bf18752f9660e8be517852fe62e986c30be628540d94be58b1e164c123824d04a62f945d58057010603825fac0e301652ef60d0820710163fcc0da81b10366009c01685cd0ba617642ea8b8d0462091c5fa8bbd17f2116426684c8971b2e346224bc3983a06ec11a824d04a62e5c1738b90975b040406e426384c62fa4173826717592e365c68bc318aa30cc2669514aa8b163c2c886d90d65550e0dd8be2aa831ae4a8f553f8cda172a7a5c58f0b22192c7a5553d8b1e1644325953b8bf61adaa9bc59d078a14dca9b55398ada4fb2a9bc4dd08dd54d63b687690c3642da9eec51127b954ce39d8511223d3d2e30386b69de3092c5f240d9809a036275ac02903610b9e2c78593011a015c070425d85ce3bc4751825d1e290b9e1738f4b048e3ad2173c24304a23b32172c2e709de0b92a98c2d9099a0b5a443c05d00ae11fa330c8870cc120ce0148f808f933fdc1ef803903e50f260128403079201ac41987c8aa5f54bc6d282bb1c9554be15482a71b1954b634e87a4aa570f9c247846eaa531a5c24a8470aa4f142c3d887b30c0e0c040e955258dda0a6242bc0330202215a5b4cb6916c6123c5ba55238bbe17ec3258f990e16172a5afc4a116bd5486245849116c12d7e24a84a716bd2da6244849b16d1547e31f8682aa3b14a42bf87172195546e35283f108f954662be842d0ce2545e1eb845c9f7b034c7de53118b024c42a8ac4170bc200e41f048418a262102a89c5dd0bca1d92a88c519091e1662a87c519248d543628c83c4914f015c453550b89ba13b42cc90a902e554260a6838f031a0622a83c4950d26540c3d084df09d61664a82d36308d9540e45e88bf10924324236950189ba1662886d10d03fd53fe317876aa9fb00e42f0841707bd53ee32285e9045e1a1aa7cc47d01c204328a0c22d007a02e2726c9290c2624526dbc10708bd) (ReplayFast.packedGroup 6 0x1dec58256538916031cac556519f9a073403680cf2c9f0fcc02f564d8916031c0bc93152b15592e3cc87970e1e3e42b24c0790841591e3538480ac8b16d42e38728ac870aec72a564183a60fc43038484ac7f181c0f855fd8b5a57f2a0fc5c50b820efca0f563d8b6616ec31d501783d2405c0f953818b760ef42e083bf27014d0e28a9342ac77020cb1cc04d01ad58de18683050e8e0a6ab1ac3f907694da60229368ac6701a4643486190b62182b18d4f507b558be39a8779070a47023e9c7d301f94bd63ad889d1fce426497a91daac5b01e40f8562b80825762b14c1bb05bd53cea7982d8ac4f020c06b56258b5e16c43c25623823a0a6ab10c74d0e8e3e42b0fd35300e207cab04c6132c114b960a092e4ac3b3c4410d8e66ac37149481b928b1821586632e828101323422b0bd0992449585635f8f2e8127024c10254a98b6252a2b09c06d039a07a2b08c1a7035608d2226c1f327ca582a224c4490a6e11324cac9951645583e1548f1ca4db1c949364ed185523b42b06c4f909f60c2ab05c1f303d218047cc560984f6460ab03c1bb047d581608e82c50531453e28a914e9dc33b8479a86c51e59580e2f386430d0520c601885db078e20c43ff81a106c206dab00c6450d0557fe2ee863b2bfb16dc34155fb8c8a08127b9c78b1ee51bae3758784abf316bc2df8728abe7030c23754e3abc6538aaf3c7732bcd49861c892609c0757cc70155f784661a22afac5af0b7e1c9aaf9cd7f02ae320aaf8c305061a052414d55ef83d656940f955d5abc65752af6c141279957ae17f82fd0a194eae3a587b6a74f1ddc9d393aaabd33b9c79c86c31e65579ea48929289eb13d42b355e58dda569aaf1c5b10b7e1a0a9d3c58b274d578628a851f16d5577e21384890d3a540c3d355dd87de1082a46c427018a5232aedc48929e1516e18b945aabb317a40e455d7810e02d29bec0cb26f9516e39a945aabab179439355d3863a1cdc433881116460ba437b828705b55746752821b1c69573e3bd8798ab9b08dc3bf910cab971cd4aca55c98b1e0fac7e25461893e0f9cac14883864651821dcc3b91105571e2b6859aab8b07dc7525353a6a607caae1c51b0ada1c047e055c18d6e1b8aadfc383285956f60e2823eab77199c2e55353a6a601ea756cead1d8956e61c292ccab6f3b0c10c8f68ab6b082c6f255b3866a0eb2ad8c6a70ef61ec48fd8798ab5f197c04c844aa8cb050ca32530d8a36166c43788670fc64c32ad6c0d1030d56ae3b9942ca7271cdc9c955a987863d5a7e0c49b07863f042cc55a78bda1ca2936d0d30a4e49b2ad2c05103a5568e24d942cab43128ca7854b98b5e52e2809c1a705ad131e38084c69f1b404c7c6559f80aa07c2acec56d2959566e87a94acab33151c0ba559786420c94507559582824882ac9c37723aa4a4aac8c6972b161f04369558f84f21cd434a83771745563625286972b161f0460a558b8d2e4e7aac4c0090016035a918c3250a46413c0ae8061024a0b5c16f82fb0dee48c40f755878a564212ac2c0c106ea417c0bb54bd9042208c43388910eb61b4c39994bc8fd7059c1b587eb2afd560e21380c302e2560698a846ea2ff45fc174557d82821cd4abe95799fce4264abc55218376050c39b88671022548459182e9024a1bdc14382dcaaff059c1b5914ca33715c48cd557d864a148c44e87df0eb60afc619557b8e6a0de41d4914d103e151c45a557986f255de965854723b555d61b691d52a853e961b581410f9a3e9482755738a460c943af4b578c3e18ac8704b2b9c8608447504b2596561bfc37e8b2496572cac3808b569d930cac0dd81e89d5b3ab43aa8ec8aae30ef425b850caadb55b42448ab0aadf028c0548022a33f467c0f9556d890e126c5674d0d9a1a1304667556b835a06a4185556989fe12e414d830aaacf3cec6d784c11e5155961f7805eaac7108420d85e120113c8676183431e41273e25284a10916273aab0c4af0ae22172aafc91f1242008aaaec90d1216008a3acc75909be1d82aadd0992a85556639a86932aaf1e9c897939ea74f059c9d3555585be0b5c376829caaa71964309849d084e0f9c94b55518aea0f0c8b354618a4604aca30554f89ee168aaa6c5a309ee13ec23f954b8ac6060aa2fc57128bd54860a187370a461d3c43387e31022468c0af82ed0c1e01840e581ed03e206ec19e50818a26420296ac52325a94116291904488f3153c23c52b1828a4ac2837c5dd20dd475e19d91d698770cd461d4b6996be2da298cc4952a41489639d9224a4eb15ac93a4a37a8e228da8d1c52323454afe29192be87d314a498c43b987720fa2a93c05b2a4d3ef621a8fbca283021c8a04a2f8a4628baaa4c08d03f94d2e296918aa65f05349a548558a2e4cba0dac59110a906860d081b4aa8f04ac28e856b098e213c7f391daaa8b1bc42df85b90d621bcc3dc4c118a4a3042a5fc191297d520616a9480899f149c26755438ef20db49654c6d98da41d2a9ec69329ca1e92a6ac48309020fcca6a552b8b2e129c43888910dad541e3a4874521c242b43da4fc5896a3f1242fc48f07ce11b2273cfe70b161ddc841816709ce217a95bc56708f3023c23c4fa3884e3e8a7e4c4270aea3f226f4c2df05ae1bb4393498f80d24ada4bfc4272a5525563bc9506874737a41d183a51bcd254e38c879492a3))) (q (q (ReplayFast.packedGroup 6 0x214c023832502de1694703832b072d16962d284f9225928b609284da94330cac4154047943227ac50c8a2d02820c9463f957f1f26081c14f83250702038c0b78079037634cc1cb80469a670c949984c7f86a229fa023cdff1b9231fc01381b10ffe1f1c0358049008e375c69981dd105638245fc8e0a943349b45168a1906a22772b8ac3210a360dc4b5a82ab2d652866429971510d63f9c0b3836b02ea02f450c5565839a5592b8ac51b1456166c4f4856d0e4a5c4e86889e4a4db49b4516571190de5672b87d4f5201149b60a0926d06a23e941a9908300c2296c7f396bb10d6567453c559785ee1eca936c3250282214c1b58fa506a6420c87180611fce0494435900f2b3a28ac56096bb14cd49762bf925ca2bf1c948af4a338afe49b2516cab513c628b4519959702822adcb8794ad0a764532b87cab710ee209cb84570d86a229da519ca3313c55c261ba90b49467214c0a08a33145621ac7f39082946755e40a08353210629847f38ab3157a21ac392857f0ef656743cd8681155d28b6b848ab5145621ac7f3856b10a65c2c0b3836b27da05d4519877b1152031c516570b945621ac7f390beae132ad4b848ab2a2f71dec8bd570990a615fc4f1957906a62af4b2a8a60ae0f19e411f5705871a05d2b81c3e7090e102ab80c5e70bca432a429c85314462782b7cc35914e95bde01d813490a7214c5118aaaa3eb21343fa817090a75bdca5b8a23153e288cb7c8aa30dfa5bdc8fa8aa726a2214c24e8a9cadf31a34b7b485390a62a72a5dc523063a1cdca5d56f7adee5be2b7fc5512d1d5bf628384f92df718dcb2455518fda42c28fad6f72df252dcb7b96f9144647d4556914b26a2386c54f8551153a121c4548aa0a3eb5bdcb7c868d144647d41888323153e148c2ba8aa314ea1bf48cf838d153a43ec1e1884f098547d651196f72df21cd43468a9f0a4605042c5857515461bf4aa891f515395be65118aa4869b0d346fe56f794462aac29193c52d5d5bd639b911896f30df4b764b6d8b6e1a125b2cb65094e123c5bc4b6596da12545b256f390ce1d5a812d29320fa4092b78c5c30d093e9e0a08fa702e15bbe1e5845ea33f01e431b919f29151c4e38992f8addb15bc84556eb86520ed2368c8910da15ba62b796e7a78a52b2b72c6fd2d3d5b8e28f9550adc3184c4f156df97622a62b6ecadf15760f0c56456d9849a1e9ab4dd4752595548628d962e94475b641b583552d420e84b4d8a230fde0d4ca90537ba6f6117ab6cd6d9064a5b6e1aa89f0adb34cc4b50523186560dac0a087cd0fde219c3f192308e0f376c1258d368c2f1c1c44b861694470dac0b38a22aa4327c454c952114dd288e8ed853314455b5e1b596d587363832b69cfe901f95b4628d96af10ee209cb2dc86b101a3f9cb2d56cf84ee03f2b66c4a901fd5b2e1b583971c195b2609293e0ad73146c18d8371028a5ae27ebc1671fad5b1e0dd89da8f831a5c3e056c59f0610da8fac52b23e95b0e55984871599015e02b80d6a98b531405956c19fa61a9c2a7855108fa141c3d8537f890e4dfaabcc51b06f21cd40a0957917c25afe43596b11f41453e28d96aea04b15cc8a7406f8796149c812806f08355af619284daad7702b4089554f8af2553c94456b984f22e5a1ebc3d728955ace39b814505d2204c86487f32d655ade0418112ad6b599c44e88a51fce4324b59c5332d6314ec2cd56af8ade166ab56c5432a0b0f9c2479504ad5715bca2bc51b28ad5aa641088670eb11f0636a87c108e545361ba82792299450e0959142ad4f0d54542503d89a240f4869565b8e6e0c6cb2d56a586ea05d23b0c6130a3e219c3b084eb22355a8e2458ad4ad430d541a88a84ad3f1274429569d86360c841928a0aad370c6c1928a22acb70dc40a2965aa4fb122493e569987865a62429c5710786184c42956998a2a15c426156978e9a482a924c0c3084e4922aebc22d2bad5a562f383da90a7147c42956938db21e4ab48c77b2d1f0e5c3d9568d87d6558ab45c6f71fa95a2639187110b951fae30987eaad0f41cc31d51498a2a4522b40c735070a1de4b1792cb1176219c15a8756a0bf059c1b5905f02e9468611b82350ca64682924c177262a5a02429c4c310a63efc41d889f24913f567ea875aad0b0de4949559384ee564ab41c6fd2bcd5a06246846ea753127c21393a8a97b52f41d4567f8c26468a179c2f30a1940de2929036acfb305c1118c52acf713ac91b56798a560fac20d5585864a0504ac25025877a4092b3bc49f01fd592e13883a8a66720fc457933296430c8c18e8b20a74b129413d9590a3eb12bc29191f50eb60f949d2543da3a2592a9a7c3eb0a5650f4ac351f58a461d6c44f88a51f7e1f9c26191f502c11d8643388390ec24d3c204567590420ea297ac3250a461cd41bc92f483df183c0f74fd38d4e3f4c2d05673a76a1ec2ac1c58b2b0559c685687b0acdf1d2c3d85583884e030c246958302e2138cb36c85d0fd959ae31b86deacd3073c18556678e6e0c6c3ad56658bba18eab09c32b0376584ab31c4272ac159860928c32acbf0b7c2f28de8aca35944011565d871a4a4ab2dc17705da092c1d4558584ee5612abbc7210cfa1e6a87dcfe7213255da861c1412186487c15490faacb31cdc291881f1042203443387e305d22c8c157815cacaf184c24e86d4acab) (ReplayFast.packedGroup 6 0x50fca2883c4ab333f9cacc977a8a77030c24b978b078a14ec29b84dd02ea4c54af94057811a015a8fac4e123e956660609598af2314ec2ce51f5818647d423853578186125cbc5859d06ca21ac3dc8fe710861a3c9ab578f8c4e1daaa28c4e109be5142274c17502ee151c274578d89525432bc5c4970b3a5d5c43557898c425e1e1f68418ae57031cb955785825649d2458c069196d01964358065108622c287bd0f707895e0e31a876c916b22d440f578190d649a67f390990f4a1e9c2a39268aeff0ccc3b5577d80f607c2bbdd0991fce0e3427493e6aef31d043b6577790d61672bbacc0303e55dce310876caee30efc1dd8464aedf18d40f95115a22a05826aaccc501e23552a9ec7a709d654f2b8ac0c72e295db686496aea55f54b445f80c7255d5d863ef87e31fce21bcbb0576ba6c611babb4c3f108fd045634e849702295d9e1c6869517c21e94bb2c8bf2ec743243f99761a95a14ec8ed51658a3a05041c5873b22ca2f8429d8fa0aebf14a486a538ba71622fabaec5eb08b95d6e1c6952caeb3005c00e83bd01ae11fababc8431fce030c93dc17702ea13b493d5755828205dab3dc51d2d5d2c8619b83ae898f146c2634a1d891259ea506cb21141a0c5c50e56bf9fce4c7a6ffc51b1bfd28461908325142143ee5f081410a361cd487d96beaea70cac8cf57519e521014799574f8c525d3aaebc03d2bad5c561ba817687fb5c541fe56b9865607ca1fed6b907f94aa62b692a9263d5d3e30e85caa29b05048a64b39864a48fa599cb33092a2ce2ba6c43101295d2e33c974988c610bc049823aa7f712dc9fd557f82820c94abf57458d4e5cfab68c67908c55ad625696b3ae8a22fa9fcd3f905ad2fa625683c49373025c5f4487390e626e42568b4cacb7181435850138c261b3a4dec5b30b8a1cb2439c4a9094e26f230bc1ad202517d6340879a8a671c049c943fd8a365ad418d83712d661b9c0a288732da21cdc2c5965b0b3628ac1e2853b0a6a14cc3f7886710b61d7c1fe85cf0bea185a263c56b098d5d1e0a08c32ae8b43241e2574386461cd428d856f22ad5d0631b8418ae7f10b4240515b8b1e456a1ecc3d909a14916254806924895b26a6782cd21a13d3ea6790d1024a3d3a91fc51b0c265b2c253886f2d9248fab9cc78b1ed14d5eb9c9356ae7b09ec60a5357892e4d5ab9dc0c32e7544460349110a59f10b4b9884630d1e4b3ab9dd3572e7313b423957378182263ab9ac2810dad5cce1c096eca63f059c98f5731885a4e32b97c06901f95cb62b6888880cb1fc47f3884910d60194237426d82ea09b440287f0ae571ec43d9868f06ca5c8c0ba853b0a8a16649b18470ae4b125c2b6859910d63f9c4219724ae5314ec2cc57278e960e443db5725884e4d860619360ae471fc47f3884910d60452b90c42d22d14c7e060931e836b10b40da571f87e2120ab8ec1672a8d45560959154ae3705048cdc32323355c66309952aae2f0fc428656f59f3e05e2aefc56d2bbd5b5e86d90acadab183c36751c38d262a828bdc77b22f6470c3d853c78d024f160569606a5fb003c00f8132a00720ac0f848538ef622a23bacf830171011e80194b7008e2a943ba900313c2214c9e38aa2a16701e4b5d485390a6011c5538523028224444878bc9153a42ccb654bc98b0201e486883cb0e1e107431292fd27c91dd64299003008e27840a0877524462ab23bad285154a24444878775270a386c55086371791497637b925ca1a7434c26b85271fed400e8018047153e278455293c52b39541ea8387b2a61b15ac0958701261959962f39008ac2715b4925526d9bca08647105003a50a214a7ccd62f1c0d21d62ea81b28fd741ccb328f990f250e9603081f0808f011cb6b87ea808f0e9480180470a3e1fac188831b064a277c4f688dd11b627cc30995430e6a22ec45f887510ce432405e87570dee5b2c4f5835313b65b1cb0982df05b20a34ab7810900e61a3409a47eb874a400c023851f0fd627b4309926c8fd70504b6a922315dd0e968018047074a1facb6bc321064a27723f5c7eb27395b560b3914c8fd709e43f5539d86a22a02428c70110a14cc641290c92a1948c618d832513bd1fae91887eb13d948c60a0957e874b214c8018047074a0c9482c89ec874b0e94998923113da277c9ac8737273948c61b592310c265b548d1889d1fce1f32b6ac3f715261a34a5b96311c22494654883c3151948c63bd8ae3152a15ec92843a5874a0dac91889ed2dea277a918c51f1f4a1f343f78fe710ce21ac1e284a7080e468c54a43a58656379c1d2827913d90e961958de70a3e0e941d183530f9a48c47f381bb10d629acb65c4a70789400eb179002ad3713dc23f562f874e37d26ffc89d1bfe2292aadd55b10d548d60f8923503d143069fa89dea007400c0b796d6a007400c0b796caa007214c6fa8e070ef6164494280470e9e1d2c45487b10f661a8c17b82f91bb643045eb83f70a6214341fa900300da0442860c57f2caa3a04860539da73a446a8ecc61323b14e669cc8824a7371cd48e0875f0a724e6a8e0c73523814d762c080ad0d02481a936d62f13e53e4e97c935c9c13146c40f88251bff4264864969a9baf1cd48314dc9835a06a41874d339456299a63fd07f0da9011e02388530af631fc7e889e298ff011c429857b1fa25c341ba816f2daa)) (q (ReplayFast.packedGroup 6 0x4c059415b8af2117a0acc191237d0556969812502b2056c3aa8154b0a315fc2b3584f81825c12c1fc717307d577e1bb95dead9b01a4b66584d863e5bbe09584daaaf70504192957aaddb192421b56758fc659d2b39c72b1e75533e0b396eca5930cdc297873f23161db438e870d0c5a59ca760c5e10ec92ebe2b68489175d01be75c85630aa6533cb77811b2f5e029403791629d73158c2a983cf0156117a745c383259135d629784209adb0b248634305835a06a41824d6b9d82095c7454c7198e235b2639cd751ad610146394d678e6a1e9a638cc71080a359a649ceb9080a324ac25ce8d04ca35c2c10c69530425c22c24c5dd0d05611e2be83cb08b94d0e380832326853b4e7f886451da5611638c9334b087021405956c589720a6a3e0c0c50f81517639b814506fa147c061816710f205e213ec27d11a9023e04780da9dd7335c0728c7c96db3bac77786bb1dd92d76b62856696ab16b45b649d393a651744d44b25964a2d745aa87031651596e2868fc32cb5517637e945cb08312ac3098efeb07f14a42bf85fcb07b0344a84583b816e16047c14f739ee63ddab21c00d053936366c682bf2c85392e15e8e4a85570aac5e854398cde50e2c1cc6a1271950261f3849301865022c1bc55b23f14bb634e80c525da1e823cec77b0af65ee43cc879d0e2247ecb3858359086426491b84eb0f4160ce1988743061160c628e911eb05f0e3487d582d89421672c15c72f0ed560a618e911aa9470f9ca51580d8a5a0cdc2bd89530e3260342fe51e18a361cd48f050898ee642225d7c69d084e2ebac13d61710d5609633b8952a57b146c95e44e38fda1fc442e884909c611d2c11c3390376300c0f55821a4d2207ac0fc6f72f71607618d90b4b03709e4a3e558f864a563ac0cd0710f024dbac0bc1f504714a9628d92a52a85605634a92688bfb1e5c3b387690bfa4742c09c143063a0572baed05d235d46b68d6928110d54c2633a857b0f321e5498485612eb9604633885cab01f15dc887961ab01b1c74c05c5dd0ecd60260e3867f0472601e05380af0045601639f87b6b00717841f04e4f840e07f26d4c67908c1362e6c582bb057a0a9c6d44d8b9b160aa415f8e4e9b17362c1558d9099cb37d469b80e719b53376672822b04323372c00c5d9058200b40db487f90fe215c20d57ff829a1ee4bfec565031537ee18c8dfaa257148489557fb87261fa2bfcc65904f25642ac0c169030541e683c864eaa1704ac83c8854869b031c1ba81752a165602156c34d1c190a8e15182b7055a3c72151cdaf054636aa3b1c7631b260aa4728476385760a9c6d547298bbe1d8c39457f788661212bfac0150032036abf9c6c30d923de2aacc48b2ab15fc608d816cafdf15ac2b68ac0afdb0d6453e57eb8d6a1b82bf4c72d0f29257e1ac895eafcf24341be88f8afcb08dc3cd877f04093aa628d8ea8ad571bfc39b96aaafc71bfcb5557e1831e3f42befc4a301325ec48cbd19701f55f7628d86130b2e41843ab57db80aa0ed2beccf0d0eaa3c62bebd7d71e1a1b0478257d78d8a1b0c7b257d58ef21284adf57d38dda0a5abe8c277238d5f3e0468204af77013403d800b01b53b5ebdd8ed6af9b1384276840caf97127c65b57c9831e4d420aac52109da05542064e558e4a46d25e8cbd11c9e0ac478d4bd185420a9c72a4bcf979e2f442b3555baab65f12be3c4ef11695f1628d83c4a5ef210c84c92f6af871bf497a57c18a460c943ad5151871e454258ec3910e9614a458e57bf8d4e4dc250ed09910861a7450e87a0af7b11f424083f301ad5eee10d8229044e34229d6d04b27595ee63bd90bcaf6f0e84b4e8a20af6b1cec17657b38c9a07faaf9cfb7017a0a0caf957b18ada128c2ce446d9116225442190c90b3a0f1429b84dd08d94e3e2bf938eaf5f046c09957ad86ee498a4c7c4ab131d5cbe254972ea16b0dbc85a537389464dcca1957ab80aa0cf23dcc74b0f714bde239847109d64bdabd4c74b040a19343d8554d81a255340c7854f0aa611fcbc8c50903052e8e34e837704ee2e8ab9dc24d075147d624b973b10d65e448fa57a782ee05d427684ef0a8a151c23a912f0f515e9611795d8af470a5414b80150b72074ab79c33b07692d660718873169612ac5ac4d8d9b5a0af46c650318c8a40c27d2c36b02ce146c7d291db2afe3f9c07b9240a7f34fe416d55e78ade146c39a9293285a579c45d86c72de55a960b396a489d30de4274462d8c5a188487051ad82ce1de48d683c489d342647f384e8ae5305dc0ba84e12e515cee4218fe72e755c8e3f897231092137423951f58b3a0f1429b91f4aeaf15bc2ce5603892e14eebab886b0a75441638d85292209490e92187ccabc30fe419e558b8916562aaa6c18f2a9911e62b18478a0df14bc83750fd8a2243f2a2fc51b2bc1408622796028c9f144ca2f40938c9e024a80fc2fb203e408410251578a3a455a8e9c31d23a544d600f9134a4ff050c93f55238356548a828c31d20a121e62498878a543121c950414b828e052a9e0c74b27815e8645b90d0af3f15bc434579d8d1e1ea2bcdc71721a15e562949794883f18e420f579985961bb4397579790d656661c69598af2b1c5c834579381ba35c2940c16721323f9c3bc9280af030e3434a9780af170de43499268aef70c441d455f381f6025c9675451895a) (ReplayFast.packedGroup 6 0x637e2968764b1bb0f9c1e18fc8af3317b4bcc54db9efe08d2630c0e718c120be04194db105d636e0a1831d29d243d43ec58d98ef24b2c84d87d8b19f0d9495e52c5a58a0eeca8e58c3ad5e137c9484c4398862172962c529258962861b29272afb7147493955298dee515aa80c6790dc1507619b83b49fbb07a4a0e81f29403074c7ee447394e228042d298a114be29a41c18695236e22f445f884921925f6c52e9509307a02f453284952a5211cc29b9500afb7276c40a97dab14328042d28a6f14d246dc45f90c93142276ac52c35114b5628628e94ed1456563cb658a6314ce29b4bcd8a60ad270c6485a4a01940229bc535867511fa24042c087990cea16042b0877d08ba1b9437085e117fd43fe1bf8814975f18d43724a018b4a29bc5008a6914da29ac5388a633142296c38c89db0a3a2ebc53280d121fe13ec284850b090611fc3b2854f0ac25a4a87fc1830aa643fac50ca7113b614745d78a65314229741bf98a114ba205639d8815235d6286c1e989d86a2297a5d7d5db10d628763bc8a1c940316945008a6914ba29c4531851b029a1cd42b6877907062ebca168a650936034453081830ac6435a500c5a514d229ac5388a630ada146c39b877906fe50b424d92b514c116965378a0123961692b3ac8bd10924dfa428c613238116965378a0110a205bc2bd85a514be62848a545a58b4a266a8bec9db22a7050cb3a45a5a21229b44ed831b0286454c53591c50b4a2984538837304ee45f28a9d10914da276c2bd8ca522662982428c85114b9280653791531402064c2bd989cad2303746ae4a0193b629bc2bd85a10a5a29b450098cf14e12806537857b10a228028bec3a922fa44aab3ac0690a420c64a9ed67502c145ce14183732a7a45ca500ca010b41454e9428a6e95ef0cd41da4a0189f25a42428ca6f314a29c490a98c314021dec823857b24aa16349fd915311fa276c533879d10a1280653592150ef6411c52f874f0af609e450083f70c263c343f5c77b0fd5280652f913315ee55fc50058d7a3fa29c2c6ac52d236553961f384910d265394973589da2964954c4e58d3863e0c9458b507980d241e2c32c71130c963467cf984eb19b4c7c52058a593b629bcc5298cd319f572c52058cdb18629bac65c6b31e2d632653698c714d56296c648a5f03220e3c3469151314a04dc1c18db0b1934a140c7899b04ee61dcc6158c78a5a63163a1863506661db2c61d10914d9606e1bb981a9c2f1acc70b58c18af606448a55747824a5d1ac5fc00b039162f61c8874b066218b43d94815902a42aa92fc1430e6e468c92f92bea157050c14490aab17728acc5cd6bf10d542469349090a26f051489b97b4b16f050c28e83c510d621bc40687e305d20aa46fd52f386e64bcc18c9172af0714b4bc1553da132210c34984992a794f369a88a60a1bb00ec86e813497471cd45d14879831e4a0a42dc73b07124a822a0c87910b615049e658b58a82216a83cc31f20f162760ca94038742027a9ffc52d226618cc84e85770ece141c9ff510b8a42442a9d5c39527554ce642c884f2d313fa6061849307ce050499c912a82f305040608fe902f1496ea01947e9fa71484034925a8b4b15ec7e98a65238a29844cd849313b60c9403485a523fa29740a1989c8b4b276c4cd83a1032a29042d280c306ca3ea2c59c1a9034e07aa9ffc4191aea17ac9ff5527aa4e4eb680393acac37008400881332c35527625d949ca86b1604a1a58b18e82186c3b653df8e821cf437293df0dc562662bf84b52a3a1c5c269876720a60eec2f0804325fa14143a0873d2f5e172c8e89898b15f1df480a94a8a63b00d498e4fe99fd2263a908c57f0a521c5c90853738ada4dcac56c69f0ca162ae00b802102a255c2c54c3910619629e294876ca32701a41f380c5092603f48c984728c5b1cfc297862d0ed941e60959078a1870e2c39d90c2b14b626c52d52c5aa3a1c5c2bf94f52589590e0c481870a1615946dd53fb803a00840b693faa01f1c942bf900f09ae434c9d9964305b9628e1d587e8898f04ac26358a1832229027d3c1671f4d627e0c6932eb09b145cc2650c382ce430a3e9c0690fa644aa428ca5f14b60d944288a71072a2902c4ec069225609dc06287d2b13704ac53358999ffe1e4ac4bc3f907561a32c4ac5dd0db21a12c49d7bd01b9624623f86b6a05f00fc817588f8bc24cfa811c1f7311d00be0179022b11f088c6ee588d80f6622e00980b0b11300e49d958878b7e1cbac42ce1f0eaa381ac41ccdb1bea08346f25881840e02da08bc1170dce0abc233587f864a0ea2be6c069064a12ac30983a9104220e43f197cd225559660a19658a3a7050c8e9584d86d6059cc26526986f249a288bd84f1f3e445ac3ec52b140a4e3293dc8450fda49eac3dc52f0e860ccc9e943c78bb60f1c9dd81a0b0f30f9c94d5877864a55d2c3ad32f0aca4c82c39cd830a1961c61f3849308e54a6e34e929ab0df1a74c36c7790f4956be21395aeb0d709dc18d98699c120ea2c33c4a904ee0c6c998d3310751480e28a86fd0e6a480a5f3cc0117fa0b8c5f358658efa4be2c31c199008d5086a1087d8b0c31dec894585f8ef64052951c6fd254561760c98fb2b0b715dc292871f28963b04916585983261a32c2bc18d076961560c683aca31714a438f83372315614e019807b25a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd495048c398225204a2548158b2a0662287c3952ffd13661dd83bd0a565d0220fc3bb00220efc00e85791f5e484c292937b08ba19e405840e1923a00442e0801d002e205407080e309b21cfc287893d092e230c47389710ade081406d80c5111224fc20f88e330f60e5403d8c6891c7239c90e88770fae107c07e827b12de16ec00b896503a6238a20fc069083e14bc4b448e38c6a239c0a1921d10de1f8c28e80e30022005c9608f8512b60c44b81977c883f0eec1de806100d2107c4b448c381c2136449e891d092e17042e28021003a0814953829d1e41226e297833b27a5143e26c873f0b2203844618815123a485c9b883650d1e143c4b688ef242a226c4b389493156050c0b3852f281225da287c4d926e21cfc2c880e101c6205448e80110b76005c28788e3242a226c8de81d3315614bc474c07b23ad238e24b93710d1e239c7c3948d10d5143e488891d092e1dec39f8591242a226cc55850f11c65cac4a148e38ef616442c093fa89b323a447a8d4d066e136448e80e1127a125c1dd893b11e623aca8e89530e32502c34088ed0ca61d9c47888e30ad6646c307887111225cd249dc8e911ea353419b84d9123a038449e8497127214741e2886b10e24a04448895f129a24ec4a987192816194c3b3894b0c1e5cd24afc935066e0eeca8e930531e524ee4a6894312762556340895291d324f449c856f27da23e446e893d0ade24740708939092e0044010801d002e47ccaae80e1127235340718011002e63ac1c7852f00f6245403493f089b324f448e80e1092e15b440a84d911ce48744358a1d1271136649e891d127215b42138955125223d419b934901c2038c47a891d127a004400b86f70e3e136403d88e9092e32dc034891491d315b447688e911bf14447e044d991ea247446180e1127224f4a0584d90b8216ec3198b0889b30cdc21c87790b8216cc3458007076a0ebc1b284d926921bdc38f8d5911be25344af98310e665c0a6acc4b702f6160ca0f495f8ada237c4a389410a3a3f024acc71f21a124f6461892491eb247440a88c301c224e447a899112be125c01085c505364fb48f9835912b624f4c7c895891eb230c4928939126a237448e80e1118626441dd951d11ea242424b921d10d6426462a97851ab213bc7454d598dee487443787e30a3a0eec885911502ba24540308311245d31460b395ec81c3038449c8d4d118624740088021003a005c4638d631abe23744928d591242242419b8e0b2aba050c6ec896b11f25f9c6284e0b9a9a358c48483371186237448e88c7124a35644c898f11c0b222447c4d5f802200846af918b026537e62dd801703a537661c998549ac723746a6829f0042171414d80110266357c6ec8c551ac5376639f85c50b660cc41c8921531ee0c226b1c0210b8a0a7c14d8011003a005caae82891b55357e39f8591077614a426885510f6636ec1c898aa9ab3123c24a89151b4a24a26a6c8151221038640a80e11221352643595da81c3231c3cf85bb0b821adc00e8205123a1a741c180171bb203846fc8e051ac635346ac83430482357c17d8d489c0b170400e82051d9e095c1228eef1cf60bec1a18ed89bf3170400e82050b76005c0e9839f1ac63a1412b8eb29bb31a741c1818d1bb20e3c7054dd9831a1a742e280210b76005c14e81d306763f5c7028df905c6376266ed0c519b92f465e88e4b056a2f428f9d38b235d3f5e0088021003a005caae44d98ada109c24b858702ce030c93d972509b221724c8c9250ade643a4b5c16711f123d60088021003a005caaf48c391862054488928311b3064447c48c3902a2474c8e896b122241d42bd83bb2a3a1e1c0b7858d03264fec3b8877b1186646421381670b0e15c4ab095830fda4d0446c48c3884e059c2c388ed118623d4ab087ed1fad25ae4b588dd323e16344c8816f0a5a47ccaa84991803a00840b7816d02ce12dc4c8941f0ad2560c463591f83264a0aaa8c52d0b1a1cfc93098aa92d725c42c38167084e239caa887772ac264244b555838282560ac8ed90d123126463bc8777132161be1b6986e902b205446e591baa224f7447484951b4a23c2c87c56b32315c0e19c909c90770044010801d002e5574aaf88c7123224540a183190a2e44ac03483c30fca20ecb814815b21e205448e590d8a5a3eba9d1c143274646bac37c7790d261e9240ac81506a20044010801d002e24e4484959517621cccaae832d06aa0d44484893532321c64c88852d0ed120560088021003a005c1aa88f9126a646449c836d30de22fcc89852d20ea63ac0c7955d118e0c6440a917306a62424c868928b2330eec0088021003a005caaf951d1269644685f8fe710d66442c8bc167081d64561ca9216b2274324c88ca2b1249643e1aa893526e246f41a8835312126436c128900b2170d5449a5909877600440108c112896641e38f8132b20b14a43a19570b2071e2c22259018af663eac7fd1ff14554a8e28d92a2b1fb52fcc7dc77b27f5508639a9420b1f30e3c0a69832b1ef1cbc83358f587260ec2c79c0210b8a0a7419b80110e3204d416d58f1831a63be1c783acb1db0634a0e58eb8e8663a62c9814d2ae1639e2ae85570a19639605580750225465e8cb8598a6d7154c9b558e386464c4a883c57f220e432c1dd85cab1c315fc8654fd382823f4aaddc6732b75) (q (ReplayFast.packedGroup 6 0x256e063869d071a5c8cbd34947a1525d5a48ec0c72e09056e1dd8011004214a42be90cb320e15f462d415987760efc0ad415387125f6a070c193296d036e070893102a6038448e80db02b2146c4948495128e24d42b7859910d621bc84c886712860d6c1ac8939120224242c8895b0e9624d428d856f0b320d64484886f10ce0d6c480895b065200442e280210b66257c39381352c51257e28d89350ade1664437886706b624041ac890912b6237419489350ade16540dd96eb12be0634702495f80220ef40cb814d1f8a58f49a9495b80221714010801d002e557419a81bb29e61bdc59188dc928f12544a3886b2f89251e0088021003a005c7f39099128624e4bfd921511f24d64aae48eb8b2223aa4a1c7792615056649280db1252036c0a980e1123a0044010801d002e056446e955f129624d43bb8947297e1a344b588f91286064c48c88c70aea560a4a3c5770a4a163425b8021003a507c0b681910b45056625e85c501c216cc0ac87870e4e1bf406d891d0f0e17042d9894312321a0c879415981b6054c0708159123912fe2bd858d31f9056600884bd004204d425f858d11ba24d42bd89431232251c295944302b2231c4b588f927f61dc4ac14947877658f448a8e4d2329250e909963d122a39342488f64897f0eec2b88919242658f47268dbd097e3d6226cc0ad0d09036e26c80db1249250619483ae91d75fecc7d413d8a4e097a06dc3bb077e036c2b4856d0ade246409e893481b724740a988eb118e237424b921d10d63f9c62888f90b82007400b80c5040a036c4a088ed127125061c98d511aca23c61218d5c91d723741dd88eb29162452475c8eb1272123c44488f92ff60e4cc2a893506b20152475c48f07ce1cd43bc88eb0d3a14dc99e48d98ef256fa26cc15301c224742e285b311e213640c99351296e486c942868d0aa616a439384fb1232064c46c894712ea2624a5f90a5030a1ddc4c5945906ca4a8246cc9150776121c1e18f550dfa24d226cc8dd09b2004400b807b083e23c40a9894111b2004400b807b0776008400e868d122a557c46383c300d232024a0c94312e623440c8963291e3054c48e88f10326136420f88dd123205040b3891528c2231a478c68d2c6a054a3a8c32927b5172614183a882a7257c0a98911123a1d444a0896511e200442e280210b9200742dd85b3002e557439b831b12b6248446e835520a224d448c91070ada1224a94495b8b2a12f44ad49658a56149c4adc0110042007400b88dd2abe55741aa99130e6e24d445297c10dee0d4ca578900928323c44a085270b2a0044010801d002e2374aaf856b32224a9447c893923fa642a4a0c59511ba0c944a0874b31d2066447c8fa5008e231a4a0c51b07760ef449c836d23da4e6a478c925238a642a3a8c8dd0022008448e891112be23c400e8017125212544a0955d0a360f14aad886b12723f9c85f88f906aa24d43bd87509283146c39b831b06ce23740a183c5316e21ac4378909101a219c3f182ed23464afc1a981cb0c1e0184480893f837607b2478c15311e2510c49248f192be244448e88f1127e14540088021003a005c4928929118e0a0c24c8355126a15ec46e83252afe55d447c89390ef65ee482387990dee55743298367297924fe478891107762484492944b06a20d544848725126923c60a9891111e22484293990b04bf0eec00880210afe097c26848f192be244448e80110042007400b856b1252231c24a8283254a167449c8877104e0d5449a877b11e25574479c31b238d23c63a5891d0ad64d5c47c8751a37a4c8212fc93f2195054e07089311222097c479895b02a6249449488dd0afe0c9491f891482a723cc12f89651306257ca2f80e12c7a24742c383bb128225e44c6898712fa0f9c25793dd0ad64a641e18fc110d621bc7a8875110722164205815311e12506479825f12ca24444af891d12ce1a5c07089832c7a250430991bd1ec125a6a76936326fd25064c1897712ea25cc9ee886b108624749cf85c1003a16ec00b82050d620da4b298d6b1e8a25041ca81d292cf260c48e83bb0b8216ec3568f6d1eae1a4c4bd496592422454488825f12b6257c4b2856b125216041dd83bf0c26117432982792a552596479892492bf0384498495b926a0d5448848f381c2097c488891d11e6642c498858d2c7a161c0088021003a005c2bd877b27f6411c48a8e4d11ba55741f38c49129b050ca5d494b877600440108c11289624fe392813291e7097c49480e11262170412f85bb0d5a0384b1e891d11e624e249dc83f088d23ce349946b122920ee18c912a84bf2444070891d04be245449f8931083e246441d88f3127120ee20f858d321615ec3bd93fb208e237449d883a92930eec92a8f570786248249fc9493216163449f4949926224e4aa188bf0fe60d5449a91cb11f24d0446e493fa396640249ec18f296d24ee1dd944b0e4a586a479c77906da238a12fc25f12290d361b58b8884bf2494479891d12220384498856d084e123c12f896b069a23e212fc5192bb621ac84c95431272210c9bf868f12fe02f42e0801d0b76005c287820504bd23d60618d7091e724441aa89191e9624d2477c0ad1b5111be243842707ce4dda12fc1d3090e109c1f3937f04be11ba476c73511d71de428d95be84bf0994129825f1cdd239e0c7868c91c7) (ReplayFast.packedGroup 6 0x1bf479d4c458ef61cac1a78869150629f462286fd00aa3cea622c34f0dfa242448283910e9615bc3c087830ee20c44af881cf21c20d6c52d81bf2572194c8a78fbb0f1921a61ac834fa9fe1dec5558c45065e31143a5834f0f0257c43bd8933126a53fc55585610aa25c9c30393c11b1a17ac2f2845d0ef621a46c6872b0aa21e04a7f8aab069e31143a5952913e22bc419195a7126624d4af897270c0e4f042ef8dad2c4640f42938abb29ca2b9c564849b1e561a3c3098aed0d4e259c56a4dad861213ec0a4903d267604ca6c6c77b10d22bc4622874b069e27c4a9485511b1a0c2427d814929ba04dc58e8ade9b1b1dec4998c45126a53fc555874b069e1e04af897270c0e4f04a9489f110d22bc419185512c462c7456f84d70bde363258ec32302561c046d64869988a1d2c1a7877b13e224cc49a94ff155654a43c0980506622c74c5e8b192be22b7c55d8ae70c0e4f0443486f7277921a62b5812b0ef6159487e8fbf10da419c52b989f10d226c2833c12b21fa4f0c4274ed9866253bc8344da789f653bc8334c45869e1dec4f894ff155654a43c0829715320a246228ed9026e2b7c0958da69db3601439f877b126624d42c8833b116d37de0628ad4988b1deca948781052e2a641448c4513e22bc476c8ae71f16295c1a794ff155637dc4d8952b0a4e531c55d552b8ef61e0414b8a992a520a244f88af1188a1cdc0a18551207a0494a9587df101a0dec8554c4593e22a6418a81372bc2311456f5565a3a621ba6fbc18d06f637da76cc77b153253fc5559529297e20667c58a56869f1dec3b8952913e20d943d6878129fe2aac1c8829715320e4c52b816705120c548ed87ed0fde2064408834f05ca09641208ed89e3b0c5c78e555d8bc2177c8655551829a0cbc18448b78aca154429490530eda17ec45b552b864653a2a94c77b1509540e1c08178a9ff1decb5054ef8bbe1db2a72c5252079533697e8762a97b08d466f8a6e9f8f17a47e354bb8bd217946c8548d804a045a983c4bb2d89313e2169307240d30f69d6830c987330e435f86cb187930e662786c5187151ae19c94fea8cb0d54537546185c62a52a2fc55b096a15342319368896f06ac25c84b70c8a17a42e55459840e3a02a0fc0130d692fc61258bf0a81712d427e84f32cca5a5401c8420a81305fc0cc54018d7257da9f8c4fd09e610829ecc15713b94ee601c9664a74b18fc3584ea1896a12ecb7b44f589e613d2684c57d08c533c6684822b043233c2684cd09042e3a828a2c5ad0b5e1aba5b1c4a9095a2d8a840c017003a035a5b0c513228927160348613025642024e0c9c1094a12844e249c1938212b45b04fa780d23e9a9cdc5070f5e11f29c5c49f2b514e062a7847c88870f0c53b4441888634647ab84411eb511de2c784fd08ee159a221c4431ed210fc6934443887a110c68f537f811a035a9bbc3a920ba1e929b2d6c107354d5e578870315b92f4600a801901ad0aae1558bd0a0771abc824903a9b23363415982b1056a364299cc3f727654c2e2bc857b2a3d409e3a39026a55f047409a4d0d9a1a340a950c37930413b061ed93a11d8149eebb688bea48b1bf4b4c5235a46a25bc13d88cca46b09e413b88d4a45f0634a7751f38ee6579a8d6c36b235947b628d939aa3bb1484922517b9e9645ea7aec27b1eb93d562b98f54834300c40d051c78a46604a676c57519d920560b78814a37b1e0cc5651958726590a1e3c031078d461e292980e843b087441948df8ada237a742c4bb1d0920de1178836a2e71cfcc6f51678c7e62528abc1012c75175e2199838805f175c01747298dd21ca2725c3bf1c9536f60a78dbc94471e1c511512fa702036a88ad40101b511e62ad8478a20b15f48824ef19de2036a888c27704e6297a226d77508993e4e2c08f92a20f147c88850f38286574a862c32322ad04560628114a1770cac91a50898a465af2803c3172cb13f5e28e94649f830024b0f4f7d891656427aec0c52b193d5628a91669e8b4f64b934eb3818a4e92747c5952ad93a1628095689cf302b4b8345338a2a14ca725d75901b5382e28c96ca9c0b14748c34dbd80e255926d4c57b160935de3d08d6ba25e61c250ac6d520fe4f7202dd46903a6016c80343b78b5a16e43a08623314e1cba0d8c033272900b62e9802d142a06c20d0c5db076e06826b2c03f07c61164a6693b29ac7514c54a43d98afa0f626afd3b91e31356635e8a949a8f16bcc4349d1891227420c3d549030d33b624695ae830f061c0b581fc9993332474782531a8d3326126824b1aed33061128cc1049a092c6644cc199da094c6604ceb99d6342c1328cc29aaf39e478782651aad35367118e1b1a931af47104c8186ee4222634c5071ae9316e3b98c51871a4aba5c4c1bb26c913662e085b309b12c2628a84af0b0e0f9c99c4a1d8af2159a4c6c57b131706548a5498989f248ea29dc4970a7525ee7be897b1eb9261e42388bb29c9216639b814310b1260e86582d509a125fe1bb92bc92fb1a741bb87a692f713046df44d9a3ba13640ac4979863245ca4bbc579031e3eca4bac7e31bf525ce28e9693213e53b24b8d2f72eed25b6244856d09be13ac2cc9363246d25aea86926910d5259e28c937f1086352229dc3750a7525962b684272a0660d43d0886b09be1662073cd1f01ce3c124afc36f2175))) (q (q (ReplayFast.packedGroup 6 0x1e548948561065261940d3818d1b363674b16960d245936760d381e50db2187c8e48017003a0ef4a7c4d9b820e43a40f88cfd8c3e474223dc1a71c72485423d867701364dac3ca85ed19fa1b9408180a301521b840f185fb03b218d474289bd0afe2c147e1856123a21adc1de847e937b17b40ec81e3034e26f4a5c89c71f9a409c1854cfd88f619dc67f8cfc99eb366c67a8d9c9b3733d47684cff83ca1b9267ec47b0cee33de5f2823a99eb0acc1508d9a97cb04345cecdb30dc111ee0d38e39031a064c1d0924d29160cbc78e8cf50cea19bc32b95d92c56002c0068011006e05b408695af17ca2fcc23d809f096a15fc81c901d256e13e427d8fed24661b8a23dc1a707420cbc78e8cf50cde57640088bf317ca00dcb1586570cea4fdc5ce854d0a9e15fc3c8951b2692472429887470dea57ac17d847b199f283ca418ccf19d3085c6874ccf9d2e32346ca82bf27b1283e1058a0e97e71584a8d91d0973b3c7492687971fda0a941058bfb256e1b8c0ec8a0f844233dc1268ce8854b0a9410b8e971d2a32346ca82a927b10a9667f8cfd1a0a318c6678d03054a055c2018a0e97332e645ce821717e52e661058221173133d60d38795056e51fc7f685ed002233c404f857f20721e6427c84fb2cd24742678ccf10416088c1108cf49b1f006410fc00d017107d610f81f51b1e3622ae9c033017138a671682591c5156fe4ee8a43150e43ec54155af978e0724aec900a9c730cbc1da4d87896a6142149c5c70e8e008c14986f4841f083c6c38e38ab5b12741e18448ab230344240558d8122060aab6c51b0b3141de01b81e528fe1d9a81cc57f249a496cc70501d8afe135a78ec1ff03fa16bcc5f4e53a1f62772718c09914f1369e31f86d9207102de33a80b6841f41dc718820f1ca5363e10f820f1b1d0a8e1518da71b2539de1448f1c9b33006400680b0842b002c73b4209806a04ca0fac1f50412085215bc5ed27d508566c382b71b2a08546d04d87a03a3a5a10fcd991b2a087c6c3556987022962a53c03f30054fbe07b80eb1aa9387670e8e0f0802385296dc5ad25b546fe4c797af294d418683097c49b0312b40bac38102e926264c491be928f4c7c25689469aff12b49f78f889afb35fc6c086bb1af9554699d88ba8f7716e43dd45f58b0217d2a99c51b272505d6060816702ea42a4be2552b869e4982a94c73f069e1ecaa8bc29f00a953fe39b9572a9df1a0423054e5857e4e4a94dc0c5253551c61bf95329a1319e447780ad1cf208ec3ee80931a111ea623e847f0d1e02f4b7a87a898d342743198c688217158c2a980ab01a2117c01c810aa4a7128492953c38e6a146ca2b93c18a72275a9dec18f20e942be8579204a6af426486498c2a6771f8c8798125238d4ca61a88a82a63704dc95782d8a40b14bc39f9204a5c313fc7e190f0a4574d249ef876c9a6b0cec60187669a63512c91590368817148441c87e32652102a633cc67196e34d40758dea98cf34c407780f718cd34c663e80ed1a614a564f584a113d943f634b89e685cf16b417350878e121bd2838c58108c5419e2be915a9f7714a42864fab8b02117a7cec52f08353cae1c9818d2b5928de51b94710a22145c51e4f1b8ac21544a8b4a0b8f021e0c856886493eb27d49ac8a0a9caf025cc0b4e5180124c6a6d6c0ad08c5369e72b82a51ca136360e7830c945b5c04341498f80164b8245bc5292aba1c6c3b24869b172453a316c35913b90d3e1a7886913b90fee1449086869f0d3c1ac8a2d14fe0d3c1fd830729fe29d448289091b1a0c44316873f0f0215941c99805116e2a0485686a71e5636b46d3818b10565eec8eb48b78b22241418394ff14ea1cfc4848d8d06220e4cc0288b7026e18b453b834f145a29fc2b787810f061dec2b2859710ee1f5c78d989f029a26740c580bd131d3c6e1888909120a0a5c539837b1b623c7c601815705c61d9c6578e87076e56926c6d4ff14ea363452183931e3601547934f2b872606341d94f1b9b1a290ca7f8a751e362a046d68f9c9e370c1ca7f8a751b1a290c5168a7f0aca0dec539989f066226742568f309b1b28b453f96e9069d28b6a7f8a7500aa53fc53a94bf1486059c2a8830730ba26742968909120a1cfc3c08b190c5a1db41b28a7720e205e45404307869e53fc3bd830710d229d45418a7f297e290c516839107024954395929514f928b643494ff14ea0c1c53f94bf1486059c5418523069e1decbd58a73063a0df45168a7d0dfa59ca516c7810ef6154451694e4988b04ac5514307869e53fcb7c834f10d20c1c1fdd6e914850c1e1838391069e21a45418c450a3a15bc3c087830ef615943b88551313e05344ce818b229e02f4436886f10ee22bc41c87e30fae0fecb11903d0a4e29dc034972f0952055407c878d012e0884be786530476296a1fdc3910e965542183c34f10d22a0c622856f0aa229cc0a1831d16f2290c183818d229e267443783fb23a6149c53b4b7982ce2de2183c869150629cc18e8737028631143c0877b0aca15441c98d8d030a1bdc27d903d024a0c1a6d6d7270d4e0e443a58565313e0534aa8818b2fea3eaa6c6c5650aa20614a2384fb29b931161a787810ef604dc3958c45052e57846c68dad152e38dc9ab83151e3536b637f8323163a3c6c1448a909b1b57843bd872b069e2a0c53e8a73063a) (ReplayFast.packedGroup 6 0x340208cf10db2333ca928a0f05491336105822119f50a161248257034e1fec1d0809f0afe2c4c4808cfd0c3e47243cc425783c60ed212ac337043e4b12124c257013613340ee81e702260eac1218ea51cfe0954779424384923a1c1218e74849309041248eb684af026c2668cdf0742038c1da809f120215fc5898e2d020a077c71782851c6a351412b8e2a850b0e841428ea51aba095c73f42858d720a144058ff31c7209147198cfa9c73332c719c2b11d6938be7578d6104ae3a0a266c09b074213341da90e9020e224c04f857f162638b63fd861f03d206a48e493f2899b133436c86630cea375c3fd83f90c3e2c4c4a285ca9baf0ef41df847d01b513360fa879507f20cd402a857f16261e6414b85610ec6133422e90de96572cac6eb820b044638ca6ebce43043238b2595c21b04522caa67ec1a719f930be04382031f961e625e9c0872ba52d8623e92d91fe211fa180d3b90831026e180809b0cc607fa5aec33721710c06180809b03560e8437086e512b6192c96c87fb209a04340f28ed7013e240458985ca8603026c18086e125b2413408743018136198c1018201011a043a107c57116c1026e107867726d6026c180818d012658d425a857f0ace1dfc95c97cf045a07840844301841e06ac4fe830103ea28f61c1837b153527f677882eb07f10c0610783f9041e0c4433b87950dee07d4c2c87170e4a5eac18089fb8c1e1b92180cbd313f627f428e8143060214745ae49fd93de146c4fe49fb985e27ec51e4c2f95ca050c291830097a72a4c54d91ed152d083e0fa820e93f73e2c4fd4b5d95e6430c52a49fd8e6e1d5c44e8dff1fce4d644fe43019f1a4ec2107c3b5031a0ebc33b839f041e08b467f8be4841f19dc886869f0dc107d618081f50afe083c2de86772b9a2c122dec59f2f661e62107c30128f2083c33a85bd128a337c47e45bd841e198c337830128f20cbc5ae81f51626172c5e985bc912707dcae845bd841e198c337830128f22d740fa8b1311261b8a107c30128f2083c1978b5d03ea2c4c2bf92150f2a1e64390877f0b7a172c5e9861f0db92f4e2fd860703d5256e37285fb0dc116f62de86b70dc1083e19781f50afe0c044ad87950f321c943908b5d17e606b410f8e2f041e0a844824b5da1d2337c480495b9c7207d4589832f060219d4337903912b607ac48081a922d92c4e2bf877d0e1e1e5a4adc66f1c720c0481c890111fa198c33788938c3e172a23dc3bd08fe036a10fc1ad299a253a0fac3011c720e849fb847b060238e40c692150742081c449942f066230bc09b821f0f2a3b5c37287090e2a43a43fc861b0dc207d44ad8905204d256e35b85c31626290c5438a7914f63a3c4ad421f9c72224c61781370662081c23d83010ca619d42cf8cdf012e040c10f877d0e121e5c8c28d910a9e120453e8a791e4a29ea10fc675040e167c66f894521d22f4c0c6821f0cc619bc81c91c90c3662c43b384f30f1e1e445ae4c2f866261944a983030c2e48cc06d91c8912711ec71c818d242a224c194943930ca0ebc30b83652466036c74a8b13a12a4e1433a8e96912738e423d8301031a485409b8b13112630bc6eb8ed31485375e37b832f1b2130be5438af30e022b82449d7ef242a30bc18883af06ca224c5438af3064627ca449c89331b22952449ced12b7e224cb8e89ee985f38ec6eb8c2ea2ab37fc9f44dd79da2375c769c38d2b7d3b4656e982f13d1375e8aa8dd713dd38ee52c8a8715e62b2c4f9971b15c130be5218a5514b227646178a4e962742549c286750efa1fecbf4421f840e154c2af85590aca4dac7698cdf010a087c0b6447ba7b20cc471c83ab162648cc7688301031a064c90a83a108f638ec9fbc09f0cee521c11b80a32fd538ee71d86751b354f6671c8b13246604dc180819307424f6437086a12572443404f8a7f03eb083c15981f4a7b338e458992331da20c040c983a10cee19d4337859f013e337c81c810702061df40f986d90902153c3cb87091b3548ce1808e3907420ca4a1c98650c2e409c33b9039013d185e007801f026a185a81cc6750cc6167c66f810321d22514455971f0b953b4671c818d032629426cdcae514fe27ac561971b15b12c4e71c818d0326485458986751d09251600d8944962738e40c99215031a3a1484a93850efe54ec370447b87020e0c58943019c7206340c992150742069c23d943930ca366c18090271da240e49c28e84a0730c0437083a11c72069c23d943930ca366c18090271da2036c0c68193242a2ffc84a8e84a04f1b9437085fb0d42172c00e83bd077e081423f8103047633c404f4ed19c72366c23d830112a60ca41d7836530ca50e40d3818d242a036c74a9095270a3a5e5ff86e08603366c71c847b06520ebc1b298652872069c0c68193242a19dc33a86630602172c181861f22da3a1474ace952fde2b4c4f78ac7286e295274ad7ef31b22b5c5658a59091222244f94e8593d6395656c8acf14a22ba40b393410ef21fb45618d9d8b0e598a181c71928550c0633a867730ca0ef401083bf0022036c87481350b1e11fc6ce9753020a07c4181830105f655c416d87190a61366e71c847b06520ebc1b29865034e06340c992152f2a1c943ca8d9b039e472446e8925126223e487d893899f3520c110820b19f1366e72a857f0e4a434c1649439295e)) (q (ReplayFast.packedGroup 6 0x22ec45f87e32192058407b83c4962f0e34c0a4a09a81a1db24ffc8e50752258e29c93988b932fa484f85c892c354a4196920e92bb18d4915495784ee454a4a7d38d0a5e60da40ac3a1102a3e9402389a891cb424c18c91d490173d94aff8f6888f708fc11a97012c0111de3fc8ed685e316e4af742998d2e554a10fc57922b5023e02c84fd0ace11dc047420992660d54487414bad4e29d2099c0d1079211ec0c6814b0266255c104821f0f86043414c86a70db207b4178956f0152073458b42f181a20f243e181ed03e6043458a880b03a60bc43b1429981a2043458a83c92e7e534c24094d50a9e158421980a90532172c34587970dda1d8a14cc5b11f8e52ec2f282f70532362a10fc1ab184223940838cdf046a087a472c00f28ee043436c86352e7e591433b80b8841303441e4814b12ae11ec0c6954d04120c44472895d129e041ca3b860f0db218d4a698a0912c20d948f68962929f06ac66f8235129d239606883c90296255c104847b162a06343e189ff067a18d40f688e501a22c541e486a703a6002458bc39929ad27fe06883c90f8604340a589572ca2080c054889314b5255e0d386570f860432104c14b01a20f24104814d12ae07ac0f486d90f86120c283956a92af0344104814b08f606341e4954d03521f0cb28810d03e602a4101860f0db218d49d5889313fe297a104c0d1162a052c1e4820903521f0c0f986d911cb120c1f981d2841307ac0f4860f0c6a01843e1895712c2411447241338266082401d810c962b1a94b8f48e1b14a297a0a5c6e508f6063406883c90296041c10487c303ca079c76b823f035a31144708a5f063e54ba0a5c14b140f069c0d58b2b046e23f20a5c0d1021a1b9431583c9140e07640a593ea9413034458a4a0781a20434372863508f606345048a07162b1a9c241850f07e60cf47ee4a09840e2cac7f8904d0901281e372863501a20f24086860f08f60634aa68a07046e02a435a94d4940f297c4ff8a69162a281c504832106ee47b258aca71063e0ddc8f68a6c93ff2c5458d89ff162e0ddcc6991ec988b041c3e18ed7047e253a610c1ad034e362a57ecc4513c12be624d950c88f7034423d800f13f928c68358794899b126c4f1447b81a20f242668133035a11ea4fec3c90f8604424fad7ef0b35052e068810d015255bc0a5964e90174d9c21682a48cc7034424084830ac65e42266c0d10046052caa5936688f7069c3b1890484931cdc75441f59b120afc723409b840e5014595405b80b6026ca3c81a70cee08ec124895b0f2a17b408183c923a22c142bf85690dca078c1d7818d032602b40fa81bb175e18dc0ec97d3026e1cb471786e905820e7c9c48f2108f62be457e447b946211ec7f3886b0b36366a23dd0b113e90b0615082b31b55092602d809b28f219dc0d3823b0152028c9b581f5076a0ecc4fe81e308f60f2494e839e82a338941608d8480b707d4124938500b6054401e84f5066a0ed408384cc89eb5764a3f8794899b00f437286e30cae0cd405c81f1002649c223dc103076a1b9421bc3350cad0a9600480130171095602485f7294105460fa8249141e0fe4589833500aa016c9c290df0ec6363c14c405b8492026c0fa805b19be11ec1528b1304aa283cb02833500aa087c4c78dd30e42132c12f81510f1e4e5c26686dd0232181c0c0c7c303d9054602d809b19be11ec0fa8249054a2c4c507960500aa30846e984cb04be1c8419a898f043e15fc25a93850f32198c8b691c9086e46fc2b38009001a01cc0f6904b02a206340c083b2899b1e3c9cb86dd0c0a180cc73425584aa489a23dc47b099a026c02d8cdf04924e140fa82a5162613d44058a0f83d607cc02892710dc5202ebd582970ec513d6589900e88f7026c02d8cdf0742134c23d44cd84921b9223dc09f2de50a961d0809f2c69016e12486e500b617b415281c9006e044c124938500b617b415281c9001600dc33184cd0f221e3c006809b031a05b423d44cd8aaa1b8c23c810c88f717b40e48011034e0e8427a925b07f2027c23d84b91732159a23dc72d3162172a152c05b0bda07d40d3824901360e8419a93790e4a1c441da809f031a33c43c787910dc651a41cf93fb2159016e124938503ea1e5402d80452766493403c94ab066a400c086405b8f2a069c12481f500b658ac16482cf00824de41da818d0dc60a94894877b073d0a963ca866f026a0084b6b839e83a35f64773405ba9161e540d3824903ea40741fc83b5075e1d9c0c9818d0a620a946fc847b00120744aec91c905b612e4378805a88f707d493881d30c12202a152c3b50f2a069c12481f10dc6041403995d905b60a941e4c3bf08f50a961da8105031a0ebc3ca866f013607d415287c307921e5c3be829c8793153c2a98094854b0a44856839e850b3b6c1a18ea484af13346748ea4849309240f1824904ae06340d381f5075e0a94142948105921e5436c861f1bae472486d839e850b0a941d7824904ae06340d387fb013607d4142803d21d2187c8e89095017202241e4879505b61b648e486f1101748ec1cf43c9834e5a2433191bd073d0a161528249050a026c07181d9099a33c433a8a3326d21b646eb866303ca069c1e48cf90c3e5a221e4cd0f042e3a746468e6f1d363654024843f07910a96124828503ca1fec04d81f5039207649f5924d0c6e) (ReplayFast.packedGroup 6 0x3f9c9ac8a4e84d731a458789e904d6299c9a6835b06ae2b7c53e921522a23a9c5704b0f84d6299c4f4891f124231a40c981911352643456e8eb515c2484c5598613194a12ac5488c8d2e4e3d147408f650bba56da586ce812f664dba3e0c3372a51172630983e704f61f02135c9e92c6a09ac6349213297e17240c989a91603293c5488ab302ce0df40bc45c984d6172451dc3292a5517269ed826b887205cc2e48b0d168209ac51d8b4717022e0c1fc94b703222c4451ac37d143f4d6499d87ee93f32b745488ab30c262f6a135c43902e617245868b41146a58d40c889f907f209aa4fcc9f91762287a135c26b176205049118b4484d72c041358b0f06fe554251aca3516fe28dc5a1831d17b646bca20837f0c1e184c45d86f716d60fe40dd8c3b21e601dc98d4b41887205cc5a0934d15b12d0621c8173168264345c04b41961a10e40b98ad903222d02586cae1161a33e42e48329075a0e3c75a4eb789565822586cae1161a064467c8eb593d23a9e52795cb15b92c3667c85c9087205cc51a8b7f17021cd4aca8b0d1caf0e3c9bc4cf9b21a31a2646c9e9149e2acc7e98acc98d310e40b98ad896cb27a487f8a908b9310e40b985c92c6a064c56c45c9ac6a29f421c8173128205bc0cb85791352172434087990ee22b84599c167222d250656c8191149d17261ac8ade84d752cc580417382e62b020c3c51b0b9105ce4f4894104d62a440a18a4f06fa059c0b98fe710d61474634818715b62de470583c515be2acc24a8e39159a299c7db973104ea07dc05e868f04d925061358a91030e2b6c4a08aa306ce0d5418c8adf166621dc41383530752299c141835113524f1c53e4b338a3a3e2470583c5191a26a24a0c26b152231a40c38adb123e2484bfd839315be15bc40a8add063a1cdc4a089a9245e2ccc75484a7092a2acc5668eb91e552cce48f89210c2633e4559494186b229f439b831d0ade050c2568ea91f0a183c0308c3b128120561c98e3284d7061c1358aa313d214745b28e57149e0d5485f881506a22b7c7f38add10d60d4c1e28b3314cd395e5b2826b154627a40c38adb18d2395c56e832506d209e41d4882521925f147058c8d892a32345594e57872a485c75a4b6584d62a8c4f4818715b631a42ca89a9033e12b41418f8910d621dc4388fe70fae224485f8a4f072a0534c3a932f214606243478563017a1b4c07d865323dd09ae1358a4f02ce31a490a8adf2e6627a2135c18715b631a490a8adf123e2484135922f313e5424c1e8eb9017a2b345b28ab30d2e0f9ca11950e84d726a44f4818715b612b40a68c69242a2b7c2b783910e96247c4908f8910d621bc43b880310ce20e43eb835b14ce38ec56e835914fa0ca4c54830903960a341478ffb037609ec1358acd1d6e2acc883878b2e3109ae13d84ad0d2e031475380fb04d6194c72b4eb79f6e5cc49da8db3301138ee1c88e33a6f254a2634c9e915c2061c56d8c69184226a2634ce3315c2061c56d8e3b15460d5456f836d0ef209e434a9377063e0d4c6348a7c9c7738ec0a68ae10ef2061c56d891f12420e3ca84983d031a284c0c280bd159a3ae41c1849530f22aca719ce3b15c2061c56d8a9104c646bc71990ff117e2a8c53e90c91f1226a475b98ed15b93ade8d788bb1022219c0a1873b063a2f6cc1482ed0c1e2acc0e5807907f207c271dce3b15c11386940886b17d2138426f92209c77293c0c38adb2ece27a25a0ca4f17622a420c3cb411c76061c551874b123e0d5456f917b1d6d2d060c38aa315c20db44f4851d06aa2b7c2c0867516822b741928dff0e6a55d41a9875b14ce1bdc3cd856120e202b413b89a89683061c551835515be38ec5a08eb786a229f271dca911c7627a275ac35515bd38ee0c38aa306aa2b7c75b8e3386aa2b7c1b3877921fe2c6c1a98a7d135231a69e38a6692830d6c533430782ce43ba0c3cc6915be247c49089e9030e5ba4527838f1c762b848238e3312820c1a71dcc6915be27a471d8add0e6a0e0cc184e3b98d22b7c0c389e92dd2293c1c78331285e615455989a909520e0c7a34e3387220cc471d418793d231a456f8a911d6a3b4456e835914fa3b4c1c981871352531c55981b5159a125c1bd8f46830f0e4c0c68e33030e52645334ed3952231a456f8ed115ba1cdc570826330613b4648f89211da20e4ca948337241d3b46548851d15c2098c9394eb593d231a456f8b79149d31a64f48eb527fa147475a97fb15c22a44131873b18d22b7418e8dff0eb61bdc8da4c698286016c4d4867512a629f418a90ab10261f9c960912b00c22acc1fc8c689d6b016c75a4eb7a39a2b8275ac595032e58d26a2cd45265d3a6e2c095ce9d2f15442b0845e966702b42c0868126ba41c459985610e321e6a74acdb30dbd3a0e21786b69cdf19e447795150dc9390e1ca8a0b208d2d0619687430b023d2c8d998650e3213ecab58b409c77483ca944e398b021a04ae7423997ca08e271ac67512a538ce33c93c49c5f15a4af94e2da86642a45f44e2b869e4dba6fcc0c70e61374e33298109b5702bcade4d9b99ce365610188929b171f7473c4d89a7be1d9a5a0cb410ecd35162b2904699fb02948ce4cf9831a63945094ce9831a56ca4ffc373063214744ff4ccf86de0ba2646d11315993116c138be8984346e47c44b1b8a3a424c18c88e50286)))) (q (q (ReplayFast.packedGroup 6 0x1624291897d0d360934bda8813101a1f9c41a889d257e012cab997c107fe173c1dc52f18a0e1d1c97853df8046034c45153d99092220240ec3cb10392e8e1928ba2a78b493446153b1847e08d43338204a3ab4754bd653998d3a59d44be43d982620f629c7c28718614e26392879491c71a7447153878b1e1d34b8b4971892e1a744b84881884e22029b5c36907514d367c8915ea56f1cfc95b871f0e161cfc1a79670a61747446d452ff829e07341854b6d96da5fcc7a452d380f24822960c73f0a5a544c98550c7aa3a0eec26987170afe14a439f93710ef64e3c45b87650c7e41cc863908725fa172a95bc5290e36189c3b2529d81b6163cc824881890e2202949d0b7266923961b988e4a4e74754912525b87e2389a919c377195d427e84f9692a45b1a9c9b7459d891216749db522b8afa5e82914c71f245a55748de505d8632489482e90b4987b1d0c29484b5066640d461e5227984a04ca8f8d0d5059e39e28f7c69d2cea54b28dfc69d12da577a8dec743065a1daa800c4b52e0240022ced3630b39449e3bd9126a377122cbfc4b658cb22d9282ac743065a4152481c66d120546d67ff8684a36313ec0c1519d9cb2168a6c5c8ef2432362a8c4c5792da1461633b95cd1b5145ee2c39386a2db5604099500fa01e0b62891c6f711bd445e24d9188a1df43c4a9a50e98e821cf4add50dfa3921e52867c55f0315430e3199120a15b18cc2979120a1531a5478b506f97622a52822d6f700760064059503980e63f72813c581219d40767a283cd88c2118c1e692fe989f15e4627500fa2460b5a805c1a9034e07a2801c1cf03d536fe6dc8dbf0d8a368a7fcc6370dc93fce1a790469f8f1a9c0d24f8d8d1e53aa7a2c67f2a7d3cae0c78d449bf312446fc4f258af2481a769c77b28753b4625393309d730344a6890d6987f1d2c1ca8c3e9d6b48ec335913c8a171edc3da850b2ff93a9e35a8db32b193a2e8268ed69d0715ecae74793aa2615ec38a87929c7716e471d4e81a1c24dba0f7c0c5093209bc07e86d5039601840f74e598aa6060a71dc5bf0d61384e068973e9b63034491445838b064ada6b5cd9d0fd933ee38c83392695310e13c84a10da92d9625086d2960319cc31586e492bb1a9c06894d292430dcc8a9491f8d2e238e062987080bf033402f426b871a09aa145c1ed051607c2238c69709320314369847101f6194c8f8453d8b0e1cdc18e86130922446c1f3889d129a210c29e487d917a224443e480b8e8e0c223d4c635037657ba214c1bb2c0e098e214823682e75adc0884171af2e5ec207cc1731582098c07c819126a22acca5f8ae10ef20e0c0b889a9093e27a48a592830aa62b748528a9116ca0c7453e95171e6105c643c954d15ba238c56640f9949e05c43d4805b135205cc5608263238a2acc24f89e900d2247c490931f01821fc442487d5275203e456680970132299c6d48677290e402c5f947a995b61ea44d4826302e215ec4f4880b15c248548998b009017293c3d489a904c605c42bd89e90282247c49093410fde1f8c8998ab30a4201a48478a7d301a3ad23d4c26302e215ec90d4171949e059c56f877702e62b042ba89e90282098c3d489a92b062b340b88adb2d822b84450934115ba1fbc3f1880b0c66425c837934e9017098c29689a913d2247c4908ab322560c444ae4171949e26a40b3877702e62b042ba89e92b062b340a08263094a202c559852b22660fac2a7847f017a05c43f887d52b1246c403095629017293c4f481672a051ea6527816715be27a40a0826302e62b040c9880b2436647c9a885a90a9e154456e8ab309ee13e43d48ae12d821ecc3d88acd2d860d9434794a28f53059c3bb85750b160e1439a92930f5222e456696c3084e310a405c26303264d4456f817315822b6c32c826303262acc24e928315ba184c4054cf987da1ada646cd0f199603bc68f4bdb80124b4a5c1cdeb1c2a1b247094b7f83260ed25a2c73f2a2630724facd27043233ea43ec6952e79098e56c89e90a3a05cc560856d10fa2d1456f89f52ff62b843bc8b7f1522098c5b2873b14fa50b4c768b8296ff5fec5708331071e395c09b8a7d070636c41598f2693eb2d1456f8ad913d214740b98ac10ada293c4fa93ed10d62b847f38b7e968b2b644f4851d10fa05cc5608bdb168a2a447688adb29da205443591bb15c12d164f497ed168a2b62634d1b929d92f6e56c89e902e62b042b6887d149e4fb45bc8ae11c762a425c1c4a3135128de2a785610f2d21f60b98ac115b215b443e8a3715be2b7402d89a909465ec44358fe716fe23b45704b818b5e19cc0e392b8946f2b6443e8a3702e62b0456f8adb29da21ac7f3909916fe46dc5704b7faff64854527935915212dae0c696ea90fb2b644f48add2fda05cc5608575053e2d145488b79149e21f457083931cb12d1e3538662968b0ca4b749305149d2d0e31b938496831d9c39e872e962350d4a7a8bf2961f3a2c34e80c51ad5282e4ad86e1141610b47414941b09e3e7cb2e48f58bf61db2135d8d124c505ce63494b718d206440b9990d1d6905ce570826b087205cc63494bf242652dc0c989a91566250456d96c1159a037424988f494171b9422e94a708c527e650595069287184c3498ff9128509ae63489e9161e4d3490c8add156609ac54889f90e6e60a4570889d297e) (q (ReplayFast.packedGroup 6 0x495407c483d99da20f49cf4d6395da27b46b18a80a7434e848d28766ae3f4694b4a86e4adf34ea44ee831313bd59de09284d315f9590e940884f041d32ae65592bb1e790ae604c82b8a7530c6418f8a72a5230f9c7d1524987ce4ea4924884909de22f494852d790ae336a061c0c32f253fa6034967681bf162c0a2873701be4d6259bcb2f0a7e2cda432cdf9262a4f223a9c8652c8515066898f4701ea3bca29fc3e70926161c291814101863fa429f92d70ea61502587c735161d4c8e55080690926031465b97bb1ae14b7630786daa387470c553510fa6464b72029c0531c4d3ed62b996f8809f1494887804f00f50c2e0f081d70615013e02780531f694f062918735106a1c049e0571d86ba29f24a0c16712814e8e3098a8a96b7486453b4b1d950e27cc09b8b1c964f16249d14a29964e28a2510ccfd08c128365068a20964f2d6c1918b2698fb055c63e571b94a65c5eae589ecae0f0d644ce5705ab96295ab81caf3070a2952a7cc77929f153ae28f8850a4031cdc900545b818e46ea978c3e509d653ac21043d187a24bc270cc431014e46221c5c38b28b537ce1c1929a990b38646f980f719095be62ba8ac0adeb01a455d56ef86ba2a1a62fc0ef01ea317a079c0f319853ea606383751f515b86579869d15a549e601384070be649e2181c32d0605565e3a59596903718fc40d56d78bd208cc34556cba13a4a224eac82d13a95af6b5e849b09122d225b4cb6916de2ddc2438b7aad8b36640b656698b221eb4b344b67a3a21bd47c84b5f96be2d9aac0c1472b012d5e2ee8b56ad8741ac3b2541b8026506a9cdc89b00f51f3e23e939b07e21f3ab5ecb4b090e2d3a5abd13d16ad32f63848cbca3f747ec91d56b78bca602a75ac67d1d695a6611687f8aceb0024c455673840e0802b38c10727a13f861e58fe0acdb021c116940e96af2d5c3d856698ace024435a5383840e02c2419cff10d66412496c88329133154444c4d758aa64e0a67cc56120e127062978d75210a33e2419c60508fd200625589c08c2b0cb43b345f78bee174c30a880110655996bd987b09f7712d47dd4bff8efa1fec5ff53458c964d12b1ac9f300d22af2adfd5bf2c69598e0d390f121de42dc16186f4acbb1c2c8295625aad62aaa375c7850dd6589437982db27d5596610381fe876f0edc3b356518b2661cab27cd830315549e35380db0d461a7c2c888a9227a438425c9526ac8b1bbcc7355179b66192c0499890a64b07ac30395eea513545c0f940a186664c9204ed28909ee3eba000c09d000202824b7c4ff0aba1ec2432c78321c221940e7839684fb09f44b7564389ee13e430687ceac7b49549b44b7180d22dc2b1dc3f707bd58d64d68277154d58ce116904cac574da4894924ca77f4efc4d6561f804e2e3c93c561b94c612245324b63811a175c10249d1a0fe53b24e6c4a316c520b64e889cc80d7000c035402b805603d421f882d01414cfe2f3933eac1b2afc0638a4aac1309ec571560593460f0c4d455ff935a2adc03489ecabef0ce43b6541fa83e49c28e1d1c3155957ce0628aa0abe30da41bd8a88aae30da4ab855eda36e2bd2adfc27b04f2268298cc6952b7d193632697ce96cf4c645b3849d16e52df634a869716f957ae02389eeabcf2b249018ac6abcb030406389a6abbf292c52483c3149d574eb7089eeaba3294c52a8613149151be28b946eab7f2bbc34b8ad6ab7b2b2c1e18abcab5f2ec454b558dab9627aaac1c645012602ec102557187062ab2ab5caa90dfa2a8aaabc35515914d862139360a77f1a544d9465f8d2a27ca32ec65d14d62b1432f8aec8cbb4efc2d2865d15914efe32d93beaaa3059cb36501181264042aa5c5b10b7e1a12a9fc64d0f094b46034852110721f8c96853618b1621743f6884526c154ee103879b1f962caaa97c0333119545e019935297c70e345f1891c947f250c59b4a398e0628e451f42b98cbe349a157c2af05720ba2a11c3cb284554262169846aa0f09ec8545039801206f481c52d1a5a2442a59ac6950d3a2cd2a81c11929b953e61c191eea5e34bc4ae44d8d8d3a123406295568e9b1d346c64ccf8e6e050c66754ef839e3b22a75c60f2ae552860dd94a098631cdc18d875e85cb30c40f5828703960b92a6ac1cb03d5534e06d80d1079153369d9823ea907002ca4150d5a1aa3fdaa5dc2771de552ce33a86dea95f0c6c0c354a78a0e558a4a1c4911285528e7ab83dd1a3d528698d9628a9331bdc737c73706363f5211cc6791cde02b411c41ef8d2e07baa41c43126f5172624c85c8a8ff0d3406393d9a7b21fc2a35cf8b152950ee13c8f0ca63b4c748c349658912259289bc38b226d50de6eb94d49feb02947fa542b8e3a51aaa11c0ad29dd503608193949db31d0c76c485380b6214a93cc02724f1421e39e9086836304040d853ff859657929fbd90d27fd08762e9821c954703e455144798aaa11e2454c6a30d3e1a9c06d85ca8cc71a9cac885610cc60634454525fa6e21a7c35197bf01b641aa805c52324bd055628f8154889b402c22653f3a0165dd2883c4ab220d4d0e1bb986a9fa7145cb774eeb89565cda42cc52310b125a628c8968997b62bc3ca4c6185065f3241ac12b268514fe2498fd287ff32f477580eb18c10ee62bb8525047e08dc04394c48097424c29f873506e61e9c19283a90286) (ReplayFast.packedGroup 6 0x2a546c0899ea65b015419d971320f64cb457295652ff6629687f8ae8aacb3e2c528532dae260cec8b6907b07f20154197932d2aca2bac87f8e2d15e65fec52a55659f1615fc87f94c7314a5fec577956515796296a638a53149255967c485272ac94cb64d7932d1f1626ccbfd8998ae2741ec4c9832f06220cec1fc89ef13d627b44ef851b0e6e12b471689d92ff627cc1bf94410ef250b442886f70ada5c4c4f1507b865e015483d90c586b22a6283dc33b00aa5ccc9d9831100aa0fe4c39907b02861cdca63835915763d3c564856d21892076c1a8f8b103961ce1ac89b0a7670cd431689f0a2db14742918ae484bf12d4294857f0e2e54742698b1304be45b297ec78701f2646425a85290afe1c5ca8e84d3162645b63cb879529ba4bf40218f910aae1a049d9811922d94cb6c39899e9e3f4cb478f589f9326572c4cc55afab5e2bcac4ad25f0f29624600d800f034e06acb0880b30cf208dac46c993133e514c4ce588b870a0dfc522588795ea2a6454290ff13e161e628e8654b0e743fc4c9586b87063bcac31c56f30bb0d645419421150d60e6c1c8a98b0a326c44cc8b791325613eb8389b0b08f2a6454d91e1152d610e1bd8ef2b07b0dec549583986b229cac1bc1971be960d6573835914fd60a625184ad1589609e2b1855308be08cc22e53c393de27b44f98f110cbe4f0ac10c47f09020fc48245817859e434a65dc69515c531e665d8cb3098231e2505d2130cf215e45055815950a2a0c9018a86b0272b2c577865915e9566eacd8e04b02352244ef580f95ea295c4f891651531602e1ac8a86b0132bc457a8a57305e27c2c02caeb3007128456357ff935e29548fa8ad2affb2b4452991f513595fe624a84ad134d5d0e13d84ad1bd542362ba878c87170e2c5798a5513de2a5c8b28ae487170e2c40e8a508717423428d838b02825fe454c974315355fe68b297dd86b22bd2846cae9152627ac8468ae6871727cc4ef838b13e120761888a4514a6295c39b86ff0ade5f8cbee928f092a29245258a4d0a4e0fac40e54c5a98a11ea840d081225d5fd6c219000a1ab0b2486a84d4af6f16bc2db97b6afe71284929907f2ead5fb61c89528af3b0ca416d501d87964344bc4870b2039569e44282b51b5d31fe63f859aa4c30b7c7ed8236a44f00dc01a82de9b1342743198d88a353645486348a7914e0fcc8d4520b8936543a4b8c0c512e126fe1ac89be81fb09ec06280fc882b12d438b951d082a1daa8c7c1ad231d098e131823e85c7381c6fe82e31bb51aee35d8f02a3af16e496d94f2a2db1d049055135990e37d40788cdaa07b13e43a2903ca0ef00f40595067912630bc6734009a69218d4af785ed039241dc00481d323ad229e25a90668e5314a4c624181872654a40c694472ff60d3c7788dd9266e49846dd919521ca57843a280c9114e537489a95a70e5206020a3d16d0a12051c913516d81a242848b651f18b0236c427e915a9f8722ecbce4dc9894e184c7544be5829a1d2c5c08dc88a0b19e405688ef0a0a1b9411d951517c91416294871f096a5e84a8091050afa47c42828fc32a695b2e0dd82dca99b3fdca6655cd86720b7aa5ec3392c51410605695cc9f831dec9b8879720821d9a405c1bb066a615c31a87a918763f042db874127365b2c005820529790a3e147880a9a47348c68887551a555fae2e597b7a1c21ee4325863f046d5b1637b812505bd265e1ad8996a79721bc433831d2346183c9e551438646450a9e0c3232781535e04296c4876f188c1db4a39897a28e2588cb1121292c6e1b98b1aa5230f24a6b5201890e4a425b4c31d24012836bdb8a0c96bf2d7c5b4480181c62002bc4c52f2f11597639e965ca67f116499f50878efa421a238c27b08e1012ec0e804a879b5dc41e6525980da4962970c3390f512c467a58b108a0b1414970518d8e8246322cec56d0b3948a629492289b171a346c547938a5a1e4a149c5c50525023e281808eafd3071416f803b046957367a2823ea3ef1a04ae694a4a0cb12b413d8864993347dc54a426784ce32624dcc0bd20ca405a432c6d50da6183c32981f3137208fa0ffc5811fe2167c0ff4465818e21920ffc1ff03fa1fe404884650b5e002c6c383e0afcf144428e89e8afb32bcc56e98ff152d5f368db8af2af77195454a57af885a481c9b38cfcaf571a748c954e9a9d24afc515948caf4319e40568d74af2f572c5285793a35e4b3454b5357915a4d5c4595705ae0a27c2bb6d3ed14a54dd60cc8e0c8ea71cfc19c976d266a18d4b47871d26ea27e43d68752aedb18d4bb65791a99e2912788d29513c936866d08ef909823c42bc2c1ab250e228abbec71f0a521d9250ac4950d2e2852bb6c32b266a62cc9ba870d0e3a3bc4454976caeef1c7c29491bcaeeb1c3497c576d8ea64dbabaccb7914815d061ca8f26ae7b149c03c96fb0c6e108c49f50f584a649f2721c15f21ea16626e4c3951b92390a883c16f30c5096e127825b1d49142e05e850a82ab12ac034886710721f8c0aa91068a171a3c285484f909e491241ec48d10795cde38098e2a90b16b4a425735957e37e4557573386b22bc2b95ca4926b22a2aa35d46b14a54a461e1857125215c9e3e689ec8a7f2bc456a89b1157614fc4f847e5818a123418e92bf0fbe1f9440688430faa48049cf824d01f95c960b3817899db))) (q (q (ReplayFast.packedGroup 6 0x212e39b886f280e4f2a166cb7914e5099e425894716660e3c719826715c62ba413d986a84cf38cc425894716663b7413383591cae2a02133c26723724cda133c27b095a05340fc838f0e860c347fd98330ade1d34182893913e63e243bb886d10ee21c445787d71122602c0dd828d10ca099c37b82cd216e1e349308645302636acbc2426793e609ec3a18ffb20664564b1a92e304ce35fa76ec56f1cae6172719c947135626cc4d691b7117e4324b3d8992966743947198a5115c62ccc5744e338ade38ccbb68aee9c6712b4bab886b21325afc8ca49b9a8322ba24a3c84b128e26e4492906d2a5526e642583911c66251c4dc81f90ade3b740dd933710ee21c43eb889120da24c428d9065125141b61c881f9029a0a3c0dd874d187e0c143a58ffb2f6e5fac95c867f0bca17748ac96b9006a228c42b948ea0cb12b4832827b0d1e143c05e948f012e465a76ed52b109526e6425839103f2251c0a6874d265630fc182874b1ff6231cb8381bb051e0a34bdb97eb257217942ee91592d7200d401188a30106523a4a3c84b072238cc0fc89b9032e5bac4a3906d1dba2b8c53f827b0646379a76ed74321f126e68628992909707e44258edd25462a4c5718ae9197609ec39d9225071222ec45e88111122305456189b913d642ac53f81bb2862440c369860f0ca657bc2db92b8a86312ac24c8ab5159e18e4992973093732b8c13d8ae513723b9a951cedd10964a8c54d8a951842277a951c37b25462bbc39d983113d94a8e13d84ad1e093b7642589ab1366267c1c497db1325212ea1881f9072638cca4f884b15262b8c572827b307a3b744dcc31d13d5212ea4f9431072638cc0fc884b152a2bac1ac837b15024cdca2489ec909715bca4f9431072638cc0fc84ad29ba242c4868a9704f6146c2cc887710e21f5c448835914e606ec83289b90d1e1a5c7cd8a8f2aaa049495180f90262212c28483f31145212e42584850ac6593aa6ed49f28620e4c13d9842a93f50c41c98e33135e26ac4cf81f91326613ca27c37b229e512699d886ea1cb43944c95431a862294c4cc827b306d50c60cb8df528624c7c7f3886b266e5822a18c9ab30a2267a9fdc1f9075d4ece3a0852f2ee54ec64cc89b3134a590c4d153979366627c4d74b338ee62cca4a0c9f113e627644a089eea66f5d5cb5784ad0a3a27b2996d42113dd4a3e6108aeca497414407c494795ca2bac52a894715e146568db8a58a1cb26644d889ab136626b41c69765234d43164cc89b12dd226aa836c99313e227ac4ec886913dd41865728af1208329545d48af2a07b5ff45714e4383f20ed271bc55d23a21814b284cf79d863c141208e8c962715b4a2b4b058ada63623a4c56f0a3a390a1fdc6fd132907e61fd833b065e0cd402a81f900b60e2c0c08b12876733dc54b438bae6643141ac881883f30fec1fc9859071606340fc8055066a0cbc1fc833b07650e2e3a481f987160fec1fc985900aa0cbc19d81f92ff6236458289ea91b323646ddca9713de33de87f8af291b3146ca6088d919ee2a545468a9b0ada5f5267bc51b21fe2bbc56594ed147a21ac406946691b3530428d98591e2227944f9856d11b107e61fc83fb30b20154197833b03f22a4cab28ae483f30fe42bf838b07f6616402a832f06760c443da916d120e601454b8a55158e07e4a784907903a40f45468a9b2a72291240ec77b0f2e1bdc40e8a95151a584c522481d9f161cdc525928f14a51ed64f789ed13ca277c4ec851b29da45d4a4f474980aa0cd41978b1306760cbc02a83fb07f2616419a83b3069e0e4ca2387b521ca36ec99b91950e925374afc890687675ccc40e90c487170fec056838b0cf233dc1c5867903ce1b921c5c3f90afa0fec056838b0d0238e4b08977117920ecc1fd80ad0d0208fc0f0818d015a1a0411d81090c9a52921d9c33b07f60fe4c2c8055066a0cbc18883b31c6e2a4c8308a509c6f410471b8a96a08340f454a923f151540f67c590ff14b10ece4f589ef13da574c4f9952113b10e2e1fd83f930b2015419a832f06760ecc1d5818d071602b4b08857d096a16441a787b30f6a4fec3a48745207a41044c797f1037e41b21d9c32f00aa0cd4589833b065e015419a83b307260d64c1c881915e143e61ac8a80a0f7294cb8b8aeaa0c329fc1448ae906fe1cec18890609c6f38dc52a8af32e06051439d90f92f2541860a2944e9f871cdc6e44edba496290a5e8c00b038a02a49d84b1386b2621a3e0c3930f812c16c528a9293af2a1c9f68a4287f70fec383d25507f10fee1fd8707065e2a4a383c3fb265a41ec188851d06760fe4197833500aa2a5c486890b06b22a6433b857f05d61e545828a9b0dee1c844eb43fba65a050c83d83fb124a248c19d83f9066a015457287372aca60d433b857f2ff61e545828ae90e421dc49cb837f2892187c5e843fba65a41ec19d83f9066a01541fd86770afe2c4c3ca96550e0d2f4636e88111f851c1e17082970dee0a2487f8edb15e626cc96a8b2301ee41821fdc055066a4cb438390ff2fba0b841c994df07f51c1e0cb828905c237f46fa82952f462f44383532da0f64eccc4889eb0cee1e5437b831106760fe419a89ef0afe1c8446e851b2caa2c144f989d78ee24e5c4eb861f286141ee83d971306760cbc9968a95133e2a5c54998a7148a5fec6108a9ab14f) (ReplayFast.packedGroup 6 0x148c5778be910de212c43387e3150e53948e34ea197b603c44d5803513660e246ff8b230dee1e5434089470ada26925edc9ef132603c401a81f917b627b433b83af0f2a0d944f586f713e64cb46ff856b2a6603e439289dc97b727ac28d8be910d6585c4f940f199da00d40fc97fb1c7236acbdc86f713b2266452a831d25aa3b9c07880eb1a2235845ed962699db33b475089df152e050454d94c124413a866768e43006a1dec71c93cf0af636a447595cf152a267c329931f12162a343f88eb504f612947c64e778e6a09aa676c16f03f233b45c480350ef638e473b8da9135e2bac563827b094a3c12676c16f03f233b45c44e7782de358e0cb8e4299db390c01a81f9279e15ecbdc88eb2b9e1bdc7c589950cd61dec10389dd11b65a24b638eb520e64c925f8c857202d2ee60fc8b89873e0eba5b7c7350a363aa429c91c0943b0a8476a49cd96d2183ca6a4941a8322bba400c9cd100109ae972854704d521f6b699754900320045b7849f16ed21a631a93351fb61b7240cc87d236d20560fc93da901707e416f979d038e4832378c5c12f6d13861c48d8c85e30bc4a7943fb83f262841d743b9841e5b1494c430782860c54b07815c85fb06ec270416d8376535201ac2fd006a07e44d8816d060e0ed40c8937913e2295c1b287cd0fe21f541dc81250de2631cc3d8aed1dd62aea1dcc1f902da0c1c1da803513e2064452b82fd26f20d943e687ef0fc61fb47df8141136206ec8858abb27ee484c31c8ac907721d9c07c86f728dd0c1e17e81f907f60c1a1d6c0f914ae2e3457a4307806a2b9c0b689b105fa07e44f883b526f2065c1c98af510164a3a0b6c03505fa07e45788307102a05b452b89f126f20e441d64815860e00d457882fd037607e454c873713e2148c18e8143076a4de40c8836514ae059c3e684db0fde049440884e1a2760b5a183c2fd03f20c1c1fdc86907690c1e01a8ae715e226c417e81f9153227c429194c710962aec7c38a2b24962b2217ec307006a07e44d88a8513e20bf41da8191075e295c1b2816702821f343f787e310220fec54c98c730f62bb40bc8aba87f70c54855912b0e66226c55d43adab962bd217ec03503f20c1c17e816d14ae059c54289f115e20c8c1c08fd319d90bf60fc83b503220bf2183c03515ce0eb4183803503f226c457a8a8513e20fec3a184e114ae05341c7830918422bb43948635269250bc76e44e18a3a4d040a084e10fde2bb43f1942f2dea423a1fdc03513e22a141d68af5060e07e457883fb071e0c8ca0a43fb95ea2bc439a89b1282e295a1d6d52b060f00d4c438035060e1cfc40a889b13622a645738a8513e2295c55d851d062a03047d34307806a0c1c17e839329be07e454c8e7715e10c1e01a8a8485fb2a645788819150901462dc86230e8260aa01ac05124aa00d20b6c19131dd054e8088204806b0c1c02881f9075a06ec0a992a727f6631c01a95f51702282c6f494c9040a536a0a9c051060e0eb41fd81bb03f20ebc1c880350c2e420417e852d1cae42dc386815305ae5324bf8816d0c8a3d14a6d416d83761634b0382371d423dfca9f80931439054e0fc8051060e0eb40dd83af006a0bf4386861707f60e44840852d1cae42dcc3d858d05f60a34764941b02da58e40a99607046e4f44a9f80930af2159c5dc8bf11835054e322815285fb07e40dd95f52572597caea945524260bf21fdc19122a10bfe0dd81f905be2194a64931b2dee5fa4afd960685fb4b8cb05403585be0b6498d82ff05fa0bec01a90ba875b03e4183805103f20fec1da92a7318e06441d643fb860e01440fc952b260a0ebc1b2813707f6504c296987b1db21cbc37682c11e710fee07c83ad8e5604dc1d6939712820fec381812b1b810fee52188a115050c1e0289255060e06ec02881f9076a0ebc0c883fb0de251541cf81f90e7e3f7444d92e28de307e41da8191075e06ecaaa839f001a00540fc873f27363f721fdc051060e06ec0fc91d72bde2e24a2a8fdd25c600d431b921307f510a62c595510f990fee0dd81f90852578caea94f2860f014492a81f907f601442968297076a064409b8d630582290c5398307150d0a5e14b97d30de21da26b1c0f903f20fec02883af06ca0ed40c8873f26965e0c44d97d31ac63ce679c899c9ac704dc67a988d04f6358a1fdc05124aa01440fc83b501f206441ac8a4313ba29cc1fd8a829e73290c4ee8a812e4a29da1dcc5770a4a0ee400594c49caf188cbbc42c18582583c6d74e339ac2094c79c4b4196821db223dc27b15dd0ee62bb858d07725fd423d4c3b877a0eec20c4b1d80e257721d6cb1d15e5099e540899d150e2a0c75b8a7682a708d47a293d080a307e41338e330376054c31a96f3187607ac02883ad24e221a672b8196875b18d437141539b5607e40a983ad15d22b944f588a1260a29421d6c1531b5607e44349305032e4184c6783ac90d307e44d98af310d24c1452c41539b5638cc0dd81f902a62ba45728a9313d653041bf91af02860c74a2288bb0dee204489d82d882a736ac71981f91ff615bcc23815326593fee54d8af3289e27ca76ecfef2f3200349a94e33b06a15bc0fc82671c664d2437b86351b564fec1b2980b0ee64d5c3c686530dc938cec1a98631b5707e41da9277032d2cce0cb96f2928f267c4d998791325219616f811d05b1)) (q (ReplayFast.packedGroup 6 0x83c37b82fe852f23d41db829714ae27c4564961315d90a5e0fc82c1075e0e441b2873f076e0a5c8c580f90ade07e423d8a2b10d621b47f38fbf10021c540dd889b2e560ee4253888914950a5e160834f26de1a3c00d81f9075e0e441b2873f076e390c0c9847b0c5a1474b57886b10de3f9c3f18801128214a414b876d060e183cbf98a78876f0edc00d8e4303260b044e18ae313d62b9c528898113f74f5c574498193d6462c07c90b10a2e15cc4c087ec938723d41db82c1231603e42b597e7145621b44c0cfbf231603e400d81f9075e02b40dd82ff1206403c386801913010ede00d8e43032660d41db88f4902b0f2c96943b7803602b47218193058207e4a94873f102a0d3c1b287b1076e226c4e1894181f2250453f89eb15ce514c54949c3ac2214a40ad965d20a61db47a295230475250607c8137145621b47df8941150a27c409595a6928311ec3168b79128123d64dc856f11e926e64bd851d0b3621ac7f3909910025b9c8ca497b93b24fb44f9494787965e224a0ca4310aa276247ac8f513e1240e481823e91eb295c57a976715d922864f68c6913c90b0616088a1070e4182450c01b03f22dfc47a82c115d2294457388a113d523d616081f9075e0d94c0492bd0ed327cca678a5885830b041c3c01b03f22dfa160c1f9075e0e441608ae511ea27ba160c1f9075e0e441b282c1070e29444f58a1f15250e1e0fc83af07220d94160876913e22a641c38a568ed31da423d48f595e229545bc8a96870f07e41c388c98a364cec3f7886f2d62487a400ca5307025c9a3b4d14f10d63f9c28d884b0e2b4d644ec447baf22277a160c01b03f20ebc1b283b5032611ec1608a830c03290c53f8e53150d0b0623d801b03f20ed40c9952b058260d223dc01b03f20ed40c9860108f64182300c47b003607e41d78365076a064c3008af514ae2b9c87d89f08c03006c0fc83af06ca0ed40c986ff0c021c54ac68ae88e2b4af4c05460194a629648f98a5088f754ac1c543b394ee42cc53c42e5894e404a160ca85148629cc5bc89dc82f31d0447a41298182031452640bfa4aa4c2201ac57f2879006e05f801b221200d200dc01b1c8607e49828196822b15742ab946d23a1006e01a80bf003619dc5d7401b9c8636ac01a80bf03f20ebc1cf817f225e05e400d81150e32254c33e983f05fd045601a81790036390c6d580bf03f20ebc1cf817f225e045412f813701f204a417282c10cfa19ac3c890f10ece1da46d3852f2a0e4e844008a9513da559c18a847a858307e401a80bf022a097c09b81790f2a5f4c160847b305229fa172c1f9006a02fc08a8dab075e0e7c721825f025204dc0bc801b02fe05f4a3482e50cfa19ac07c8137225e0eccbe9906b05824ecc400847b9e0a09ec54043b3a25e1d9c51b87970bfa369c8e8852f090218049d089c3309625ea172d12f0f2a1e6438a97d30aba15848e882c12766463427b847f0d662cd44e18f6c82f3390c6d58035017e07e41d7839f02fe44bc2c0868112aa52943ca825f0ac21dfc3be87152572069c2e593b30fba117200dc01b001e02ccb08412993e611ec54d8a87062a3b9a08ac035017e390c08a819102525e5490a941313521bdc8e2990d276104a67218115032200d405f81f9171214b42bd873f2f7223ac5e187172fa631b409b82c11191045601a80bf022a4ff4bca89a9242a26ac2b58128822b00d405f8d632ff605e4c12825f022905e67218d63006a5fec05f81f9075e05fc89781790e2e54742bf852904be463ca7a85fc82f300d46b197fb022b26a44d5856b128d02fe7218115032205e452a8035022a02fc0bc83b313de0b944dc814127ce1fd446091b715d50b9601a921515e505e601a81f9017e045472181910af648541d7836513720ecc0bc8a5314b23adc8998a4882f300d408a81f9075e0d9472180bf242a06444dc83b305ca15ec4a08e7702ce05e48998abc937319dc6d4918516021e543be81bb24aa1cb21d9c0351c8602fc90a811503224e5a172c9d9283227ca0b8d1d129c1045605f811503f24c12094c99927da26ca08ac035017e485408a81292e0629545728af3135e24b4b01817115a62c445634115822a29444dc89aa822b00d40fc851b022a19dcc4883af0f2a0d9437b82e50e6a37fc4fd875685cb26cc52c960325522b5c5888aca822b146c1728735022a505c52996b5236d0b964d98a591b022bba094ca5515ca2bcc4d78aeb02e209ec34a80c12b3212b456397ff0fa221ac445858101f65e3404b92cf1571045628d8035133226b458b886b14565f14a7687d91c1603e4bfc89a50ad2268c1e586811f5902fe67680bf022a390c0c88a44822b02fc54b80bf1ac6267c4ef80352ff62a6c54985230e6a242c8b09421184222f445f856d152a21248648a8d022a2c4454740f1837646bc45d88110ef20dfca2091c10dee183c17240bf81e202fc7218191177102fe5ed80f1006a02fc4d78ae50a3a2bcc6228aeb0cee1e54bec83b30e4a2a0a05fce43032e2f6c01a81f9063a3a8405f8b2715c60c740fc8128817f3a845ed831d1c86065c01a81f9017e2c9e33b83af1dce1e540bf86f71ac203ac96a40bf97b60c740fc8c291c86065c75094c70a463b2476c838923da37fc7938b2302fe173c6b080c5017e478c5934ec99d422f6c07881f91d913b662918c449d93) (ReplayFast.packedGroup 6 0x51c53d837f285a123c24483b2859b0e2c4ee801b03f2376495382cd14850e2e00d80f100b60d641c58af50ef22144483818d028e429456a97a10d3a25945644907803603c402d89f103f2295c0a08167070a488c5789349318a1bdc294954701f1214600d80f100b60d64c43838b803603c402d8359126a24cc4f881f91bb24a9c52b8a9907160e040b3831526923f4c95b80f890032a5c5458a8d0a365304ad145359572482c563430795ca148c4f542ff803603c402d9834852f533c52a425f870655a2078c297070e097c00d81f905fe03c438c895512a663b440083af231e2b0c33e866b14a203e44f5892506ca1f3487887ed17863efc2978ab50c9e0494b1440f1852e0e1c12f8ae5003607e40788a93242a63c4574958d14a103c61c3825f15ca0bfc0fc89eb22da0c7418380f115d10c1e12f8297070e0bfc0fc97fb146a294217fc297070e097c00d81f905fe0ed41d792fd313206345718a7f13d60d94095813714a236bc3e683150fea2a4c4609215236e2ba217fc38704be006c0fc8a7f15ca27ac17f8ae921fe2a4cc78979685ff0a5c1c3825f2ff648545288f8b1525097e00d81f90a6a63c4183825f05fe295212fc25f00360a5c0fc853531e24854bca89552fde26e217fc2ff060e2bacbb389ee84bf006c0fc853531e2097c521829705fe006c0fc853531e2485442888d9af2a241c07c485184be0c1c4ee9767167520060fc8725231e15fc4a9951d0a5219f41dd85fc8a6b0bfc29a829700362004428895531da292c4ec8a450ada61e2428c2ff0a6a0c1c14b801b13de2a5c575851d235e22fc86494ed278e2b1a400c2ff0a6a1e7c18382972b5e25549f68bb10ada2a3229ac01b03f2615c17f825f11b10bfe183825f052e006c29a880105fe2964c768af285ff0c1c14b97fb0ef644a452a871905fd200654397fb148514d61838297100214d44f993fb06ca1f347f3886b2b3a2bcc4aa8aca8a6b05bc14b87e90ef60d9489480f9145621ac7f387cd0a69200612f829710020d944ee87cd1fce21acace8a871c7229e2400c7e9150d0c1e4a088511002006c14b81f9060e63c428d898114a64b3445f90c929da4f1c525498192822144400801b052e146c87d89ed250221aca7693c713c925061c18850920f15ac4dc4851860e214400d829703f263c490a89f314b22bbc3e68fe710d656747058a2b15962af4a1180f890a3006c14b81f9060e63c490a95689003006c14b81f9060e63c412f880113ba572c5214801a42a2a1a183c90710a2006c0fc94c1060e61541b28981100227b454a91af063a050ca2288bb0dee20449c782e89003260400d81f9052e2144483830730aa0d94a60851b24c622fc86494ed12824f1c4004941a78e25045464981803607e44288907060e61541b2851b13e62a6c577831d13022b2ca7684a110d621bc406886716d215b4124967f0396183cb168abc9303006c9e38296860f0c1c4c0838521f620724c0c3070a3629144ec8941863a03c2183c9f314b22a6c18388c8920f214414b81f90ef644a407c87e906ca5fec515886b10de3f9c29a933b0f9a2912428c25f1282241c14b801b0a362a1c5398909150224144ee8779235e0dfc18e8851117e29dc5e490c929da29e24a0c297120e15fc12f97fb0ef61e5c37b8a73148626544ee4907920e097c07c8f9514e5241e12f82972ff638e453c97ef15023b6c4ee48d994e6290c8b289dc8c5b5d9c4ee44c782822f847d0425f853e0a5c26392fd04be04dc00d81f9076a06342b585110b36569c435812b1fce25ec29ad2150e2a277a263c01b03f2131c31698f10a6a203e4f78aeb2ece295229ac01b03f218b4c7884c72e36146c2638735003607e431698f10a6a203c19191192b962922407c9d92ba65a0229ac4c700360a5c0fc862d31e21e7c407930d01f204f4c1788f7179214d4525480f8a36006c0fc98f113b24a0443594ed13ca02b42c086812e911ed604984628c5b131c3cf8dbb098e1e7c14b801b03f218b40c6985506ca1ed4340935d21661acc40789ed106b43fc54a480f8a361cd434a92631176219c41a83230ebe3b8c3648f348f6b006c26387350f3e23643da462d898e2504407988b0c59203e2638735052e203c40e80f929860c8c7a7857f120d250654a93f514a518b641a832321f657443168a48906b277cae989e3062e18b240ed0c113b1203e831930d062e277a400c51b0e6a1e7c2ca89e51e22197c2b694728f6b165407c97ef0e0220d44ef83172785131e14b801b03f2131c90a98f112722bbc49b89f315e64c3419180f90afe48fc55e8bc9159614d62b689b8898f0a5c2638aeb15de5feca3544c7852e006c0fc85352ff661544f98a9b127224dc57983650a3a519c4078813101a3efc864889d098e53b4b3f80f915962f2455e4535852e14d471c87b510020c8c98680f90afe2072400ca55158e6014b964535852e006c4f98af3153614d498694c3062a530407c8f4f0afe149c56591d32e2118b62538b6e8a6b2bbc54d8a5915e62af40a294c10a360c5c6e4911b0a6a15b444e8acb227e4d7456b43b7815a15f480e4307b1162a6c1be8a58858314749234297803607e4c2b83b70036390c0c982c1052e2b8c4f58ae714a227ec4f5814115c62b0c4918925070242c40b387ed2c9a0d647df8acf14fe4b248c58ab501f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d46bad8f9f2f4d14e6062869d0ed229a43a88a410a721e84246849314c64f342bc8191255a297c8888a6d06ee0c949bb47a1818a1a743b48a690ea2290429c92f70fa2222c3d48d770f424bb49e688bd084e06444248a6314be44442bc837726ee23942388325319229723d4c53909d637ca3b4c4970a3a4bdc92045398a721dcc2d2897114d11d4634e91f5028229a462887730b491ca624b837712e214e429b929b09d64bb238dc3770ee64a6a282c3a11336444424b850526d51c56534871b1336067c14f851b00361c544ed8a5d14c63e1c02a884a8e3729a428d899b14b61c6c53197b110de219c3f188e10036276c52e91c706b2531c9c9812514de4974530471b94b6266c534989d0e2b006c4ed8a5d298e4144530470ba4aa299a35dd68525ea22ec37b87e32e8e40da316c53514bd1806192959282ab15dc0aa453586aa1692282c81f104a210c864953680cb0f9c247851902820194a86432f865e0eb226dc20b04463b2a266c57f2aed131e24c8493169913169ce8aa688630294218907088f75f5c78b8f750d9a3db223bd1711cfd0fee1fd8eff1e0e1af478443fb87f61b1c3608f0e87f71aec78043ad9ebe1b143658f70865f1b0c3668f66816f001c02d80b680370cbc00d426da0f62bba00dc47b260a006c90a83fb14b2059c23b89b3075a07dc1c08273018221ac13696032fbe5e343478ad715965cc455e4477803648541fd930513e6016c5778939126e29644dc90b10ada15ac7f38acb01f221ac5e48e0b15790fee9828595098a0fec1c192cd117e432423d873528420d5c2b580f90ada4c1400d92150b2a016c23b91150c02382c392918f098e2f244f197671491131e28d8a4b2b9622821fdd3050b2a0fec262c19707690fee982801b00b60fec407447b800e4c14520801b242a29c49f6856b01f25e5453695cb13b511de529959513d90fee02d921511b10eb6b5f8a5880374ff400d83ad15e25c149ed8af4875b0fec9ed801b14ae27c428e8af5075a4fb494085290ada21acc628ac9078a2bb440a84a715750fee2ca8b3287670ecc10d82291bdd0ece6e282231ba10ca61158f1283f3085c74c412199ae086c669401ba54e006c1ad8121065207e21c5c38f19d254aa00dc35b0036001c1c583a1013e0d648a88a5a8717006c07c800706b6266cc5d8a40870f1bf43818a8283f363c400381f880370d6c090801b0ade001c3a88a6d284229c2198c77312c90486003835b02410c1e0468afa860b493423086e50c564faa17fced720862caa17ec2cb21a90b3623b8b2a852f3a2c59541f994e22ea4520401b8e52006a078c51d0a32278a00dc00700360a5c003801b01e204861ac8a5a81e3196c17e8777096a07e40a685930a520e3c1988743061a412cc19830531d6006c38d870b01e2172c0c68121214903c62b786f70f1a22cc864856f01e107e600d97ed03f10a5e17f8a6a83f3006c00381f9052e0b3417fc36115010b361b082cc85fb14a483442cd8c5a2a1a14bc9db14d65d9c53841f994820d8452140f1a66e52b44c9401b8a521d0c19884b50e3e5ddc8c7801b0b260e3c0a698eb30660c34286828d00ba076461e82df02624f7a00dc787231623d2003c387003603c402d800715ce001c166838701e2006c492892303f24a9c5b58ae914a216243b9829707f641544f58ab51a1203e472a8fb52162148456181670fda0f0cab08fbf0986131421286f7024a546c834880b09ee4bba14bc007070e07e49538ae900360b345b58a512b1a2b920fcc007059a0e1c00d81f915260a5c6ec98ed15d260f4572936d1176219c40889eb037605b214bc29703f203c416681bb0c6a283a14bc007070e0c1c5728387000e2944549837d02ce1cdc0a282cd03f227ac9ac831d05f905b64e691a2800f0b3400d80f100b607e4003818d1bb24544c768a3d02da2bc457a851b259a22fc86482ff1576342486c8ac882db001c00d81f901e237640c682cd22a228f4c76856f052e34241c5816d0ee620049b6873b028622ec45f88671022432429a831d16460ba437b938e82db001c00d81f901e2376416698ed031a45442b782971a120e2c51e8a9b15e62b2c55e831d2416126c4358249101a183c0b68b68871727cc4f7838b11d90a5e003801b03f203c40c682cd22a20bfa003c3b301e20b3400d829716420d94003805b126624d452b89f107f62aec3e68fe710d6131c82a847a898f131c078801b0766016cc0744c7859a03c400d829716420d941d9805b13e2295c3e68fe710d624d449983fb1576001c8c5847b8a0a133407c43fb81e207e46c443b38ade03c4166829716420d941d992a720aa03e43b48a2b0ee64d5c43590990f4a1a3c43443b38ade0b3414b8b2106ca11ec1fd897b07661da21fdc1f901e20b3414b87a90c6a1a8c37143b38a3a0fea17ec7ef09b6204409282fc852f0a5c00d80f100b6295c0b38af107664a9c57a8735070a131c4f844cda7ba126c56443b3852e006c078805b15e2295c16681f915320df446489f0852f0a5c953904123c24a9cab48768852f0b340fc83af06ca11ec1d9829713dd0ece8a7886b10de3f9c99d8714871713344f242ff837639e4b9e919e859b0b341c382fe859b006c078805b07162a142b7838b059a2a1c3b983b314e64ff44eb43b38716277428e80f10036459439d8a43031a) (q (ReplayFast.packedGroup 6 0x6c52e97fb1482059c2078a672316431a1d2c117055e29a400d8a5d013e037c538842b08e60e92215c117055e29a400d8a5d14e215bc9b688bf219252b44ed43a5948245944ed42af82ea027c9414175813e0e945358a6d02ea29a42d293cd0a761c2a0baca6d13b6045c00d8a5d0e6e146c1d28a6b01be0c741578a41060605d4bfd839314de33a4bf18a5a82eb0e945358303013e037c538817508e50abe0a1831d0e6e5d8cbb090e3257e229440982ae813f045c06f8193031a29a44ed801b1482530cbb1976114ba2294409809f14da1cdc8e392bf055f468c5918b6900c2183c15781cb2b3d027e06f811713b6064c534801b14ba0634520916514e20e8404f918b218e533c53743a5822e037c02d8a6f085629a400d8a5d0a6a0634bac89da82bf43cc5b491a3024a072c30783a502bd14d608b83b5022e037c02d8a6f06b2015408b442b81be0e8e0c9815da9ce0ed208bc1170c5a29a208bca5f022e05745368535085629041d18a6b0942129c5318a611f6e02f41aa96a514de3f9cbcd886b1a650e8e2158a410a6a519447e83a3258a29c458897ef27d910ae29a80df120223f418180d114d62c54215835514de0e8c9628a711622298cbf7849b0caa298452e852f0c66175c3a196c28a6b2994b0d848f092a2984535863306aa4e14537442b8a3a276a1c4c1430e760c644af96d905d9057608b8a5f071229741aa83fd14820c0c53587370636146c53783a314e237fc96698d923da4fa44ed88bb0ad6173c0a187e310220584174948d02b90e8e06f8853239a586a1c4c9db022e165452f80df064a441c520830314d6519428d890111fa47f45388dff259a63648f693e9117a15a429b856d0ad6183c37b884914c6299c33a94b321a21e6c3478a611e36217c5f98a648607037c24a84a1094e2994531911314c1045e2ca8a5f01be0c0c53889db0a3a0f14435886d10de219c3f1838914da441c1928a4106aa29bc08b91fd14b9045e406858501be038c47f88fb0286471c39b91a316462da495f82e90b9e01240128347068a045c257856b2016217453087bd084a435c2158a648713297c4ed851d078a21bc3f1886b1fce0c0c538838914ba42fc32e8a408713297c1708dfb0712296c1aa8a6f0e320ce47e04389853e626c1ae90c714dd0c0e52f88e1060629044ed80df120223f428e83c510d621dc4069099104e61b4347838914ba1a7434a8a6514d64b348b080d109062c54ac88a6d0e6613dc2b08433065a5dd42e590b72f1d0e260a183192e765ed2181d1ad14bd05d62b795aa81bf0e8c538899b0a6a29a40ba8a6109520c0c52e873b0a320e2429c830314ba0e8c53883890e76266c29a8a6902ea2984254851928f61c54535853514d2037c53688fd0ade4b145374715860629741d18a71133614d4534817514c21464622453994ce15aca3d43a38a6a29a40ba8a610a32266c1818a5d074629ac7168a4106f609ec8be80df14da14d452f87a10a0b1f04c7a43a38a0a037c53683a3120223f4bdf86a71c5629bcc0c977d06aa027cb798a5e860714e429a8a690036297c06f8a6d120223f41aa835114de296c181871930ca437a29cc17514c2266c29a8a692f1a21ac84c8a6b1dca14e4520853514d2006c52f80df14da1976c8a94648a7305d4530899b0a6a29a4c5c978c82eb037c536899b0a5e05d44358fe7319a037c536852f0a6a14e452f817510ee209c4cd911107460fac282858f13b6067c4af8a5d029a2f5c286453981be29b444d850581be29b439f8a710e86297429a8a691336141453091ff2f19141606f8a6d0e7e29c43a18a5d07121d0439e873309f2240447e817510d642649b687a7244a29bc3478a6b239218cc36d417581be29b429a8a690746266cbd88a2b0a0a298c53384ad0796430c53540df8a6a29a40ba8a5d0036297ca32853514d205d452e801b01be066c29c98d682eb14d4534851b133605d452093732866298c7f3886b2f1a2fa4b578a6114d62d0c537417581be14d438a94030a6a29a40ba8a7113364d0c52f41758a6a29a406f871514ce28ac43b882713361e8418d97d081bf14e453880df148205d452e899b223a0e4c8888df481bf266c29a8a6917aa05d452e853914e2146c1d18e2d26b2037c5358fe707ca21acb9095a114c505d629c8a710a6a29a41d1899b00361d2c6a28a5f1482288c0ba8a6f095a48f453545398e6a14d4534851b0746266c47e853914ba006c52f836d254a556c88f856d095a29bc5318b1114d514e629a8a690a36266c8d788bf219214e45358c2113b514e629a8a6913365684b578a2b2f1a298c5378a672602298229ac5350ed229b492a809f279a197453887350e16169429c8a5f07863d5418883b48ed314d43d492828cbb16943c383a313365b04535876914da6434344865d04f63c4a3b4c3a32d8229ac29a85a524aa1c2c04f93cd0a775b9429cd4b714c514169ee97572f1a5f14bd88a6714de2984536979b14c50e8e532899b0a7229c44ed876914d21f441d0819f074614ec52043a3933603142828311063229741ca83a28fa3266c534849713b614741e2886b1fce297c00d8a5d286629041c9911d0f43297c1c9809f0e2a29b48c595288ed314e45388a65133603143b480dd0f4234dc3d4d255013d1e861d081951a6d1da6a5f862c8a7329944cd853913b5) (ReplayFast.packedGroup 6 0x8405a80070b8216cc3459429124a00241dd88c30855008605a80070012004400e80210162616449240b58036001c2e085b3121a02d4010868b04fa2462010c00907760efc01040b58012036c1dd8011077e17041de801d0b6650a4058857d1b623eb446e88f90d0a45948b48938804315f422f40179296002600b85c5001216cc0fe87270b760cec49880210c7639347bb402183fa005c004833b016a17142d9872728860e0478c4017816a03fc48c83c901b602d46eb868f01fe5b041bd80090022008400e80171262245448c8939081e557a07fc159296e03fc20f440fa5d241f492243c981b602d46eb83c908720eec2d99679269e215c36c8440816b02d42078910897f27445b2440f83fa642a1d8c00912610cee0fe80090022008400e8017126a24c437e955e816b249400385c10b6607f405a8685000e027c2e0801d04020e2a05ac37b000e16cc0fe80db0022170401083bd003a005c19d83b12e4202d43458b0b07490ec600d80f9127251c4486433b9de2534c49c833b11b90dee0fe893484fb0eec22041fd84fa0ec41bd80090022008400e8017127224c4aaf88f9124a07f400d93f5121907f648881fd212109f61bd91150af60ec41bd800907763d2c942827d1c9603fc46e8939126223e448c84412af619dc138809e87630dec1d880f9081e24e4a6980070022007405889250036243446384bf23fe4f7225fc3bb077e128c7d58918881f63041d8c37b0012036c1d889252a9a231c8e289391262244448a873506da550c45d886706a6027c46e800912623184be0915d12510ec61bd80110042007400b89392abe15ac0048931254a24421bdc0110042007400b837b0762557c4928a2b10ee209c778891112520024498836904f20ea419288dc876316cc2dd80db2d8200248e2863b06f624a449889111c9a50ea1bdc4bf0fd20d94bfd92150022008400e80172abe243447c9917124909f6725921b122103fe08183c8801309f40038009285203fc2e085b30d0e0074207400984fa001c07f8009077617042dd85b30792375c357837b0d0a1184081850486f71604475427d81fe002413e837b221213621bdc9110012036c13e80ff077a36c44948279033237d213ec0ff04fa249448889291232128413c8f0484fb03fc00485c10b6644241e48dd70d064a0c0bac1031b660e9207fc0091de2375c1e494d30d1e02f407f991f2212244446e88f9127224d41bc877302e903fe00494d304fa237407f8911124a0cee00d890d22ca23e213ec8dd01fe249400494d304fa23e207fcef1127100260048925118e03fc6d2990d122a246424f894880130024488835501fe036c1dd833b286a24d219dc33b097a646219dc59501fe369446e833b11ae26a41bd812b308a232a19dc33b12310e3ec12809e8677004400b8021003a557c46e8011002e03fc6d2807b07760cec03483c319650cee07f8da5122909f61bc976317c222fc3d281fd8d1e375a07fc0ff11b9056e3b98bde827f100465640ff918e04fc092815b18aa242407f94bd0012231c09f8911024a056c62a89090e32642a0adc00912220eec25e852909aa646438f835d121104fe0088017027e01ec2978639187504fe00480db077600440108929027e067cc849679026a245403484ab18ed04fe06d83bb0022008400e8017027e642429691eb2cf204d4aaf89191af6245209fc009122224a41dd83bd124a264428e943f10de1f8c6fd890d027e3e7448a413f80220084034910b18ea04fc94e813481ff00240088021013e09f40ad813503fa067c6bc88dd118e00240fe899112522494a1f8871112221dc3eb84ad013e09f406d83bf077a0cec6bf80ff017a1214347822b0da50cee46e8021002e004400e815b2abe04ac4848339118e24a400481fd124a12b40cf81571c0107f6008801d0162027c2e085b302b21a1c1c7415b8b8216cc1dd951d0d0a002404f827d3212056c0cf89511bdd00261dd80110b8200742d980070162002410081fd02b6547434183a483fb07f40049081225e001c00885b30676072419b941d02fe0eba19dc011004204d40fe80092102171419d93052aaa0a741d8438f918e24a4b0c89188013392c1c78007002216ec2d98b2103920cec31a800930f64d4a1c7c0110b76005c1c781d31b4a23a20fecef103fa5fec72541fd803a001c0fe8011016217042d9868507491416003809f002e008400e80111616408c2e085b31de21a1471044db800e0d6c04f4473869e48b2215c5c1003a080411e440f84020e921d8c2a312110e96678823b013d09f613e828104fe23321c5c4db1d4a08647894389853a0b6a1c0d235000e027c139827511a90dee46889a911a64a6446743038462495a11ec23d19ba027a075c0eb01ee2faa157c3151fad0606288856b0b3621dc413886b213220341b9838882eb2f7cbaa41178ee60c6489b824b2561037e38c8fc0813f027c08b8a5e813f027c06f838314e1037e06f8175148206344ed809f06ca1fa4a5f8a6f14d2006c52e95b314b60604a94831514d629b418196aa82eb027c58f809f06ca037c00d8a69032605d45388a3b076105d61c6809e822f045c538836d013d045e08b8a410702027a08bc09f01be0dec1b48a5d0716297a04fc175022e0e941578a69013e276c2078a6f299e1414520440f82ea045c1d282af14d2))) (q (ReplayFast.packedGroup 6 0x1a22345c2070d1502e610380b8847f08fc04f467f8cfe027a33ec67d013d06fe0df809e8ce719cc04f41c7838e027a11ac235013d1a1610386848147028c04f40a98152027a2fac5f5013d1a06340809e92fb0044571826d12fa2bb45538aef13da2724059c0b315d60c9407195bf2ae902ce2968339016527264f68adb158a2a0483c91c5156d25f61aa897c93870534b4b417182e2027a4ddd4f50e42512a136c26d15c625f457789ad11664ef4529835115026354837497d80222a9a459c35515d9045e3b9811711c909b64d688b315c625f40c7826c937353bc04f497d95c600445758047137225f455340ad815a027a4bec57b1fa22bbc52989ed156e553456883250e6a0ddc9cc897d158a23049e388272c96027a4dcc01115c62bac0238a8115de294c4f689b911ce2b6a4dcd54d15a21a749e048b380222b8c57689ad15d62bbc4f6873511664d44a5b89b9154e0c9456296e3156d26e63468ada9167063c4598adb154e1aec52948b3954e5f0c529401195c6005c1d18aef002227b42bd8927074249544598aa315d6145c39a959514a606448a88fd1152a57fc8d7814300420c7496f499bab7e0ea24cac48d1b1a13ac94d499194565ec4bc68adb158a5e6c55b48d991b21daa4c0cadb15ba184c559497b97f6082c1088bdc92eb15ec3cd4971859e0b4426a405586ae01522f9c2231a41171610c8e98877b17141de8f068b8b082c1118ec48b83170411082231a2a34942608cd08b8336841158d0c877b086474f41b7800e0ef2013c0270be606da0afc64b0b9504560af83a313d61704bcb85c5031a2bda004c009022900d6004803482e300240b843b780120eda4b0c0091c6d229e00488a692ab0024c0340d5801203524a8c0092455252e0048d888ea700243a9494980125e124a0c00917c924e600497ae87a300241e8493780122d9a49ac00916ad24c60048bfe8f9f00243e74929801247ea492c0092cc5018e004806292330024b27491580123a02488c00921dd2436004929292130024985490780124d32482c009256d240600490e891ff00247a248fd80123ad247dc0092a6923e60048cfc91eb002451848eb80122fca474c0091ba52386004925891bb00244b048d9801243c246bc0091a69235600490ae91a700244fc48d180123b4a467c0092b75233600491c88f8700243e148cb80124842175c00905d52326004937c80df002403748c780125a22461c0091b0522ce004980c8f3b00243ce48ab8012608a451c009307d2286004922e91370024ba7487380124fca434c0091f2521460048bc8889b0024226482d801256c240ec0092c412056004956e901f00247e6480b8012300a400c00918d91fa60048b188fa3002498847c18012284a3dec00927c91ea6004920e8f4f00249da47a1801247423b4c00923c91c5600490b68e17002483546e98012458a343c009227919de00490e08cbb0024455462d8012228a301c0091f2d17f60048f908b9700242e540238012008a2e2c3a314fe17140038361013d17161d18ae682bf001c04f801b02be0d6cc43415f8b8a170467485fd0036146c39a83650ef21e8c45d84db15320cd40af45fd93e2006cc0845c58b82171400d881c8b8b17042e285fd2912006c52245fdb05e17022e2c01b301d170626d8af48b775a8c56445b59572480c55d45b38ae65a0a0afc14310221f8c433831d02bd16962da96f08a77080c64a45399e0e08ac683453580122882282ce670446391a270c007059a027a100c23d047e080226cc87316b226ea215cbfb041b306c1068ba4883f00245aa86850b8618fc740440f9baa08446f243c9800e3c721dfc3c9077e103c246849716ed103e4ea83c9939e0f2424a849913950f264e789c9095a2dca1dfcb7b105a128c5ba43bda4da027a1ddc795076319dc04f437b86f60d444824389a8f2027a187c74b035206b41ca814d061d0dee1bd890e870306ac0d3961119be027a11bc2371656027a1bfc1ab034e224a1bdc007013e0d5c482433b92ea22ea13ec0090c7e180c8e885cb0dd21e5a11dc73b09c107f62d68a1683031544a314159801206ac943413d800e167a07fc0090036001c38c833716ba254c8c78cbd0bba60fc69a86690c8a02d46c790dd0711036e00489270e321e54b5b983f15b602c4571856b15de27b428b80db15c6006cbdd40db8012249c38c87952d6e60fc56d89ed01622b8c3b38aef154e060454a986506a6027c3358c028167002449387190f2a5adcc1f8adb0a2e02c4571856b0b3621ac84c91b3235e2a52058c0090f2a5adc2bd852d0bf900861bf81430e6e0c748d788bb10220ba414394b11502511437b812500422a9cb658353013d0086a2286f706fe050c39b831d235e22ec40882e9050e52c4540833505b500760a1831d29d1005e0038017013d00460088a80802f0d6c5764011800e0d5c04f4009801200842bf8011003a005c4758929124a24e400d890d016223e4a6988c7235e22fc8648f8911b902c600e8021002e249400d890d001215fc475893927ea0ec200ec0111252244400480210afe0ec409e894b11ba245459c89248023002401083b124aa004402d91070022534c47c40118022170400e82048023004400e80211e9602cc0588677047502c6008801d00423d2c05980b0816b001c058c257013d008649a83551222) (q (ReplayFast.packedGroup 6 0x8c02285348523005414886df0bc60b0c00681c9015a28d2161c0cd019200540dd81c1034e008c0b4859309760c1c0dd83a5020649b2148c647002a034406480cd034e0fd418281bb038607045098023074a0b0c0d886490d6e172c3438677239a0a4416a86f48c93187cb1f4305802a256c00a83f5060a06fc06881a70d6e1b9446981e502fe2ce2323c015175d135e52e845c87eb032406686490c8e046200ac0c9019a069c33a801507ea14a431a84d703820ce401182610ecd14c61a9835b1555135e064867902c6116a1fac0c90cf2058c1fa845b8cae095a1fac675019203340d381c100460b5400a845b08b2040ca4583f509ae52dc29843f5825e0fd22d9caa9155616cc556445b819219e40b1825685ab0b549ff8b0287eb169c298426185aa5e645814015819a005406486790cca59cc130811908a6095a130c0c90cf21994b39817d88b6095a08cc593293a02560d3802311f219c200ac6650bd2069c2b0801521ae18dcb7d83ed0cee570200ac6e90ac2069c00a86d903ca187cac8811911860294064810c802b19e437481a7002a230c05280c9021a043c0eb817d012a3bcc6ae82611cfd02561108ccb049633ba00ac6790bd21ba40e485650ac2069c2c980950cee046406895912522060c522818d07320cac00a8256812b1ba42b285610aba164c82583f5014a032404a94590dc51ba62b08551007a19c6022845e87eb15942b08551034e072401182c303e20bf43ee937b1b6e06c40c142fd834e1ba417e8b0285870b3c1618b02823323a41fa9644822b56d46fa401588b2116c4c180150cca19d408a85b90d461e1208ac6d93166199433a86790ce219dca6486ea802b116422d8983007a199433886d9316624447d7855d08a619d433c8afb0206041ca4581f12a4e181c47486f30dde1bac0928135002a04649d6964106120d9408a841506a62aac55190251559105657883551551045600d811515c90f66b80868a84273af468c82131cbd0cee39e874104db1e8406dc5fd0f350086059801113da00845408aef003620d2010c021016600445768aef13da147400d8c98804302cc00889ed0a3a006c54a814315de03fc575831d00425132059caa715de249c05989ad04da4e7406d89ed0a3a0f6419d86550b362a544368fbf082a22cc25e832d0e3240d455b83531676071451883b91589105628e833b0caa2a543a1832d029a2e1456d83550a522bb4004857f082a48a219dc51d170a15ac2b7856d15b62bb456284d3024a002454a833b235d0026882871f0a5212d40a69777001251b443443d993da1de41bb8a532eda46b4bb194cf0ad615b445f8aed15b62b143d2852909a60f64bcd868f025e2adc2478ad111925cfa06dcaef016609b41bb8aeb13da550c45f90c91176219c39a98312f822bb41a987d90dee15b43ca8681158902ce05980db15020c7c4f640db8166036c575832513d9036e059831106aa036c57640b381662bbc071837717d22bac4c8899a97d3038c704899a9323207c412909921922644c618aec81672b8c577835515da0d4454080b313d9081e10394048b4b081c80c441f840e107a266c2070b490c1e1038306859b081c166409f899a027a5f2cdad013d2f86103949297bf40e404f4035806a027a182c20706090ede1db809e9207240c04f40df840e037a17fc20705fd0a5e103829697bb5b4404f4bdbb04e027a5e8cbd1013d2f4ea47809e8de31bc404f495592aa027a505ca0b013d098e131809e800f001c04f4bc9ad96027a5e1d4cd013d2ee6bf4809e97032e0404f4bb1ac0e027a586c20716192ea61039066971347dc04f49419282027a0ffc20703fd2dee103952e96f3540404f4b77ae7a027a5aac20716a92dd670c809e9067081c4194937926e027a5b9c20717a52dbe103967496d7081cb324b67840e32f25b2c20729ad2d8671c809e96b3081cb154b57840e552a375c2070dd52d3610390dc9687081c9e24b3ba942027a49fc93f013d2ce6b5d809e9213242404f4907920e027a11cc239013d2cd6970809e9203240404f48ff91fe027a599c20723692cae6c5809e91fb23f404f4b27a312027a580cb01013d2c86a52809e8eeb081c3ba4b1f840e4aca27ac20709e925161038944854b081c1524b19840e30ba2dec2070b792c5e1038b6085cf081c1734b0b840e60ea15bc207056d2bee103940e95ef081c78e41b1840e06c2538d35d013d29be684809e94db081c6cc4a6b840e43323fcc2070ff129a681d809e94cf081ca064163840e058a467c8cf013d2996103903091df23bc04f4a63840e4d52530c20722cd297e103902e94bb081c9264a5ba342027a52cc20727d522ae455809e948b081cbd94a41afca027a51ece79013d28d6ba5809e94634f1c04f4a239b52027a510d655013d287e10395d88b3f081c2cf4a17840e52a240ec81d013d205640a809e9427081c96c4a0f840e3faa4fdc207272927e610394ca93b7081caa449d7840e52024ead487013d274610392b4939f081c82649cd840e3fc232ec2070cb9272e1038fec9393081c7e545fd8bfa027a336c66d013d19ae335809e846708cc04f41bd837a027a0e2c1c5013d072610381c8845b08b404f42318462027a057c0af013d08be117809e83f707ec04f40a7814e027a0ddc1bb013d199e333809e8cf319e404f4689840e) (ReplayFast.packedGroup 6 0x15a42904b35ae3a2b7a290c3a1167224440a0804702ee2bc45638ab915ba1fb429083c31f7e383c3c584c295df0e744e5808d205a040c8a5439d873a2734427d45909010e7657796c1073a17461aa8af4873b5b044e58369073a2cd41f583e515de16242e88b8f0e6a49544b0868f1ace22e445d88bf1f7e1fcc4278a571496293c9228a48909f49545ba884e971f0da41ce8aef170b0d545784b758282148cc5a91da81db03b463545d1ae7e2dd435a439da55a153c59a874f07e6272c1d096c10d72631c31a8baf073a590411782030ba12d2e0de823e8d770c94abe8a85302a1aecb8e4b39abd6276259ac09308fd2c0e034849f07864bac65b484f93e627644f889ef13c627a44f29269109d2bbeb60930312c213dc35295169397272c51ad30309ee4bbcbe7847f0ac2273451149cb86aa272a502d8c7166927f637b8a7d14ee083c53c49cb93964ab42a7951b24aa6434aa696c103562bd44d889f115be2b241bb89fd09023ec43258abb20f2243454249fdb21a2b2494189f12a9a26c492a817f13fa2aecb6e8069093e32aa4fed2ad0a9e4954c86938d0c664d3c5098b0093970d54b60954d15e22bd44d8827730ee27c24e1c27730ed16d6af38aca81e716d455e402fa77600ba072c0e501e5266e4cd8223045232224cdcca10436322a090c99b044204824cdc121044e37124c8ced705fe620401f91de930719142ee868a8b6716cc55149618906120427b8a04927b1a04230491992324fbc65b431386262a5a49acc0b181a159a112ccdb1c4208946fa4919a7de317a0afc5fb02bd24461aa8a5691f3121c7ab48f186ee480a459c7192b990c5e18b8a8890d30c8418f89ee80f72994086405380a6443c03d4053809a014a26ecfe710d61fc442495db09ba49f235fc6bf0d8a1b2c7bc46bf9ed21afc7b6425b84b623c46a848518666400a2e8ce5b0ba23d2241ace73049a3b3212ccea31e2a096473e47d98b26270a2fbcefd08023c122e8ce870bee344a015c4010ba200aa198caad15562a7c5528331154103b607780e918c5039607680e481e7355407b80f28e7b1b6449a471f971e3e0237ac6770acd1bce24e8b4a82a305446ea44e38b0e138a377c4a1092a2afa375c68f24011ba628e92428c9328ac53e463b9fe62a1a2e2c6d92689166694193510c7503969f78d5501ca341216ac5e90d09046608c8eed04163ac208cc2230b89017e2cc8095002a069c324863f04fa16043bd81190d62516430286070f2e0b544eb89cb160619c43e181a70382230c02f80228ce30d5c1a98a748c93025474d85310b310b5606482d48b3306ec2cc864782965a841ac8aaa8b7b2a8413c8ad08b332d8404a4315adf2278453a831515110fc608183a485fb16f45734119885a4d9c04a85810ef647c40b58118812b005401080950d1e384c98c427d8bd2169204ac015004224f404a827d15d22ab413c82fd085a435c55e84a71e090bf60108279319509f61f88015004224f404a827d034e16643238aa505fa1acc29a8aa085fb24f4552802101a25cfc216982121ae451417e8a9d015a129c2d295b68c8f0d541f843b78ade165cb3d89e32d5e1f641af97e7076e27ba2ccc599127a16f61aa8aa48b3315f43b980210b3227842de886b213255c43d245bd8ad2153c2cb82c1153a125486b8aa08b335f9c93d8c808a6b12547b643f1802a008449e809504fa2b9c57a8aab07e215f456f869506ee28ac218c86b213261b21f8c27d012a2aac1f8835301590fc613e8015012a00840d382fd15ea2aac34a82791e2d0bf635991450f7636c490383f10b4a23fa13ec93d04fa0bf21d6c2791df909f61a98095154a0254556877904fa025400a81a705fa29741d680ab09e90eb653a8021204e2a842cc849515525474b3b81371b7109f604a8aad0ef209f417ec681015a33e4590427d812a10c455483ad0b0200540d381c103861664068973f085a36c49b384f70a0e09f47de853484fb36c427b842d21ae4d9c0d380a504fa23e417e87dc8b33146c556802123862a849738495117a22fc42490c927ba1664551853710a2217c54e427d8b02069c068973f085a36c49b38fad04fa13dc29ac961023110c62c08015034e1c645b387970efe0fee19c880b0ecd0fd65d2822118350eb62c083ad0d0202b43da43ad8b0216f204ac015012a1acc0c680212632388a197c00700aa0ed204ac18d002a03442168db126ce6084ac082d5012a142472c4307957a1a4c5584305860a2b3c2488ab4860b129c24a8ab085231b5c83f83c481e303c41e2417d9186060a02dc3fb065e1b241d64015802a016c33c80ad19fe043202dc015060a19d402d810d08c2226452e915f02f9016e18281a70cea10c400a82c30522016c083830714ba17bc8e683f50aca1e8448c861f29661924195839887eb0c141838a5d239a19d400a984508a210c42c0805b0232457c3cd87dd0dee36f41a98a89155a2784a228aa8860f0c1433a8291020e160422e8181085e1e6c0d382b705a2231c30f864929650c16298818d052300540d3829085ab02940b5974c8523043c0528290858700f401b810c852356044fe417d80f21f7200ac0c9052219e40b1817d00290a4600a857d05220b0c0818461074a1f74509966a85870a443708a1324d90a4600a857d11de3fe43ee4015819203340d380150522)))) (q (q (ReplayFast.packedGroup 6 0x30c05f8abf04ee5eac5574541881614b406180f301c60e8405f80d7250644240ca85a70a82245c564877306ba0ddc13b88e514f252ec546817f0e860cb44b086a111f51506061840b255a153ca8d91090a822aec1ae835f140a29da2a0c0bf01e6030c06b85a7093e18041d38f048817030c07980bf0816035c2a085a793d227944f183c3093e0e76a518f57012e5a541ce4541818603cc05f85411386169a300c0e300d2127c65b8f3130a607842dac2570469169e5788add158e2ae4b18938a8a83030c07980bf0a82169c56e8b031571169e30080f28a8303cc05f8601158d102e20580c301e615044f18b0f13dd150606180bf0a822b1ca7c8ab88a832e8c079440b818603cc05f8ab1159a2afc4f38ad30786127c0348325081622ecaa1439da6d208f2061c355018508062468d7081874d448e280f3017e2b241008ad5091a030c1ce83771e8d0e760bf8df71ae1030e56a80e30186295a100d35101e6038c1d08377032a02fc29583eb01e6038c899854f1f6221fc9a8817f0a81045e05f8719071e0e74c40838081e703cc956854f022e0ddc88489b10ee602fc4d28201134647bc4d3951b06be0d74502899c8403045c079910913624fdc1ae8339133906161e188f8822f03cc29688790b42153c8849255022e546c1aa89f114ae2b7c1a9984d140a2a1208bc369221214b405f81850402084c3b9830113ce045c249d8c5151d0c06063869d0ea1084e56489f115aa2aec06383c684031e7c2969255017e0d4c31990970dc6199c35b8605060227020c2c87906d2442405f8a4b14ae29343b991ef06ba2924521833927ed03ce05f84930426495430d89110b4e063caa685530b5213ecbe490a1030a0d9410087d32c5e5b743b9879f0b6a03cc8f7888387862b32100d69526d20f741ed85af04011f4e0c78e108b6b16d4560461ba4aa02fc8e5857b238a58c44ec8a4b14aa23dc52495df149e28bc19287351eae220c2438a43149a50e406b88eb1d7a0da4511879704165a2a109c0bf134a26bc462873513260c9430d89b10af647144d19255135258c444183c3133a3ca4a1c9399134e035c4758a230f2e620416882128c37264c19288f124aa26a2249c4932b960de40b7925513d202fc4f2879f07425b6c8e2963113c60f0c1cd8f408927124c55c91c51709124e92a8add017e2b1c1fb83c307420de40b7879f07365c7c7a043c7a7b25d521cec52d217a1e548bc877d119908fe76b823e84e70f1c6ea40bf8c3602fc1398493321a26843e99396817f02fc1ce86bb874214c21cec273017e24c4249839d132e643405f8b2b031e24440a086790af202b490386bb15e2316c56946bb8926265cc8680bf1656063c4888379147a06ec35d4997817e265c4f089cb137e28f44f8835d2d8e27724e5c99713c202fc1af89f0937f09cc4c9499784e602fc00380e1132d26465a48069144d260e5fd820b0432303a477c13505b909ce1398faf09261494505484f815e2d2a1e6c1ab0b6e16fc32283cc8db70e9457d823684e709cc36d87d3832252da139c0e30af209cc2169213109e001c7d7925509ee389cac487d2909f038c42747d393f64dea029c42d0af2014a29fc60f229109ce0718273296e001c0ca427384e6038c0949690892752dc30d853f0742065429f990d017e2e144c188ef0a7e15e489996c1017e0c944c88abb15aa124c062827723261f4c347814327562a624c8c3550a7d260e29f861b017e24c61aa89b092334c5423a48ef8a7e02fcb6d453f817e14fc4f084db13e114fe29f88ef0c3615e489996c113424c8c54e48ef817e001ca5f835b14ad14fe47780bf321a5b0430d85792266136c29f48ef82de186c427c195296d1b6e05f85308c3715e489992550c3602fc2bc921b0a61186e47787dd147914861aa8aba873b02fc2e840ed8dfa2cb202bc057146a148492a80d701da643409b861b14ea2bf41f58db9137e0e7454f461b946a03b4956854f25de5f3c23f40ed80ae148492a80d701d9148600381910a4103b609b872b164a29d457e8dc080af015c2bc898b085a001c7d784f7162d0166554903f1545015e30d80d701da0654941868d131a016402b89a08c4f153cb4d40578c4e023402b9639127e1cac5928c848c4f319ca4d8ce48c3703b40ca8521939a2c5c27b85a880b30164076c007139a2c5c1f9937f109d01664c696c100b203b4290808d2b12098c6d386268a43186c290847e8c3713dc0ca85a8873b127c54e40ed9306264202cc0592bae035c31b81e5073903960728cb7123203b21ceca9f153a268407297ca80b3023402c40d7873a186a02cc0d700b22d8a313d8930a43153c4c5439d8a420e740468579085a2c9c0b192068c372bbc36d89cb24aa0e740d5893114223f6495685510c4e06ac30d852d12624694290823f0dc2192c0af892508822b241ae8a7892630ec451189310dc128468d28521073a5b041b48bd3045e06ec2208b35158e28442da4b63a5de5f3a577c39d011a27e236dc39d011a2bbc50981630db52bbe577822f0dc92bbe2908bd3073903ce0798ab293972d8c1ce4521873a272c8ab85210a560facb3c803f242621fcb4681030d1914861ce852115de0e7404689cb085a36ccbde4aef820602b4509954e8a430e741018e95311e0e744e5808d205a040c34692852506080c1b480bd15de) (q (ReplayFast.packedGroup 6 0x184cb54970880df02cc521806f15060e842ca910680df015c2c88133016601bc4358fe7148642fc4ee406f86f628ac705814714fa29dc53c806f128e2542099c2790166015c1a78a4326de2a0cabf89dc80af02cc5218a8700ae2a040a5813314ee129c34a896a826702cc0a5805715022a1c5218133133a5e041bc94508267052c1af886b0c92015c540814b06be21ac0a38a7902660decbcd83b715090d7e059805715022a1c52184e92f1649a405e919914f504ce0a58a87016604cc521414b80ae2a04543869513ba2a1c0a58a850ee602cc521837927aa1e92184c57b06f614b492a80b122663ebc4fe414b94fe015c5408a8713ba4424ac78a8280af2a1c0598a4306f6059c02b8a7f27da2e1c2b58a8514fa4b14099ca832af22772085c35314e1015e05983a101e6015c071898c80af03cc0618a77017e29e424f80b31486038c1bc8a85249229ec02b925514fa110c1ce40b386be29fc1848a830a365a9c0858a81016629cc1d08133150e46bc45d88672cce1bdc0a5413381660c24541969d14e61cdcb53835f14fe04cc0858a8106f6214c8e682eb14f629e4bf7848928ae0e1e37b879506a60ec2184d6a706be29fc0858a81016629cc1bd83a1258a29f4515886b213246bc1848a8686bf04cc05983a111ce21e48e58a7d0e560c54af08a85070e3cea184d25f029719c41dd4133933a052c1848a7f04ee02cc539836f02162a041bd8133150e5a841d882eb0f2a29f437b925f0a2239bc5414133861204cc53f4309816629cc1b7827706125a820a5c99d04ee02cc539836f029629fc184835f15090c260598a73238a29dc8a989dc8297052c53c899d04ee02cc53997b110ee209c4af89dc829726740858a81017e29fc1af8a85239a2a1c099c0b314e61de458d89dc821702cc53989dd021629fc28e8133213e0f12099c4a1095a129c24a8a7902962672085c3090266042c4ce4133aa9a063c53d848b092204ca184c30914f655344ce82831e090c264ee80b314e60f4453c857908e21a5c4bb830888e327740598a73133a0f4453c82830af2257c40f882310861f54448847087a327740598a7307a226744bc8a8709ca3d7454244e5869e15ec3cc86531d650f4634b89dd016629ccb53857b277a0c26bf08a830a7a29da0a5ca77222629ea099cb5b14f1042e25284ab14f2484c53b40b39fe602cc1d08133033e2a1c1b6810b150204cc0a540b381662a1c8fe96a081670da40a680b3031202f4a23810b150204cc4ce8283236e1a5445e88c1100a209c13781cb2ef658da099c10b150202cc0a68ff3150e0db4099818901a209e434a86b31ddd04ce7f98a8702162a04059814d031e29fc4ee851d0ef20db48db82790d2a563c45f93771506432418887431c1653b4515830914ee29e4b648a7c821718ec059810b14fe030c05f80f314ee038c4ee8493263a01a4919410b821629ec394899d0f3e04cc2448a79012a099e1a98a3c82671de41b6810b14f6277428e88f8821704cc0858a8682670d3c353932082170ddc0a680b30266042c4ce413381a2062c7cd816b0265042ea5d80b3829a0dec1b28395150e042c53b80b314fe099c2728a7b0bae14d445f90c9145629f425a85272b924e1c3a383d11136448229ac7790f461e94aa187330d1e253c54144e586ca0e540858a77016629fc54387792a5a22fc8648649072a2a1c3bc8365021629dc0598a7f0d3a259453c826706f612d429387d92d42133e1e590d1284a133c387842f0b95099e1b28395021629dc0598a7f150e008434a826714f61acc29a426786ca0e540858a77016629fc54391b7117e432445e88910faa0fac0a38a791b6226742568e2f287d051e2b6982c81672a1c1d080c3016609e40a3414b933a09dc0a3c69507421de49bb89dd02960c948848a8282170e5454383a10ef20d941fb810b028e29ecaa6899d04ee060c0598267236e1a54255852d0e8622f49bb8891062228220c1d2550925051e5438779074253e4a968a79117a02fc42480b311c609e44ce894312ee2a0a085c395150e1de41b2814d14fe13940858a7b0d3a54b445e88bf1092432442f85372a21042e1d08a8706f6042c43590992a8646dc5418021028e2674254827706a64cc40a583b10622232c3ca8b1114fa1bdc46f8a7882174ebc1bd978d15f2267453c80d1085a060cac093670216008a272ca7f0a320e54543877906ca164c1bd817b02fe23ec53d84e52d5e28ac57c8e0b150a29f453c8021162a12d4a8c842d0fa113961b28395150e0e843bc8a7f0a3223ec53d817f0b1221ac43690990f461e94272868f2e7e29e42b6849b033e5644212809310ba0d2476148fb891e23e6b59952c91c301cc47087c09107220c558404f8aee013a47bc519222d236643f88d881fb126407e48f1a21a08da189c32106252146311885080ab0154003473189221cc2475d8612351057e0d5815e8c2f185c1bd48cdacb2001a43fd18f06f51f4e0d686ed0b951f3e3bd925f26de1cfc8d541ef84f607ba3a8c5b112491c6e24693608c3754ec52046018cfa24da2d3c7cf00c5150698c802087bb5a549b483dd047d124e06180f3017e102c2a0849313ca278c4f3849f22120f9c38d89f089271504205852d018603cc2d3860109262ac41bb8d8d0e766314545449392425eac249460184ee03ca2d3c0f30a82) (ReplayFast.packedGroup 6 0x47a439f909d20b60eac902925526de1a8c34f8195208e0c442b491c506aa1bdc49989f115322b7c38a8143262602ca09cc0bf0e7e15dc45b985b1a620dec4824071864a146c1b7801c80a30b6c0388051119501c6028820d079a0ad43c38865008a12d49b485ef034e12e425d84ff03761cbc819807103e204d41598b25182e314c6138c410d9618dc51440718ab612ec2a6807112aa118a028c20d056a1e1c4328045096a4da42f781a70ab612e425d854d09e60f8c16481bb17ba19b447f872f0f7a014409c82b3164a305c6238c2718821b3451442c992222192106c3cd056a1e1c25a886526d2069c25c84fd09fe001c10682c911f220dc47494590c190b2643280070592083430c82b5008a17bc0d384b9097613cc49b808700462c7403882cb0c6e057cb3e878b181e2f045c58c3902ae27b2164c00710ca0f3402281a70976083416481f100e2008c04383f48593219452e82c913ae0ad447c967d0f1617c460743cd89fa13cc0ec81d708410ad625a886526d217bc0d3855b0972153427982b5079a0b2c00387050e4e18847d788ff17ca228a165c86505b6297447c82cb0dce250c607470590ca12d49b4855d16410f3643284b526d2069c2ad84bb09e6208c1e6868120e22c744aa43cd89e6219425a93690a9a1c14106966d079a3ebc4668754904713cc15a82db10ca12d42f784b909fe1db43934755833e208a16dc4fd09e607840f18420856b0ad40f182b503c24fc215ac89709fe13cc3b582db0aba15343cd89211856312c62e8755056a06ec59e49218e0a260cb36893685b7219416d89118b3e083216dc2db03764c1a44bc2db097212ec14d8897037623e643288f90419225e432945f2d3212ec16d84b90536260c0dd420d896a2fec4c183e30419186660084b5044618641f18c228e0b13f42799648896f0654a5a819885b730ac25a886526d2157416d85f5000e12dc1d38aaa8dcf088c2f842db90ca297416d8045096a12ec09a461984422e7a2f8c865008a17bc0d384b9097613fc2798c23183e260c4928ba1010e008c97f8b1d0c6e07640af8bed1872518225bc8651222248452e829f07ee12d460b8c0117fa303c37383e3041a2fec25b85f10c4a302c3aa85cf0c32225c382492197fa248460749119222250e4328653008a17bc0d384b9097613fc2798983124a2e6c0438c0700464bfc58e863703b2057c5f38d5918252446329886517fa517c1168910926f24945d0822317352496110822b181d2486117891186862fea159c05712222f141598c2692230ad415f8bbe91f3189425b48cb98ae088c60d48a3833e2f5a432c4fd09e6106c0f2841890bf0acc2384823972608845e544778442074221bc4a1095a26921cfce31133907e65788a99063a27c209ec82303f1006e00d80b5827a02d219ac8231a010b9e0058162854b1d1c432811d05560482132c21b19c106363c78d86816f001c19a81c88037001c00d9881020e2dcc21b83b48037001c4719141007a2c7c00d80b72dae18fc37181d901ff03fc10584771e2d03fe73a8d5104ca3b3a00dc0071196238c32b85e90d120b9c5318007128a1e8407f988116fe00f405c8089163e0a949bc83b522520634240801b242a48ec50084f9294d006e42f801b073d217e3d091291d0903fe003988116fe00f405c8089163e45044a288a301fe2d7438c80df16b203e45a6897d0c7212045be8b5f1ed6217c2608f5291c7080c46ac893000d10de21b88929197001c21b8d94858b0b14b11485f9b3e082c6cb485d82423fbc15144d7943e135a411c221041633ca3afcb6520551d1e16f8d9102411ca68a28a62877f0efc5e746498b1a12d42bb80ba89cb15ec27244e989d219241da421793ea08ac10b8eac8c9313a4a73463b8c8a17a43454589800e0cd45a14537800e0b445a183f889d313a40c980bf000e620429ac59f04ad13a60c980bf000e62041d2800728b21b8205dc9cd148a02ec7274211a4da0844110821b0416370c32b8cd48423377410b821119ae195c6e244438886224a273c16300165e92194c3291a1d1396522879888e742b4319852f210a00e49628b112e1d0486090847180ae29d2090c00702422bdc221c45b071504860038d9b000e08dc11f808713f1045609083b3040604521e8c007163208fa1dbc89314b2095a00ec143075239bc40f8821104a203443387e321920ba43af96af0b9e00721cec3730752207c412909921920d7ea3a90928613286c4db8aff166e2cf20a5c319227104ce05f988080df109c2448375018e13740bb972909da5daa032c6532401015e032899d0166290c060827700ae0d5482f8a85062201bc541958513b901be98f8fe710d61fb47df912714fa28ac1848a7e80cb01bc5408369029629dc1af813300ca29ea099c0b314860e840998a83008e01bc54080572d8206621afc14b14ee02cc521806f1502015c1bd80bd018e29ecb6096472e8a29fc2a7842514f220b42b68af9150a139c435414b8166290c1d081331506441c8e296a6826702cc1b4806f1502015c521837b08e629ec063813314ee2354b53413380de2a04032c9dd0166290c03283c714fe02fc53c406f80ae0d3c0598a4306f604cc347806f14fe0d54542857b2f7244cc3cc86f713ba29dc329863f02962a0c296870b24aa3ebc3558a7d14f2480453d414b864a))) (q (q (ReplayFast.packedGroup 6 0x525a14dc51d21ed0a5e28e851b13dd08d63a185292efd07a625086f281bf0a6c06f82b303d25f3c2dd41e9800e08d42dd810303d1037e19c80df056617c414b8b5716aa29ac2668873274a07ac036807301a2160a2ddc29b06720acc09185bb0be217148938719322a2f7c59d45f1867218d435198b31219171619c96b72a3d16ee14d812305660ce405683810b6a240c009800b0032160c61f81eb115655542e287812992229c6d84583a4e20e540a6862c853706ec19c80df034e0704450853083d30ce414d873f00b2164c06680c91b6620ac0f481a7038206ec02f80230f82037c25d81690f5a0fa42c141e9867207a408085b485370c3c1998395265605343e088dd288e23840c480d12a8a0a6c0e082b310e5162633a801a8a6f1acc7b644ff80a632da267c527099e0f2c30e978689cb059c52344e1906a091c1208e90898f29442508a4a862f21a4554832313c10c4e18983171551130e253824888c72a245548fc31539107e13c8aec87eb048454043d78442088c69342d781e626ca151c2d705462a02048c091191d0f3635f8f131e2e1af478241718af614b472b80b10e1205c21d6c6410f090eae11a9583047d0e465538a9f09162a821c6c4c716a212ac5a443378c7e1a1a180c38d06010c2e25a842d2a32546c3e842ddb0ca17f216dc2a305ae048204cc9a101322a7a16cce65044e347a15bc7430a5a1db2109c6870f6108366f4872a836f0b6409040e18ca64b72031c0e100c616241fc406380c613820c9c03d016d05e6b36838a80c703840038059003602fc2bc81792f722d5c0db81930756018c51d85e70bd20f5caf08faf09f21ecc2b0845f14da0a74b7b82dc836f52dc00d4179803602fc07085e500c6539c0704063800e628c1d584cd0b4a018a070c0e109f205e47d7801a82f32dfc07084f9000e05e47d7988082f3016400380e10e8a05e41d284e50ff219240db417989c203840bc857916fe13fc003859101760ebc3d583a51f061b6a0bcc0e1000e2dfcc4097b90e8a01641d783a51c9e2bdc324887b02f106deafa87272cb217b411e40e181c208340c994b7003616bc46681b6841b083407085af119a16c400380590b220ebc11b83a513060e442f68afb0bde29b414e98812f72512c0bc8579069e3e0a106c0070b3e038400d92130bba17a494485b481c313a4070413993ee264a070c1390af60164ae7801b24261fac070923b000e167c90a877b297e1644106821315f6095a109cbe112f61d7a106c013283649c40f84139800e164409c8b7f075e0e4410694590f5a0e944c186db310215e47c1420d80b21ec45b58781069e0e9436d8a6d053a49540bcd4c927f104e634285a50f061ec208bc33927a5016608b8139041a016439f852d02f2084c74192ad0aa215e49b782b70e1a1c743d3812305a20b243b69345074a20bcadf8d5d1bee0d54af942c99262268215bc2131d0605e432342138a5a168402c855125824dba0bcc20d00b21cfc2968007100205e4a89841e82f3001c106852d161a52fc08b81390e7e164427083a513061b6c2f6853731022d94044876d0c4615e437a4117a4aa0e8c29680591f5e05e45a281390e7e045c0c7954d1f6615449b78e3b03fa1cbc09182d10eda4d141c581ba82470acc47841178a5a01647d78179168a04e4106873f0592045c2d0854f0aa2154c9b3936f0d561aa438a8137072e23c4bcc8213074a00f415b80a30046203c091421391e25a646d9810d08fe1424185411785920d940bc852d1f5e016408b8212859314b402c8faf02f22d1409c820d20b61fa4a94878305a223c2109c9ed13c227944ec89f128b6279a08bc52d00b23ebc0bc8b4502721bdc39f92830b4215442b4936f05b61a3c08b82c91496294c1098a56859307f471d868f168a1cfc0a09557066e2b6c56882c90a2e5c541f287ed1f7e130c1e08f9d0832041c0af83a4866f084c56a85bb284d084e32c8f131ed2122c2de41179d820cdc109811707ea0f341d68ac487eb16f477e43cd879a0f9c7e482c8879b516c55b4117822e5d543f88849079a220c1e3958b156d0f36b9a8ac4866f29345258a4914a6295cc6e8a4e82f314b47d78139041a016439f877b0af620043c9921726e21c249de95cf14c605c40bc8333072d0b6e5238a9f154e278455081410597109c063848b262d0b265298ac515a20504b8a80c7084e246215ac84908e904e69a591732f72083402c852d0672078c311862f06662454159880b21b60a5400c86b502710ace325863f046d08361bd81ab034e01642968cfb027308dc7d78b44822f5834aef80c71105016602c852d02720acc3e789b1323e2aac08b820c85674424499411780b21cfc29687cf022e26c443c96ff255908361bd87cf2d4104e63c380590e7e14b40598879323e168410485512d1e04e408bc32d0ed102ce1aa835b000e268202cc059074214b48848209022e5a8202cc059016604e61ac8120816701643c380b3297e0824296811786721da2059c0e30166065494140b381c602fc059405981c602fc296805906f61f3c55580b3800e006c58698810749016602c813901c614b408b8aab066e185c3b4405981c61cfc3a791c5240a44cc84e91e90aa2416c9b783ab0d461a7c0ca90470166083402c8aaa841b082438a405982422a244f0945300b102ce899855101c6) (ReplayFast.packedGroup 6 0x2a9a1d7c7150ecd0e8e1d783a2885707940f08b4083eb525415e82bf03ea088466643b59fde1d8a1d7c2bd057637021d1ce6d057e364a1abc12106f60e5c1ab8334872f001c323439381260e9219ac3b131290cbe00380691322480451242e78376573216ac35306a20e3c09042ab800e2a7a0fcc8c9286e1ca40d8c6f51ffa5cfa0c8c4a1094e2aba0bcc305156e2b442478ae28273001c2f840ff800e0e6a07cc2570b3e0ca205ac1a703561b6a00fc59112de1ec47ff8686801f1dec0d6800f003e069c1bd892d0e3244a4477409b8d521aac4634089800e0e5a00bc8df057e4a62003c0170746001a008cd9b0599001e008800719ce004400382cd0406004446a40638ece1db43a087148023005c05a803d0e0a018c00385950b1a026cc4b81c3076a0644b3689fb15f66204044808524aa15e490980bf299203e45bd83e1002205e47d780ff09e602740cb8335027236fcab3815718f105e60038179016b018c00b80b50361018e03180168363001c1d289cd0e0a1654c4b83b5032206c4008883300b607642e2808d312506c61d286e505ae0aac0f280e4832f159c3c78b32832715e47d7842d0a4a4dea07fc1a704fa1acc3dd925b0c0502de16a88370c82190c5cc842b0acd01562668ca0802f005c003801b87161fe41944017800e167c0038893016e015400d827d08f6005a05bc055000e298405b8257112600f419781d914ce03fa05bc055000e080c0b18ce7011a079408680e509b626c200dc5e9000e1b8c00d80b70326002c50782568037006c02a80070b3e095c22c81972916136c3378aba832f001c1da8257034e2bec0cb800704ae2dbc371930503ee3abc93881f12836136c4a581f880ab006c2c080071752015427a82e70885015600d8581000e2ea40d3867b0cd216241fd859f04ae114c00382570b022ea40d3870900aa0ebc19784e90e1e06c423d84e1004106c6003860703e2041c0d883930dea1aca387c5b90f7a17fc2fd87eb08fa0c1401047098b021e8438387110f2d1c1e3d0860322dd0e4e1c981968e0b01541d747018e022aa2038c73700e11c063098a9c8c4314bc31090288deb10b4bb446db91261b6a379cc3f2aa90bee17b82fb05b51bae2a08f4c8dcf49d455146db8d0208da1b9c31906e649ca35fc6f70e4a221456e46ad89d219263248403192e082c653466f89d2192420086619e1a082c76346499dfa082c75e44e99e0a082c76142d7817e13a416b96c10c92471474189a30ca6269446289a705d624a437589a885af0b5c4d04649926213a44d0462f865258cc1c5462d847e08dc09180872f5117562ea866110e917e698a9714874309dc8c940b3a4260274c8691451fc900b605989b10ef626ac4c9835100ae44a44d4802d2e162662016c77b0742067c1a88057225226a425789ab06a62c844d2856d132635144cf8367005a0e3c4b989ac805b264c1d0819f1a8a267c18c8057135614742c289af0e6e166c00e886b10de06ec406885910ce1f8cadf8dd516d217e4a7f91c720161ae40164623935a24c407989b300b202fc4d2899306320b8446283a10f3a47141759631067a58147944619828609e44af836f22fd17c61a88470854f38fc1538ed4897312e44bd81ab0c8a172a2e0c675076200f405c80850b12195c5c89881034e19bc0288637291601e47388d6514be0fb43d042119af231f46f341c9807a07242d7820704210aae4e6808d1426624a0dbc2ab036d1386343923a84b3138412c43f9894a128c57143d1a6c62be21e4d7c515710ede36e805b00410e7e3658df486c300a438f43098dca1b84580815e857322a43d38fce856f16e42d887a10be908a6a9e97c7075105c619981370ff605c20aec4f9272104de19982b681db2bd42498aaa8137057492a809b000e03b41e483b681db001c67388e301da0e8c00382ff047e08dc00598810af20f446a3967281db04dc07c81910746001c15c82ff047e08a43ca8033007e62044cd857923be484c95680ed0e0e364215cc01b242615e400388930036001c101948302c5085e32286848137001c04d8b43026e018c2ca84e9002217c404d85ed0bd2178c0038b430b5a0e8c15c80f931020fe410b42b98572018c2ca84e9002217c404d85ed0bd21e542f1800714ba2d0c2d785ad0746477c90986ad1fbe274c003828101f20c2454186fd165e28fc59f4309947204ac6be42b980c6165427480110be2026c2f685e90f2a178c0038a5d168616bc2d683a3032203e4184988123be484c3568b7b05710c26003809b168603e42f685e914ba170215ccfdf13a631e40768a390e061c045b840ed81da0c2210bc795042e0d8459e89b505722cc21b0c39f1a45085e3ca83610e02085c8248fde86c30d8457845f1813617b42d885af06f6235a04dc09b003615e42d084f3000e16342f88892813716bc003809b1dae001a231caa508c62a9a1ebc35315510ca61eb83288c2f4e8c54a460d9eb61b247ac43fb8cd22d9c38c83fa827f04fc65b8f3d080a3d0a09fc13f1952101c79f413f880604fa2f8c0bb000d17162e28cc1045633aa2e2ccc91aad16ee38787210b9514161108c64899b088c1158c628107020c4fd80cd00450cd619a820b1ab6354c2608d2e866b352c6a784c11a5904f609e833484535874114850484ab00dc50f4025804a0952102c2050d6a)) (q (ReplayFast.packedGroup 6 0x23f43d38711000e278454f8aa7138a29d204cd255000e47f400b8059030e57c42bd87eb013217c425797b91d061dec00b8059030e15ec3f591fd0b2204bc28f92310dee0734309861713da1cdcb338143113a229489f87e715a21384aa68622839b312c7999583058e3b1c1a18f22813304bc56d8a91130227a46268c49129a31841f389a92a9a2b3200bc77b025e005c8e58a2306a6001c74186532f721bdc3bd8a2305ae01948e680991546210454f4017800e1e1c00b80f1155261141ab4017802e01963bd912906f60baa00bc52123fa04bc032849b002e2a8c54883530e6e0c6c1dd86f7162501968e682ab122e0d441a9805707620eeca1c871111521b8200bc1cd000e019400b847080cb001c48785a70d1e1a8c34f86a7118e0ae403287948b4f001c487892922461e52290c007025e47f45498aa50e6e248c17591cd1586147c18d8ad906a2015ca1c835307620eec37b8711041e22a47df889f25ba1d721c7c8d102710e1618d911886d70c946674349a46227b46678a948573001c550428d838a08fa02fc0070ade165c4388891094e1a3c28c84bf17ee1b4c1558653015a017c11f41f7874a16d42f48682830f0d54078c12f01e2061c5788ae523fa3a0c54b865313de07dc4d7818f296e55344c4868d158e2b4c347920115b907debdc86f709c21f841a993291f7e2d843928ac7041e2b720c3c12f00b22b9cc8a83691526061c4d5827722a627aa0c3d37101be04e2078c0f115e204bc8fe8369030e24b48e682eb158e2b740e6c49b11be1bdc3ca83bb03ee09c42cf8e9c830f2a5c0978aeb094e09e4998831913dd03c6003812f0e7e03c40c3893313e22a641b4814d072a0dac20f8aed094e382c998887706220c7c3eb932b187e11c41a981cd03760a3414885b5012e5b3440a89b0852325240058204830f001c097851911d664549b881871522277c54a95f10d1e15ac253827918fe4cc4307831121724ea2078c00706ce0b84097851901e20ae419a831106320c544f6871912a6129c13c87670ca6183c1484335800e4dc43bd836706a211c438c87970ad2166c43b88270752037cadf42b9883e27c457683191da103c61b3818713e20c640a189f106ae1cfc09785190b2a4774016866315aa123c078933110de09c43f18b8114de18d419c83e902c20f6cba841878c060d5a097c349025e0e140c3874f06aa0ae20c3cab9069214841a48385122616bc1758ab3066a29248fe8a8b06361cdc8e68aaf0ae2061c1a883f50f3a50e455a835314420eec2a786f70e22515c45485a71d1d0dae1ab8395065a1ea219ac187156e16bc1a48335156a0e3c1b589a313c6580ca678fa515622aecbdf8ab8871f0e3c1a48335156a16bc8e68853156201bc55743358b5e061c1a4891324aa278c5598355309a0cd22d7c12f15790e160c38ab6866b0fd43ce8aba8297052c94643058dee25d216ac1bb116507e61b586e8830f07e44d18305156a0d240c38a8b06de52bc55c82d50a41061e19a8a49060a2ad40fc89a3025e0d2455e8395071e485c55c89e3064a0da40c3433583f2268c1828ab5095a0d2419a8ab905aa2aecbab886b1fce03041ba975513c50cd618281f91346360455a4305800e0c140b781f90b5e263455d430594920d240978abd00b22ae40fc89a305060da42d78abb2f7247f437b8a8b1cde148c4f141f9871e07e455c82d5869204bc55e82d5149264545458059156a449c5598a2b10ee209cb4989e285ab04bc1a48abd00b22ad48938ab3145621ac7f390bf13c507e61a481f9149209e4abf89e283f30e3c1a491cb156a146c4f1832505aa0f1443b882703f10b560038ab5025e2af43bd8591060a06445388e1304d307fc02f86da83f30d2413c936a825f0e3c0978ab50af609a48a5413186a20fd2097c38505aa46e41a489e305aa1c7c5588913071e0cd438c86b90a3a1e7c0788a2b0b363e240c88ab30ad2268cbaf812f14e204c40fc89388e3f1254c37909b25190cd61a48595066a2ae216ac3490b2a0cd455c8ab706920b541c745af86aa0d221e4c00707310e3e2908348870f0ea44b1937681631c6443f80b084d30d24134838703062ada134c00713c606640cf8349156a0e1428e835506a62aec1348a8b0caa15b45188aae84d30d2419a8ab9071e2adc55a826914e22abc8dc8146870f0d24b86834913c60e1c52490bf0fea23048db4387870e2ae41a48779031e268c14188e5151663542904387869261dcae582831492063c4d14385ae1a0d220add341070a056a1a5c719067202c21a4c0071539071e2d7867d038e23c219ac9e3156a550caad88bb10ce1cd4c3b95730d9a0cd455b8abb2a8622ec433873513c60e1cbe0433592fe2ad2186c1bb03e50c1e1bb827730d10ae64898abb157a2ae41a9833484d32ac455b830710d61c7c55e886d10060d5455d93ab0d1e1dec1ca874b156e244c0a68ab106a65c34c32832b037607f4186874d04f20da40e582b9120e09a436d8ab306960d246ce8aae860f2ad40bc8521156e0f249ee8ab31226164c5589915157a0c1c3bc8965155e0024b86471fa13261ba387c007033d0de64d795791325066e003816f03360de43cf80ff1c191c16bc68e0b118a4b144d6460386a60e3a2e2c1450a3a0c645cb458984f2429a270c1431075023e44c808e89b7001c5554443800e) (ReplayFast.packedGroup 6 0x2a9c09789a1095656fc4f0800f1556005c02c8aa90c261964b7286d7154605544474099800e005cb6080bf003e0164007812f15562aa454f8aa101e22a2404c88e71342278403492bf0fbe210caf988808133001c55487372ad62a8c584814313c1007e1aa801f030e005c007812f153227c404c8f2b1361026604c8aed06d2318204cd6c127562b5434783a113e1007e0078355003e061c1b3812f002e02645768185136231844f84185825e184c56f84af2a9a2b542c383e7129a27c204cc00f06aa007c56f8017025e02fcb608ac915aa0f740c2401f86aa003c00b812f0d1a0d9c0c789b112ae27c200bc007001e005c238801f00cf0d6426d401f800e17c400bc00703d2005c007812f0a620bf40dd85850a3209a451e801f06ca2c045e883df00ce05fc04c818706aa48c454c89f115922be439b8143003a126c2b6886b10de3aa47c2880d10ce1f8c2028b692016092c5d94099800e005c0f4800f0a6209a400f8365037628f417e812f09b62a244f082ab0ade126c90e886b10da21bc4068fbf10ce1f8c0ff80990e7e0ce41f483b9154507fe5b491a324724afa033c007001e07a400b853104d206ec51e82fd025e2d1c03383390132082426d81ff05560ae4144950f084e1a3ca8242098a3216141aa8209153227c45648ad5068e0d1439b8143084e15b41f38bd510c10a260038585025e136c54489e103fe0aac15c950f07ce21ac42c8843183243d462c420986aa2a644f88ac915aa0dac8ba95da80cf001c00781e9002e14c41348bd1037628f4104806717e22f4a104c1230db24c92033c1e92b02555409a90570132017c7198ee6803f001c00785310376005c1348a3d041207a4097828b12ba0264003806705fa146400f8355153227c45648ad51096576a033c00705fa14642c2829f0622007c1aa8a9913e22b2456a87370286576c24d856d16260f9c7c2886b10de092442c80670fc6184425784b10966119c6fd401f89b6007c15582b92a1e0f9c435884324fa142c9af4269800e003c17e820903d2005c097826905160264144800705fa0d544988a99298e27c2144ca8905122682145c3390f5109a600382691342003c29881bb002e0a2c04c86350672067c9448bd319c90a2e003800f05fa04bc0f48a890513531c4f04269800e0d94097800f05fa07a40c383551532619c4d841ff800e5af4155405f800e48c402f41e9802e03c600780f082f306ec467823681e3001c1ca830f029a14c4323832b0e9a06ec5c0828f0de2172a04cc007030e2aa200fc0070952123c4d0895d0571005e003800f025e007c0c3835505fa2bb42538613002e2a649d5868f1c1621c4448841f0da9017e544831d13c1007e0038099001e136c221812f06b60bf432385190ade129c92388711122017cadf817901e2143c00f83110672118a078c0070d1e037c1728aa8803f001c0978443001e0bf425384db0a32491c43688af0ade1ddc1ad86470132017cadf81790f1a1bdc0dd88711122143ca7985b90b7e57bc478860f3092384c00f405f800e003c32384db06b604bc04c82fd0376110c2538519248e21c4448886d115e15bc3bb80f11342017c28781790dae1e3430787010dee0ce417841798ca619645d880ad055503c6003812f001e136c04c82fd0886129c28c924710e2224443588430412191c1ad8591123e0ae40bc850f090613dc28484fd07e65364078812f0886129c26d85190556612c25f4179800e129c34786a90d56476436a8aa90c1e0ce41d740f1800e04bc253800f09b61464923886b1086247c15c886f107213dc28383e507e603c4206860f0e020ce4a15876b0e1a1e9c19c842d0376143cb2081ea81e3001c03489e08133001c221809901a2268413d800f05fa001c00784db01a2268405e812f2f3e21dc3eb972f13c1026600380bd001e136c221812f02f20ae4398884310d6543c17e401f888605e49ad82b8802f1cdc1c2400f800e005c3bd812f208e003c475857f225202642388a0306a2001c544844315520a243098f22801f001c00b801f0ef61e1c2c8826901e2003c22189a104f607a41558b6103fe57120f4c00709b204bc21c963103d23d5a134c0070ef6411c00b801f025e1d3c134828b0c2626045718295158a2be446f929910d61bdc1a984c5024a20345e4828706910a563bd916f06a61a02145c74f013204bc28f835316c258c47ac925118622294864828b15862b14bf7859685170f0c57c8ad884d3005c3a780990ef6164409784430c2609a48b7868103fe1982134c12f2c620aac7ac81e987862a8a04cc77b0ff65a1a007c0070ef61e1c078801f15524dbc00b868f04d20264354800f0d5623d4221828b0e7e1c2c30082ab03d2411c17586b50032037c14a42eb81a23c146b882451d850a2e58682752b8909a6003877b0b2209a45b04099800e0ae4221812f2c620aac4b4818516a5007e003805901322aa48e580070132016492a8aa32f723a0c2f280170af61fac3bd8591025e26840e6801f065e2d8433481ff0d0e0bac91d872d0e0e181c12b8b7b05150cbe003838d1d06194c2bd877b0b2204bc981914b09e613e4896923b02f61a3c2b3832f2dda506c65b41cd800e243a00fc00713425ee474185e50af61dec0e6859f05d61e9c4c4926702f6007a175c711142e116c36d41cd95465ee474185e516c2))))) (q (q (q (ReplayFast.packedGroup 6 0x8240378ad3011e013cb6080fc80a71d2c0a691f8809f01d44d78aeb13de023c0378ad305e2013c909812f0956014a027c20900de2b4c04789ef15d609e403a89af158e12940598a55009e4d447dc817f1e8d013e4f78aeb00ea26bc56384a5025e01a465b8209011e27bc575827900ea26bc56384a5016629540078af3025e013c56e92bb2b51013e34a812f094a09e48c3804f024a1cccbd688bb117a4b443ea889125863fa2059c00702de0dd4060819510fa4d44034812e80eb0824575827913de023c0378ad32a9a29541ba80b30a5603749a880752265037690c8fb72e62040c05e81050d1e3c94baa95870ca61fc430786d08167082457580dd15e601bc569808f2a9a2954950831104f204bc92a80f1158e10b4a5b8faf0166027427b914508fe313c082881b03e103c624e8f0481bb001c1048aeb04f2023c097925515ba0374563849d07863d5cb18841481bb08240378ad3011e553452a83750af210b4a5b8faf01e2027427984f700ae11fc08181931de60704b3485b48137193c15f820e811f023c5758ae504120da4137809b14aa4ca406e8add145621ac7f387cd13dd037610480dd27da2bcc3bd835306d21c944f785f530061ba206ec20906a60da40378ad30ada2b1c53889ef135e12b4374409b800e023c5758ae500de2b4c1eb809b15e646dc45f90c9028e382c5158ac7025e2b7434095088137001c1048ae5011e2bac99483d700de2b4c496800f0ef60374438889101362b1c07d93ab152e25cc4f740fb95ca023c5758ac7094201bc569820904f224b434786ab0d521b4c463926a81371decb98809b0be903760a38b21158d023e003820906d2023c52a806f15a6037406889af04ee02f457280fb15ba24b4515835510d621dc57883d72652426441387d707620ea40858af330da1a3c0aa812f2e5e27ba0aac06f15a60824b98938d158e153c2b084a30f365b3c35f815713dd042e007923d0bae50e434340dd95ca03ec56e808f14aa01bc56980dd15e628ac437883910d6426410483770d7201bc569892f125661b48b0868f0d321a6c2758739034a5cfc0978ac711be23dc2e7886281f7001c10483d726520d545788725077503767e3800e811f082406e8add011e01945c2408f95ca0824579819b27da01bc56982090ade15b404740dd82de2b940ff8ae5145621b441f886b1fce15ac0378ad301ba2bc49e480bd2e8a3f1c563812f2c8e126c1e188df084a640a06ec06f15a624b491e882d0a0e153c8b4408f958e042c578406f841211a404780dd15ca0554575806f01f505561ba80c7092a1a5cb918177069a5ca427685452ed501be10480dd15ca023c0378ac7239a2e1206ec08f08d2037407dd6e115e60386180854705690376104808f06ea031c06e8aeb13de0504baa81550fe204bc42492132b162b1a06ec0e101ba1a3c104808f06ea031c05f8ac7273e21343fa975513dd038692a80dd0d1e08240478375018e05bc23480e115d602fc5638427091a121c4d7812f0a5627bcbaa87f1109201e423a83e50836558c5e3916a81bb0374575820904f21a5c78180e18916124414540dd811e031c05f8ac724aa109c56e857101ba04bc1f3848711020f0c2898845108e20fc41c844501c2102206ec0bf158e44cc2a887b12dfa023c063816f08d226bc06e8200811f11a452a808f2dc2003c34b8aeb0d1e24b40ae8af1125259aa047c08f15ca082452a846901f62bac24a8537170a2b9424a82eb158e08241b4827913de25cc54b83951dd10bae1048581092a11b42c486532b9d03ee0478ae501f60bac563848904de08244968f6d06a64ca4351869f061f231c1dd42f186d20822175d1cd04df2bc40aec355041103ee1048a55011e03ec5728af306ee46fc563826f02ba61b2137c92d0ade15ac57884cf15b9057645f90c915ca0a5c2cd40fb95ca0824097801f091e1464579837711f65ab41e2408f8412295404780fb003e03f60c18af281f703ec05f8ac70412030c8e28af315e24d441349255031e2a5c56e89ef135e0dbc0a194530a2e0c6413b80c500ae4e7c41e8847109a1f8c403816104de01840e58637127d03ee05f8ac7091a121c4d797c9025d023e575808f031e03ec2458491158e486409740fb811e063c2348e172f92003a047caeb0b2611a410489af09320c3c426884305d61f5c445808f003e0bc2047c5790932031413c84690a56162436a80fd01f6194c3078061012e10840ae8d75011e142427e965a861f2bac4d78499018a61c49cf828a85e3082457582790d663c0a175c9af15d62b1c10480c523762bc442488bd1086222c2c486531d065f3215ac0c7060224745f185430fe213ac15a428f818e13749e440759f72495403a81052d1901d629583eb00ea106c022803f079e0f542a7857b271a547c11f408f8af214ac2108d6f1aea023a029c0e3025e014c458428b958e0a26909812e84d3003c8998551208d08260038aa883ff2bcc5c68a54830f10b40c2d38d025d05562fc8df881e352dc02c89ef031e295402c9255309a2b72023c007008d005e0dd8646801f001c097800f002e016400f8099154e2aac554861313c203c455084910b921a5c4d0853d031e2a24c3a88e7220238ec0fe956b0e4e3d8a078c007003e278404c8aa7002e04bcaa689a1095601a407884ff153d03c6003801f0132) (q (ReplayFast.packedGroup 6 0x50c0278737052e453c927886b1546203482882e9038e0aaa00ac0e7002a485c08c835512650056027829700be00540d481ab1216236c39b83670486007200ac0e7009e017c14b895d071e0afc1aa819b15aa071c564801504cd071e2c2856d0912109caed8c2d1755066e14b804f06aa2b5454c89f10e6e050c1748813219228acaed8adf20a22b2208cc357240a1c7446940e78886035c57180e90042046490b8aeb0a36039c562856d0ef6249c2cd886b1fce210c0cd87b90d1e083c529908306a213b41fa935f30ca2b443d38353038d083e01080e923fa066e06b80e7158a2b8c2b680e90042046490b8aeb0a36166c43787e310ce21ac406844301c62a541fe83672cce30c452985cf001e0fdc4f698db257e00945b4411988860d940738ac501ae2b8c2b680e90042038c08c8a53001e0e541fb8a9513da050c18c851d0b360cd4435886f15d6203443387e316d2468c619904f2cce173c012411986ca039c56280d715c615b40b3908b13d9035e221802101d215ec899812f13da035c52997b90dee039c56290bf0fda3efc107925515b503b674197b90bca44b419b926681d32bb41aa844281cf110c0108355052a2bb206bd7e1001d0236646808d01d203d46ae408d81ce35c2026cad51f52295a01bc19b0aea0aaa00bc0ed006e005c35088f0802f005c16b8347023200dc0728b9d0749005e1a38119002e15dc2bd8037175e0e9408680d7011a27e40264347806e33fa08cc347017e450400b954d0af600dcb6080ff04be04640e44347817e620400b857b0391001e00384e4862f001c18b4313800e0c4a1a2c007096d0d0e0038390867b001c2384331800e0cc2197c00713150c760038b38862b001c3384301800e16f217fc0072c490bf600382fc85f7001c18a42f1800e1d4a177c00726e90bae003910685c7001c50642c9800e5022161c0072ad50afe00395f0856b001cadf42a1800e2bf2145c007172109be00382ee8333001c0cc4195800e06520cec00703390986003833c8403001c5a741ff800e2a920cfc007151105d600389a08203001c59440d3800e291a00bc017006e1b92026c1bb0099005e05f80d3020210d400b82d703ca41dc0724017800e034c08085610ab602fc2f181a70b1a2c540f282c3021a1dd4484801682034aac23f40d3806e03b48a5817501da452c05f8037000e06540698db320ee0e92076c0370dc102ee25d80bb04590136003804f02425b040768aa32286070201bc007006e1b640808961009a05fc9b2404d809a00dc36c857b017e61f492a96950ca65b0431a8133027a02fc2058ae12b7a3d0209ec0070b65013601b86d9020261f44b085dd0b4213dc977813d009a04140f392e30c3e07940cf41c59e82100c7a3419f8e8e1f4c16d413d800e00dc36c85a109ee11f42b084f302022584b60858d2b06067caa68103160e16d409e83b1002d067e2c680370b4213cc36c84f708fa1584ac192ad30fa4954b60800705ae194c05f819f2ae216cc2059635195d067e1d8988104ad04ce0039570820316a48a584f7270100de01b86e3020204cc2a7819f03da221c93882f703e5067e00381330af6154401b947702021b8c352863f017e4954b6085e92dae172c345839b0732191caa692f9038a098416b80d501c904ce00381012d820e6c099914b020200dc05f954d02fe0b5c0729881046504ce01b92550dc6168427b81010d4a5b040f69517000e5b0405f85b507360e64aa6904505f5040605f80372b0e4954b4a812f027e001cb609570806f00dc0808033017e19cc09981070b5202e427b8c24806f02fc0cf80370ce649549a781ff28361b8c35a85b483ff00dc1d881c9800e005a01bc0bf039207fc0d380370dc618fc352865d04021a2a0ffc1c9017e1b8c31f81ff0b6907262f48d9a833f067c2f48d9b0ce5067e05f92550ca65b040e481a7006e1b8c31f86a50b960804345819f09262bd40dd96ee833f1b8c352868f033d08060d383b109ea1df42bd88c70f2d067e0d385cb24aa5b040cf92ad0a5a15443a8842a83ff069434541c9800e495405f934f2772018432996c1032604144b08b15070216d4347863f01ae0694345819f120214b43b6876506221c5409080ed0382542c55141c1800e27820d2c59f0761067e551804f000e037455587350dfa15cc0cdc77329224c3a0c9c075025d04060c98101020e16a4313914a8327495405f934f30a5060eb9c8f6e82bb001c164415782ae199422c965904ad055e1948155046e273c37041558c5e1b8208ec0070a6103ee07d85650ac615642af8553023a199434f80bb0ca10476b2c811d04ad03ee00380fb0cea14c2085c4771a4503ee00380fb1132425429840fb88b2042c22b8ff501f627241c5410b821659b408ec4590715042e22c803f05fd03ee22c80fb059a03f625a80510fb903ee003845908a2115c2b38b9114ba2f32078c3b30392089206ec007155901060038e070082375415884708083001c42f800706f63614728898f0082008c08e8dfd054211c2060c1bb06560b7a059c41d025d028612b8329106e339a047c54f0ac21e6203ace1f1c3610047084063800e01d4047819f000e18cc29785d7014202cc239806308e243acc3940638672018a059c1ad03520dec485833905c5023e29783eb2df501d60c1806f80b214b498185d0809f) (ReplayFast.packedGroup 6 0x13c178835680ef0e5c00f84db06563e62031c01f09b6107c6fa404dadbe2bd200fc4db13e2018c54c836f009a2b9c0cc870f01c6009400f800d04f225cc0a58ac9092a444c56a402593e2147426d8a9906de2bd44ff873b04e2107c012804f0c6a012c45d886f06bd012e0a183190fc620440b08dfb05d20bb403082a9039624fc19e402593fe09e428e836f02860c648aa8e0923da012c2e788bb117e1f8c40890c9257e30cc5b483c5080e0092026c063153227c426d804d15ea025413b80f3083d013626d806315320dbc4f8814300b2013c291873700ee107c00b80bf01862b545648a57009a49542c39715018e018456f87ef0fea0f1c257886709e204bc29592f080ef018c54c8059009e1cdc4f8852300ee136c1b78143063203545768619303a401c7ea828710420cf437b87e32cc22f2206ac0630186295c1c88f04818702fc564801715aa0164027807709b6018c54c836f13e2050c0c7801f001244cc92a87e50ad22b7c03097370c6e43b419e8423127d025626d8af506e62bb400b80bf01e62b5411d8ac880ef0d4c26d406380ee066438780c309b60d4c4f88ae7012a136c57a836d0a3a03545bc8ac90ada46fc2cd98d915aa21b402780632b2220fc09784250126126c0e48a5a81ab2bd4576841f2151025626d8af506da164c28e868f30da22fc8648a2b0b360d4c56f85690ada12d45648095015a0acc51e88f107561eec1d640c380ee06640a6870f15ce27c426d81e9072a3ae456a80c315da0d4c4a096a081870da424a82790d2e071c2368325063e162436a804f067a194c30780df16d901de26d807700b2013c4f8832506d2035c52b974106565a8203bc0c315da27c426d893315ea1de41b6841f01ae563c34a91b714ae013c9bb811d072e22f40c7814d0a5a1d0c18887d5100a2244004942b037607bc56a812b025e18e48fc95c9269e561c25d8fb700ee0352095c52d09562822061c4db002e02fc56a8ac902562bd4061877906da47bc097412b84d2295c06bc16f032a038c0cc89f109b624cc0b390bf02561fc43fa884911820e641cd80d7002e02fc0798ad515922bd4a3f80c7025e4e7c347838c8257136c1ba80e302ce42fc3fa88c107320e6c06b8017017e03cc56a8ac915ea121c02c812f009e4954ba9908915be04ac19e439b82ce45321ccc325009e0164c6395ed00410e460b7819913e2136c54c839109b605bc0cc8195083e005c05f8ad51592121c09792550a5601e4b7d863729160fbc371936924e207b21c8d57f009e01649798af4844f08841138e3c834b2ebc0d2871907620e4400884e704ad0e461d883911b3506963ca83b100220e4412b81a50f290e46c228656871f06ec478438dacde1b8c3c0878311350e1609186dc838b071465743799bea386c3668e1e86d717fc2fd848286b7386c1cf8e20869b039c02384c68693184c0274219880e1004658821919210d1e20e812f18e2101c2008c6e827f04fc059408981121eda123c245048e31ca19bcef5080a3bfa017c02f30010cb63778ac309162b3a185c2030db50c162aa828b09ad0b5e3d09176859300448a0838a856b154432087a107b10a5e2c089c90f350a56168981684cf08fc2f282048487043c6728008847308fc7ec85b4821304241ff8008842308446f88deb1a9227b2107c2231c0508260dd8260840b08fcb0085b483f7561c09741f586725dba0e3d139251905d61f5812e805b276c10281fb2f9d00260ba81c713660db400482d7002a0d541a889b100ae07d4c6a804f0e6a264c192802c83eb00240e389931366267c18c873b06da0b5c0168014838f231400482d7002a0164027835506a60d444d88b6100ae03b4bdc8e830ef6269489487230e220d9437b865311fa26a43d38515056a269c7be95e5133239bc8fe899e82bb1d5c3298304801300240ae402d8d7205d44d982b523a900260ba8139038e00b44d58009135226cc0fa8e35282200520fac02d02ea26ac00489a90ad626cc952804e838f00b40ba89a5135600244d485110ad626cc3bc836d14561954c6c886b10de267c027909910721c643d287a309d6071c09788f70c1e18520e3c32d0e8600b484e93be8013071c145802d02ea26cc1b689ab0afe264c28e8009134a15b432a98d9133e013c0a687432eee48a4a8e84111f750026016817513260d4c39281c7051626cc3bc836d118a43442fa812f0aca07d44359099259646bc0278009133d07d64d588c5251a382c24780150616269a0e3c02d02ea26cc4d5899927da4a045c6856d10d626a44d2837912b21c14097402d805a05d20cdc52b025d0466bdc86f70752208443387590c260196899812e803b12740c2401581ce26b2006c00f03365f240ff819b01ce18dcb7e800d04120d5c29795f6801b039ca45819b002a146c00683f5003a2f445c08118803b522c1e080792f9200740ab82c905563f1c086856d0572025caed8489127621b2006c74f291618dc14f835909b6473403294f50dca1324b87936907620f8c006826110ba07d20cdc0e702620d4c5c08bd1291604660dd8b770472402207dc339009d00764e880fb2915005600e80e72f920054491838f05f9007600a97c903fd0056073895d002a0ae40cf81cd023207040a1819b09b607040cf804f00be0afc00e419b809e473403288d105562a8c8cd83f4803b))) (q (q (ReplayFast.packedGroup 6 0xe0c4ca40838d3a0382028d6e52d3e607c006404b80222d8201ac033034e01142f793691fee39c402581e3006a1c5c26982351ada421c3108041802209b201ad63d006a164c0cc8bd8806b012c008820926d217bc0d3803526d201142f78e7100a2434c02581e31fee149c07e81a700660fb499387d92d2e020c1a2880f05f2053c0a480a50212010423c808b03190296008822d05590236008803480a34da402285ef1ce2012c14a8ff70a4e03f40d380110ede263c72880512d2e1e8414980da8097012c2f78ff726d2069c00886250069021636586bd1dc5012e9b480450bde39c40d38033002200d402587970aae06ec9b48ff70a4e03f40f880512095012e7fb85ef26d2069c0088035008a39c4293804b00661c940f881cf0c12181c171923b010a0ec4af48020810b48ec1db406d81ca018e08680088097004438b833b0ed501061d28159021100ce01c970f0022010401c803304c6012c1bd8041006653f401c801100f201b41ef928b178620542d8809f020e1dec34680850042018c5c1408582420a946e382c502a1012e01c804b2e1d020e17a82f280974e24020c039002219f41d893b9311239c429380790082168c0268e1a808349543874033a9fa00e400881a70bde4da47fb8e710a4e104c019866b0762012c0dd81e10106021404682e3103a3f140a68041032a1a32020c19d0081023638b88d8810b16342aa85570ab2163c5f783be810700441d89255009a3cc2028d50321a5012e03c8ff680673fdc03c936929fa4954372804d0e1e386a008c0110096023407c40118a6a080c0528033002200240258083016a19d436d867b08b2114c0f2825503c20c140289383010a2c2c1fd81970ef6013c010828103a101460f2805117f604bc105855f0aba3014603840112690296052804b175102e62ad80fd08b9029600880a52cda03e2052c257007a13d40d3801103860e2cc4084590cd21c2435685b9025e1ef420e408d8f321dfc103838a81076204008c0a5011a004499f812f0106041c10186ac802302e4312808d0172177400880b501d61c2432b40eb80220c2c0464011811a02e42ee80eb02aa00441458657172903ae02884b8802300440754155811a02e42ee837f0f4103ae02587748173023404180a5020e02e499f845907c600fc2f38d652816140c1f689450a4e012c15a877481af324c2008407192102ee75f8ebb0806325205cc083014a041c04c820b083a04bc04680b90176035c20182031d7d035e1018eba8177041c105853a8173041c105841d025e02e420084070406324205cc1070406324a04cc41d025e026405c8337193902e620084071935026620e8099025d02ae11382651a05029629a808c81333bfc64f84031ded0236194838b00960b24052808c81070264936809901d6020c8a083b28107035c05c81110132281c07580ab0176020c18a82cd014a0a5c509871905a2275c0aa831d041e084205dc099062a0b34075828b009602ec06bc09924d902e604c831501d6029450387c324da0b34145804b0175026607580b9014a058c05c80eb08b2026436d81e500f219bc09740b981d602640198303112617a403c81e503c21f240c9409981d6035c04c4011807a004204cc0eb01324cfc356812e813303ac04c8459007e05cc05c409981d6035c20e80990efe1df444981a70f79026620e85dd01d6012c20781a70cae026431287088133014404c412b8436372a085cdcf043637b2079cdcd043637aa075c22501bf167cc4140d7810e058a06acf65080a3d5a061ccb9080a3d6a04cc03d0cae0a2c3ba40958a02433a046c9c90f3101de15c849503fd015615584a303fd013600483f9158610dc562404b80ee15fc2c0801126d2012c04a809900aa04bc04684010099023629c82210be501562c0804b002215fc9b48077012a0154046854f0af602641128105258e0cb437280e6813301dc2c0804b002215fc9b4809500aa02348a0810724d9015620e812f00aa450410c83bc812b01dc2bf858100224da402581e5012a04bc1648055809a100c02a84cd0a090136026822104563be204ac01103ca023403b857f0b024da4025857b0a9e522c90480e7009e0cb49c692c721ae284c1f8834c811b01dc2c09881065101de2c08011009615ec03b8009310201ec097800904ae53eca5582571426023203dc4a9093e2b0a03bc0110f22160403b825729f60694027807b03ca0784085407b80f6095a03bc0110bd215fc2c09369009615ec2a7803d22822c7c03b85c1025e19240f2866e80ef039c53184810659018e0978191093a2b0a025c04b04423c12025c04b1a3d013668182231a29012e2c08011228213a2023c5952ec2050428e83a71c0a058409280eb00120bac02781a5002a09fc16a402582de097a00fc3f10011003600f84db00c61ae403b8a99008e295c0128af5013200349a8800915ce27c40268ac90c6e5ec40a18319094615b47c2806110de14741b3835106a60cf40dd804b03ea1cdc027404d80c6007c0128af5008e295c04c935115ce01dc35c800d001206d456a84971c350096031801f09b60094573868d0925009626d807715320094004827713fe27c2012c79f00ee038c012404780ee013403b8a9900c6007c04a8ae700b2005c9a8804f15aa04bca2e8047001102560b780771532018c26d893307fa) (ReplayFast.packedGroup 6 0x4560cd82f282231a4c0704017802e0052085c18f0b46153c068847f0a12467207ac725043103be2a7934680eb0564097403d8bd2085c1174031807a01d470d8df5006200540c8820b01ea03bc07bc079001103ce1648561042100c603a803101ca0de203ac0312506386c03a8015094e41640ff4075807a01d433c8baf006101d601892831c3601ec01e8b010c6a042c03a403181e6044400a8e1b007a37d4580819101ee375408a8e210cf203bc0858e110bb6100c0188c87200a079c7cc410bac7602a408540f79bea386c0f281bd190e03dc20180091c2202b4b1d41158ca6281c0798111002a064430f803d160237d470d81af046e08fc1118e11087a100c64381df03ce376c703824b0562045469b42239c3600fc0e7963b0d1a023405684a905f903ce08880f3041600f601e8df48417005433c86e483870aac24382b881e7044400a8e1b1bea03cc01e867301de03d4004810b00ea01e207ace1b1bea03bc00a80f303de00f433986e3046208cc0548de501ea090403c8ddb05f207cc50c839681eb58ec03a40ef81ee03bc07a8c8725ae34da0b1c0170571045e1aa82aa82230de470d81111c461b146fa411182c60d6c0f88e1b250a0cb435c804f009a1fec2fd94f7022e01e40688110822f12b424c84a5157e045c561416386b600341bc82210d72058ca8f98490c86070a0b1c00d06f2386c21c8df5007a1b1471185fb0416089c6ea81a11c2211640b18222844f37d401e81e50466088a112c5e70395070e6a6804f001a070c35c8e1b065a57f423e820b02e9088e89a8008844317742ef83028417013c0e186b91c3612ac253849d29ee2b0c2ee85e1056e38820e1ce1b0d1a452c2d4854f0af213dc0cd86130922127470f8abf158211f437e85fb1c4a177c08b412b846e11642da41158baa18f4be7410b801201e4039963a81e70de4078c6e5002900f601e95b504062994121403d807a08949368087141e353402d80df8322005201ec0df01e600f420783b30c8a083c113862b021500f606f80f3022a0894078812b007a070cb1d411581be03cc00882810bd2620c01e963b0416377c20084031bc6079463d40f3802203cc111820b1c2a0a046f040df81be088c10582211c2a37841018cd881bf045406f822524da021c0958157002a283c6a6412b8446387470781e50806320a06fc0df022a1164095820b060a080c6ef43058802080c6f1412b83ca321c2018e108217179c085840102550c0e710878b1c490be6633811080b7016c17ac6df00290bce0ba81b485e32f4c03142ed839600cc09742eb885a0ad2174c57310510b8e0cd85a285bb26ec04642b78ca6196c15b42db8dfa12bc39b8b2325aa3d5444e806124fe0f0442c83e503690b5e05f801485ab07c43ca42cd83e20e4c11a42c9802202b411a42c58bd6073a15bc0ad08c108a611483a909be22d2151c1750395052e0ac81ca80af055407291bc808f067428e835106ce0c6402b804702960e741d48821104a1f8c8648dfb14560494038804f09a6293c19a8ae0829709e400a4047808e0a8a074c4ad05060d9c0a540e781ca05540ba812e804305840c984d0802b0084221801501d22b8c07389ed032a351454a835506320d9c006804b305209dc0e340e993da008402c804f0a46110c00a80e704ee0da407491fd2f72526454a42b582ea11fa073c44301ce06761aa800c81c7038c0ce419581c61c3a089c0e3032900260898008821f043c00441118222002203cc079001102b605680088207040c004407380e600220c7c18f001103360668008819f033c00440d181a20022064c0c90011028e0518008815302a40044107820e0022065c0cb001104160828008856715d4999404d869a013205bc011016d0ab60d485828553004418742a598e202ca151c3710b89028600880a0852f0044300429580220b72149c60f068d0a2e0f882d6850f004448440b98a9a02e2140c63b045d09fe00882b680cf0d4403340db8022036a10bc011042d09f616d82a284e3004449e426d802209f2132c01113a9098e008838884ab00442d2423583e241c2115c01114d5089e008868a84370044342421983de1e52108c1f122dd0476008811c841f004434442078022288204fc011013d07d6008866a83e3004434041ef80220ec20f4c0110cf907461fb83da839f0fdc1f0412f884204ba0e5c419025d06d620d812e832f0f4c0974193879604ba0c8c637025d01e603c812e831b189409741738c3a04ba0b8c629025d059e318812e82c7105c09741618a4e04ba0aec3ef025d05661f6812e82ab14bc09741518b162dd20a7c011167505260088b88822f005c2cc410d977a49ba084cbe11205039e221801102121e5434080e7002a008456297b907f2067470d410980421bdc1a883f50e221c8c38c810915c6039c2bd832e82131dec894801116c2013cbf7851b0b3621b44378fbf10ce599c54a966f0d1e04243d381ad034e2614195900e8213165400a80e3207903f600888fd2b9d035606a8cb680a704bcbf08008801f014c00740f98e960e543db86ab0d5205340078eb90022619446385fd239e1c3c99740eb829a003c1ca8d451d721c3a072c639025d038639a83e70c26147c4c3933d252e219c3b8815c81b705c4c6a837a816b1dc43b9800d0022288a052c00f0e7e0d5c29781168117)) (q (ReplayFast.packedGroup 6 0xb41e682070072085cb9f80cb006a0422016c013003202b410c8035008a03ca00cc009015a004c23080190cda00b403b803d0d661abc37a80d104be0bba01ec013001201dc0168015007a097c9f14077805a002405680130af2029c22f825f085a1acc375402d815a08b474b8461005a16d403b858d0af2560a03bc02d0032002407f804580260024056803d0d6629a406886f4807b004c004800100720344b9f4039802a150478b82011ed900b6056846100320b3400680130012000401e802d011203fc0f2810c805b002405380fe803302b4230801301560002004c009002702b40bf81570a6a1182004c0ad005a16441c080770026043c00480cd019200e401188c3097605a408f823908aa02dc01a4013815a00b403b800100260e54086817b023a00e42c881710cfe00d405f81cf02121eb41a7878100320a7405c81e72a61004e056802d00ee00542c883810002011405081710cda19fc01a8455039e1a1c2da8bd3021212d40318f9b00260244148834f0f02053414e82bf2a62079c19c9147009d02fe0b8867f201a12d40e74045815a01dc00580450211029e0c794b680ef02b474b838108c202fc2da86450002029c33f86870f6602b40008461017e16d4053822d1d2e00540168591059a0e540868bd302120eac009800b003215a42bc857d026a01dc15681810de60c440f383390436013c13c82fd0c26130c0cf4077815a000405f84610b6a029c74b867f0c8a01da05fc0ad08c200f408e814a805b02b40c382cd005a04aa039c0d308ca0ae2016c0bf015a061c0b8803d070219fc336868700e600043d9802d02123a5c087800b039e49540cc4187817e02b405040ab84ae029e322803d0456029c05540bf817e03ca0bfc67902e101ce03980f2829702b4166812b839216d2044c035002a086c0dd833d06ba07fc2538ec301aa09040eb8e8c80e702b405081710cfe19b400a838100023ebc02c84f3009e184c03985b5006a2f6c74b821f0112084a039c001002a016402786131f5e13cc0568579014205c401e80732cd2113c21680898446086c7b28491060101ce02c80ad059a0e040b8867f0cda1a1c00080b904260224a7b807313720d3a07bc7b5074901d65e38062800302b408e817101ee1154032811d01ee00d409580ad000219341054001800202b408e817100ea19fc33680778702084a000c11d01ee00d403a8187015a05c433c801503e2003421c85411a523db4735807706ba000207bc075030e047405681710cf2005433f866d07023a5c14482130a8203dc29b827900ed0436031817f001103de03a8187023a02b40b886790a823c5a03ac11d015a05c433c80f70af2066c03a822d08be158c216810d0446052a03ac0f70336047405681710cf2090c9d2822300f201d2121c0ad023a00d45e982ea81ef047405681710cf2090c17580d1033203da121c11d015a088c03c80b3006a2eb4095423d8bf64e92111c1fd1c7617ec0af93a50446118211ac0110d7502b608e80ac845b15342ad845e836b066c0da40738af249542d080650a5a53dc03981e725b6089e98d818c82e305c42304223806a08f2100c491094e09e4100421b8bee3c3210cc32904da339a055c2d9015610047204217842e095a067c3f3019e11fa000c001176a1f2a10ac6e3002905ce0b9801481731b8c05c420b80f2018a103c5e70bc2016a062c9e513ce27cc06283772ab106fe34b82b8837b18fcbfb4193846e0f8c2da418d9b220b7c19e4181867a0ed41d14171806a08fa0b1c08d0d5603f20acc69501b9054e7b983af069100feb1d803f040904ee1558f5d057104860c68074806b06ec1cb80210069047e1d28ea702a615f4004951500b5046e1aa82b880db08b46d9806c81e7066401840d78336066205dc0b301ae02ea05cc47b002901561558055091a058a057d7ef2549029e2f3821a810b06b40d5808506820cfc7554085835a06ac78f404b82b25702020c19b0a4a073a010c021008207c44ad40418b0207c41bd804b04fe4054020877f030217bc478404b83e20dec025808504e208d421785bb058a011411f4085809600840d28581040e04840f88011015a013c042805b014e1a841a881bc814f07c4042805b002202bc02585810042081c1bd85bb058a50d435b408586f6177c105404b80420dec02581710415012e9c2802183e2021402d82d50042029c36d804b209100860f8808500b6181400a8219009e03cc13d98410b0252140c980210996072a053c1f1010a016c1bd80a70b0209fcc2f91450081029e1bd85ed0415021600a80f304f60cf40f880a703c6047c05c818d0bf612ac50e808481730cf405381e3002a03cc13d811f19ea00440df81f10172213c10c858106f60a2c3d08223297204ec10a811b137a456c18986b10109047e00880a7037e03cc10c801506f6047c255818d0516088c4e3411f814e078c00a80f304f60cf410c83171dbd029e0f88011109e0054079827b067a08642c0823f044e029c255861b180e0a9c6048e3f0bbe1bb408f82bb29ee1cb4a3684cb1b3d089e00880a70b0207c430d85df06f6063410542238b0207c42dd8fe125f5021677080852c2a3b7a10cd10901e608460ca803084171e84108411f86f6047c4079524837b0ae458780dc835f122c21384451f4620fc1f2888d2daa04ba0c8c0a90519) (ReplayFast.packedGroup 6 0x2c13b987f13d500ee0008017001609dc00a803b15962b5c2468f04807706740f280f5026100c603b801500620c944f9800100620c841fa831100160ddc95e800d002206340dd823f046e021c5fa803b146602ba018c00b060e0004005801515965ec443b882704ee4daa00ac0010122002c0ca8015009e00c404c807b1c3500c60188091001606546a2401580ea005204cc091001606543a7805f01320034008818d1c0e082406f820c81230244006809986aa0056000803100160aac052804f002a005c0488269001a0ae40cf809908de21144238fbf248a2a8c292857723a6070204cc015002e0ae42c3803104d2067c048800d014a013c0cd92551546017c16d81c0802b000400580151c36065400540318002002c0188017025220245db8091001a1ddc1aa82ab01a6001c15c85750e3502460c68e828063002c07180308113158c0674077809e01d60c0819c80db066c2d4404b87a2220201cc0012671002e0058030804346fc4f9400b823a002c010818f24aa012c0448039031a005c036404b8042495400b818f00960634036c00d0eee01d41aa806c80eb0104006406d8382034c00382b9154635ac858404b8042002c2f181a7026a075c0e440418002045a010c0010096002c03a8091013202ac15581cd03fe01b404e80410b96110401c81032c661a3c03b815704b60cc40c08021009d0106020800a813b00040c68109050205cc24d8cf680db002c05581cd011200e404e806c8157002c03a80ab034e06ac0c3819c81570104084835107ea07f40bc4075801616c42dc85c7015601d406f81bb009e0fd405d8001055607fcae183591546023400640bb8b7e171c2dc835506a2003410283f48157002c2df85c711e201b60c6800d00ea05a4036804e8133000401a94fd05e202a4b1d80de812305c43fd8396809700040d4800b02fe01d406f81df009e02440c6809d02d200340258133015258ec0e2835501fe063c010409180160764044803880db04cc03640898122048a036c3550041012e0ec81df05e1002e036800b020e085434785b50126073c0258017011202ac099810d01e1012e000806d0016041c10a868f039e00343bb804b031e49547da835505560ae40e080d3000e109c85880c709c5012e000806d0016041c10a868f039e00341aa82fd05560ae44b3807880170004036800b0b7e16e42d881ed03e623c40c6800d05e2080c08180a90236012c059809901760d541a0813f048a0bdc15283c90112070a025c0010b7e16c46b2963b02ba05d402592710f02565a08dc00111e2080c0c681ed02363594b1d815d03a65ae41cb411b8166026412380ba80430004010410d801a0bf41aa856f0a32166c21880dc81e3192c35b81752a2d01b60dd80f1031a0e5a015c2b90d3a0372005d477001600ac09840458246016a005c00128ee0aac005810900b6048c01a806d013202ec1d2824502060a941498d73087a35a2005c001055651dc2d685b70016016c4788157008a00d406e82b929f202ca005c18d072e51dc00581b70266046c01a8233027e043407f411b81ba06340f685b50c0e182c0818d650906046c34e82b8836f16b4a3b8157042900ae00581790b6e0e3c0c6819c801705c410f800b0c96055c2e5802b001a063409a402b8c0e0114015822f0269046e00082ab0572037419894f9029100ae3bb81eb06aa0ae406e807900020aac42d832b033d002e000821f020a041c0b882f5031a57ec140800d001601f411180010126120414f822b0056174c06c811b04a62fe40e58cc48237341408d8cc2805700ac71f811b1a7500ae0008253049a09446a08d3d197e34e40ed901f005609f40db876f1a7d08ae0b8800100f258ec11585d306c2345c2008d1c845700040e58e628447024c240829f044601e208dc46b0235088e000963b044608ac129800103963d82115c00103963bfa111cd431ad2331c2ed80d8843f087c02d8fd90406018a10fc6b51b66028c03141cb86aa070a010c2ab01ba2c140ff40018396000413d802100023c1425684ab05120bf20e5c2d7042200020a4c19b0395008608e80210376052202ac6b9047900fe35c803e802b015400a40b5816a005207ac0f500290296052801484371ae4516404b80960052023c6b9008d086635c8540842f1ae4a7b420f8d72099a106c38500290816154801484031ae410241f78d7207da026c6b9009905e60bc801483fb0c2400a41b7836e00520f8c6b9068507be35c81fc83cb124c00a41d7850e00520e7c265002906c635c93a4834b1ae4107418d83de00520c3c263002906060d2801482ff2c0400a417b8d7232ea0b8cb81002905a639e801482af22a400a414b8d72400209ac95b002904ae35c9294823f1ae48a24109919e005207bc6b93091033635c95fc81971ae481040c98d72578a05fc6b929c502de35c844c815b1ae460e40abaa360052053c6b929f5028635c9048813b199c00a40918db20052044c6a7002901de350801480eb18d400a40458d4a0052020c61f002900f635c86ae80731b8400a402d9e261e2c78c4019841a0632009c339072d002613c81fe800302b40048013003200042bc914b01ee179c01686b304aa206c6d381b1006a04140f6402d803202b4000857901ee179c0538faf24aa027405c80412a2a01d2000c019001202b400980150002)))) (q (q (ReplayFast.packedGroup 6 0x4d403c80b302c20f0409781af02ea0ae2022c0450bca060405c404585a2011200ac01500d600340188107002602fc03b8f1280d70b441074015802a0b4c1cb4015812e004c37b8311001a013c0188001015e041c2ba82b3113e21b43ac80992ada07fc2c6806b0eb64fa439b80dd033e0cac395834f096a30440cb8577002901ae02785230381010e3ac889f115e00ce3bb8355010e041c846403180de021a014c00102b1001601481a50176174c002807f0462029c107878f0f222e945d383aa8053069405d85d30062001403f8231014e183c0148311074e0ac41b181b30f0e1ff469187670192205c193810105c253ca014c033034a02ec2e98031000a01fc1188003057a00a4688824b049e33bc68982f7283d00ce0d280bb0ba6001403f82311a5500a60d285d3037204a468e4005806202ec2e98129034a08c4001803300c6033c10e80290ffe1f1c002806b1b6632d2002c0030c1e035401880bb025206941188063019e08743fe87db0ba60d8400280290006179c01c81d1008612f46d98db5057604b2067c1a50462000c6d98d1c8067000c0198d708177029c0018e648067041470d4031814e39240d282310062000c6824031834a00c403e95fa8063174c1b0400381be03b40678645000600cc77e4003819e069411880a701be02ec01880631b66342c7228ca32c3e000c93c40cf81be033c789407f80fe0d82076c0310802183c1e080e980f202ca058c175029100ce01985e701fd01ae035836080df0d5401e40159f0609da000c0e9001a01bc05889f311b608f4000804f01b60d2c4ef82fb2eba077a000c0e9001a02c403780150c1e08f404c803b000103a603780b113e603c408d822f031a460410440cb8bce032c0c08184816301bc11e8059009e00543078099033a03c4741803b0ca602c2042c339237a0b9c3b58741010901be037819c810b06ec1139455244e2eea037c23d221208f400a860f009e02640ce803b0f0e00f408d8325010a066c0189877026644c440f806f07ca09b2037cad71086086491b403b833603a200ac031047a08d408d803b00de013c09c810d064a0d54006808502660ea4410886727c255cc3ac8125002a5302042c57b02320d9404280ec821b04e411e803b11b603c44f98355001a15ecbdc8e8301fa1c4439186530f4e02c60e489e6807709ec1b687790f3e08f408d80b107524ddc40f9099235e08bc08d83a9103e42643d184ef10421f8c9bb810d047a08a489580e5026e00ec54740b1862209f418f833d0162067213ec8db06aa00341a580db05f509ee1b6811b027e013a11ec19521d503a60ba826c807b08f401e80e901e108f6129803d023609ec02c823d001a013c076857b06360d9408c427b83fa00f413380f0807b00f4078427590d6015e84c816880171c6402b40098012002a02ac055001501ce039800a818b09d4005400180160004062413b8016000409d41bf837e002a0acc1590015054e0a9800a807f002c000803e81c3038400542798596002a0d7c1af0015086e005800104350146028800a84ef00045fa41118222002a138c299001503a6074800a808f011c00541d18002074210cc219001509b600082ec842f085c0054033800200ca135c0011519046608c800a841f002c000820e803b00740054037800200da100c00b000208020fbc00103ee002a026c001009a002a134c00b00020cb2133d05d00150996306800a84c7002c00084c683e3002c00081f083df07bc0054147828e002a12dc0012ce1095e0008a4a836306c400541a580020694005425585ca002a129c0011585094640c800a849b09ac0054247aece002a122cc7f001505ee0bd800a84872854005423d8002245a11cd4eb001508be32f800a8297002c000814a845b3adc005422b9886002a111d81d0015087ead6800a842b43f4005412b8256002a106d2530015047e08f800a841332040054205aaa6002a101d6e5001507f60008aca83e700049b441eba8fa002a0f2d81b001503de00080f70015077e85a800a83b7404c00541d99c16002a0ebd7190015073e3b0800a819b002c00080cc83975a7c00541c99d66002a0e2d6570015070eb29800a8197032c00540c98002032400540bf8016000405f41b780160004a0040b7816e002a0d5cf7d001506a67ae800a834f562c005418d982a002a056c00b000202b20c3c00110ad060600580012a81029e0058001014d05fe88d800a82f332940054173a206002a0b8c001099105a68db800a82bb469c0054157a52e002a09fd18300150286050800a826b3f8c00541318d22002a094c6c30015046e141800a822f1a54005410d8d26002a084c6c90015041e32c800a81ff000480d800a81eb000456040f180022792071c49d0015037e366800a819f1b1c00540bb8d82002a05ac4a1001502be252800a8157000455f40a58d9e002a04ec6d300150266309800a8123129c005408b8d2e002a043c001055501ee13c800a80ef09ec00540758dae002a01ec001007a2b2c54680311c3600348fe8112807b00f40278069ab1e002a01ec00d2212084201dc06100d2039a018c00b000212ac25284ad1586066c15593030339005e01e800a802b1bdc060400b8002002c0188211002e0ae400a80dd016a022c155403180ee00ec018801515d2550c46088270062005401d8ae906ee) (q (ReplayFast.packedGroup 6 0x442401d804f0e6a0074219803d09060dac00b403d81a61e7c05e825f02ee3e7c932401d8016038c057801d056a17ec08180a11b4e0e92012c00b004e02bc0c780d324aa00340f88aa3095e002c3b985750f3e00940ad84290d1e109400e401f8016038c05785bf0866007415a818102be007a013c00b007a009c071806c804f002c3cf803d004e034c12f81590082003408385750ee6057445c88bd1f7e22bc448878d013a029437b80c50c1e1a34551813d10aa14b4042833c80831e7c01e8159004e097c0698787002215ec83a80390a461cd4932824d117622f41718867112202640bf81db0eae0c4418b86530dee0cf40c8868d029d00f601380d3048e07fa013c00b004e00b60ff80b50a3a09d4a784027805a009c01440358b46153c15a402981a200a2013c00b0706094401340298052158c01a402780ee009a01ad69b021500b60f88e1a805303448d8810a804f002c057800d007208b409f801b8c1e00ea005c087008200f4078802d001607f4013804f064a00d4129807b00e209ac0a6839500360da40e3401b803609a406894d10569009e01a8253008200340169915004d002e034804f009200d4129851d00820034133802904d60c7c005833c809300d4129801b04ea543201ac041006a010e942800c8073003483a804e806b00b4020803d031d00b612b80f1005a094c85f8fe70fea207c460803504d6088c0278059235e07f201ac02d04a600d4027807b2afd00d602080db001900b6020859501e2003412b819903f2011c1a8801b009a09ac19e800b009d00a603d811706ee0e1a00ac1bd2d6e03fa009c079061900161aa81ff06aa013c3bb8013016a00142ba81072ada21ac4368fe7213222bcadc878d02de1e1c06e9359033e06643a58e21310a08840564013809e1e1c00280b50aea55b4437886710d6203408e88ed06b20d5406e833d01a606ec0e0801301d61d2c9d5862d03de02b2009c19f057e05b2002c7870007004c001860f000a003400a8311009e00a4016807b010e07fc0838575016a09247bd819f0dfe00c6195833c805300a4002800d002a01ec0164029a4aa003402780030c1e0c4416180428037038c0488252800700a4002800d002a3dcc00d800d046e000c0c1401b803600d2014c005001a00540ce8087020e00c40f08029154600e40278f731ef6030c37f816112e20cf201cc087002a512c0ff80b506220ccc3df81c1033e04940a1829a80630014006819d010e15d40e68015062200a455184b5289607fc05a8031066614a419c87bf0382067c865833d062a0494728898f02860abc2a5959b0e92034c030823f03da02a446194d8806300540148005006100a6002800d033a021c0838015097a00a47bd4031801a013c7b9802d0132042413288311cd1009e023826a800b00341aa8039001a00a400281a5006a17a4013801500620b3c1cb4031830213543df84f902c2013c056809902b23dd2014c2c315460ce4381833c800b0014013868f017100160138039034a194c0068015005208c410085cd0bce00c419e8049000a0174033807b1dfd019e19e806701d20244129944b01ea1bf407d406781c603a202ec08700d615d468d80a51cc230d47a88c3701b21e24448843b01021522024c00100920ce416140318e0606941188031000a00040248aa280630d7415e808719c6398421f8e5c8053019c19e819d004e00e40d28653001a005404380290302179c018805d00d7038c05a81f1016207fa02ec0870aea0ce402782c300b621b4438883f1122296c0ed842702c20ae403c82f2806300a40c085e7001a021c2ba85b5012e00e43298015015e0174035883f006101ae04380af0b6a025c01c81a50ca600542248339001a013c16186fd28960654139405d810e02bc02e883f111a076c07d405d810e02bc10f844915460f04024d44b042100c6436833900b500a605c802780720334329800d0c1e03dc2ee85c30c8a18fc3218031009e085c37f8185067a0cac01381f1037e067c0e080a52322468a013c0f70c7e01740db81a50052003406685dd0b8619143218031042e00e402786ff0df6079c0ee81850df218f4024806b00f6328c0138e7a80d701ec7224049834601240d9807b1c5101263fb808b0262246c2d540278092009a018c91500620d7419c833c8063056478b8ecf04820774749402981ee017404b863f0b8617743078039019a194c00680150062000405780770aea01d44468895107e432422483c10052245402dc04f058655b4a2581fe805301dc0148f16807300e402d805d8bba078c100405b80b6005403b8f1880b700e400a805b000a07dc2da863f03aa096202dc0151eed00e601c805d00b621b403f80e3015e09a403c80cb00d602ca03fc00d06aa0bf4037c2c10381017602e8039806200e202ec01500ba038c7b7405d80d6066c0d28231019a005402e81b1030205d4112405d84b2097417b95a503a60174097406b80b6227c188860f0eb20394027405b915e00cc0064039801a021c1ae833d01f6033400a874f0072026402d85dd042d016e043807b1e1500e600a81a5015200e404381b700f6391c0d08efa8073021c01c80cb0bce02ac0c0807b01163c52022c6f70065005637b8311002a183c00680130086013a00ac015002600340278045017e1cac19e805b0d1e0d7404381070aea) (ReplayFast.packedGroup 6 0x2624c3a800d01a6001415c8427001e15dc13882e2801f002c0068575020e2a8c17f84af274d0016001868d0016005c06e8003131200342ba8107002a61d40698059009e2a8c17f84af00a24e9c21281848007002c00b80dd002a1d2c00180e3038200440ff8059009e001491d800d0aea080c08e8aa3096a149413882b9001e034c85887ed1fce22bc4358033072e1bdc02d81bb040e00fa002c00b002e037400881ff00b2013c00180150d1e001415c8205001a47f40394005802e037435486ab0016005c06e801103fe01640278003039a00140058059009e14942bb82dd0436003408381352aba085a008c00b0006005400b80dd0b2a06640ca8395029a0044287809503161a3c2b1896705725a6c0074011801602f4068804b057100160288aa28007009c002819b002e037400a874b0006044c0a698e7208d000e002818f01a6066c00b80dd00b200440068003002a073400e802b00f204840fd811502ce19dc00f85cb006e07cc0b88018806f1c4c1cb402b801600340838079022a032c7b4401d8016070400b80dd00b2013c08381f1057200740df81c3018e0c8c42181ab067a222c06280410025009e005801701ba001402c804f00220034083800307ca05d40f882b9084e0704013818f01a600740df80c70646055c0d5833d0c1e0314009402782ea004409d800c800b002c008800d000607fc0a3886d10e222bc4488199001600140aa81ff002e037400a83950076055400a8037008a1f12008c00b002a005c06e81cd0022006c0ff856d016a051c436883f004e13ec0aa80d702c2013c9d581c1072a2a8c347929f067a03e415c84270b3a02f40c5816b03761ad452d4027803607fc00b80dd0ef600543a58591004e0e54990814d0d1e00ac15c803b801e00b404a402b8016051c4358843016a167491b80bd07ca025428640278332006e0cd9302802b002c00b80dd002a0164027802b00a22a8c29285770b4600ac00b80dd002a0164027801b033e009c0c7402b802a066c0159303001900ae00580150336005c06e805900361e1c001802b021602bc03b8edf00be013a015c015002e037402c804f00be007600581f10f0e000c083802b1e59005600581ff016a005400e800d0006012401d806e8093002c00a82b903fe06fc4b3403b801607fc4368871112222bc00b80dd000a1cfc0aa8037008a1daa01bc00b0c1e06fc106401d8016067c0ff801d006e013c05a856d2ada21bc43387e310da20fc00b80dd0ef6004400a82b903822c8c8e386f70f3615fc55182a109820cf422381bb012e08fa01bc00b016a005c06e912712a61e5419e86f705421b9a00ec00b002a0ae400e81ff002e03743298037009e4dc40df80550392259c0aa8079025d00de0058653002a0ae40ff80b50ada067cab6886b10e220344218891006e0d940df81a7013a092c5b481c0806f073400b80dd03ea07a4343912c802b002c0ff80b50ada006c0e6803700761a3c00a804f000a55b4006887100222244024804d0ca6027412a807700f24a440548062809b002c0e6819f002e037401d86a90d56005402781ff0a36001400680b50ada55b44378867009a00dc00e80ef08fd013637b88c727260cf2024c00b03fe02d42b68015009e55b4437886710d6203400b80dd000a00343bd819f0e6e00ec35586a9039a0d943d78049154614cc19e88c70f2a0a5c0e0805f2249012604f808c802b00ec01b801d03fe002c05a81c10a3a53c44388891002e037439f86ab0d521a3c0e6801502aa0124006800323ce0832024c70b11ea1d9432980418c1e029200ac00b016a070428e94f110da3efc00b80dd039a0054008870b224e2a8c3278125054200f6173833c802b002c05a94f110e2224443688af001a000c1068033002a183c1cb86f702a500ee0058037002e037400e81ff016a15b4bfb84850126109401d9371001a070408382c110da20fc225809703ed00ee005801d006e121400b80dd0a9e073400280fd001900de00d802d84220342012c00b03fe210c43595c70a3a070200ec00b07ca07fc0a3886b1086007415c81bf26bd0076005821103fe13f428484f7016a006c00b80dd0b220fcc06894d91d1a35c41258f048037009400d801d0016005c06e8059009e000c02f800d020e3cdc015c0cd03e206fc0d88f2e804b002c069801b003a00340838003002e037402c804f033e164401285250aee070402f91d30fde439c0b2814b1e6d009e0bc81c0804b002c00d801d001a15d40cf801701ba01640278aa305fe080c00b80dd00b2013c39b802500c24b540e04025822a07ec1e0853e803b002c0e081cd002e037474181e903ea1a1c3bd82132f7215ec02c804f033e034c0a2827905721aac0b188c71546466c19e401b83fe034c0cf800b06fa049c0a340178382002c016801d0f3e005c01582b90036013c0058427004a4c0c070819a8037002c00b82b9004e020c069818f035208ec00680db033d005e00b801d0f3e05647b640178d1e0074013879f006e013c39a802502d222ec45e88bf11221fcc00d818f01a6097c0a081512eaa00f41f2847f0866005c2fd803b013207ac12586071d11006e005807702e6071400d403780161e7c08f9109001a06040838f68804b002c39a874f001a041c01b92550585007600580270f3e02bc07181f1031e05d40698141004a))) (q (q (ReplayFast.packedGroup 5 0x392489485b5032608dc0548653050a3bf495782c71b46357c3cb8f19005e2b642b481d68017003408e9371224e008438c833905ce053ca6486b51771000e00d89d9001627ac025800113ce000c0088015072a005c7744015801627ac02589df002a00740274015801a002c4f580150002279c10a80490022000c0258155224e1cfcbf389e9078a090c435860f101a210c3b280410e3213b400f833c803b0044016956d10ee209c02a4015801627ac0ec886b002a015c4f94015801a047400a804f001627ac0ec886d1f7e449c4f48035006e017409286f70079005600589eb03b221c4448886f10ce146400d89d9013201444ef801513e64eac347804c802b002c02580428017003400d89d9001e15ec00a818f05c627cc0058029004e0072010c0230679006e000801b13d6016c4f3401d93ce00cc088401b802a00044f9808313cd0056006801b001a15ec46d8e8303ea1dec0f482130d1e194c02c804f2f721bdc013803f03b627a444785250e4a007419e400b802a00e2001c0030042002a030c1c70005017e1338002801b0054006405d8136002a02dc28f00150156479800280a739bc00140519862000a026c0030456002a025c12b001501264b6800a808f011c001404592ce002a021c1e5000501069af800a807f072c005403b8c9e002a01bc8df001500d694c800a8067109c005402d8ada002a015c3250005009e071800a804b02d4005402386a2000a00fcf8f0005005e1b48002800b0db400140018006000400b8004803b002c00180e30642073a002c01d056a153c00f8053004a043c0028022804b000c00a800b003a0ad42a7801f00a6003411a808f041608c401281ad124602d479040258006005400e82b5086a007c105825b01ce00340478235046602a451b84332522009413786ed016d009600a80030016007415a854f003e014c105800d011e08d411882851e4202d4004401f803a0ad42a7806501e50076001801f01a201ec00e82631e09008e00f8a51000608d405480a3005256044918023011205f200fc16f01e6007600a800d003315ec03280178016038c0088f04802b0d54001401180f6000a007c0010005001e0a3800a800b002c05a8e1a8007002c00180d3000a07fc05a856d11120702001c00b000a07fc0018015002e03741ca9875029a0624012868f017a4edc01682b8800b000c021800b002e037402c804f001e2a8c28a8571095e00140018787020e1ddc161820300660ba40cd88ad0782001c15c86a902ea00d415181b51b66061c07b83a4800f002c0018015002e03748bd82e32146001a007c0030d190016005801701ba01640278003002a) (ReplayFast.packedGroup 3 0x440118009067a049438c80c0801300140058023067a0864001800d0e32001c4368fbf0a3a00b401282450c1e5ddc8de8155008a00ec56640058042000c08e800b15d21de4002800f065600248b6804f005608e48e0860f00250026006811d0376002c5748923002a21440bd8009052a048c781400b801e002a00ac00104d1002e00a800d0006002c027802b0ef6411c0cc8e07004600c200ac2bf0006002c027802b002a09840088ee6802b003408e80030376002c027802b22da1dec0088e49002a005c37b800104d201840298a92802f003408e87951e3208c4afd85d91a1e01f41b0401580060474006802b1dce)) (q (ReplayFast.packedGroup 1 0x14003886b213205a400180010016011c54d4005800600040058ae900be2a4a000c003000a0094000804f0056008c19e832b1e610006000800d023a) (ReplayFast.packedGroup 0 0xd0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43691 : (runProg 6 (evenMask 217) (s43691,get4 s43691 0) p43691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 33] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h76 h78 h84 h87 h88 h93 h104 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1091 u87 87),(R Z4957 u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1849,(R Z6454 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7356 u16 16) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1217,(R (R Z5123 u14 14) u78 78),Z1217,Z1217⟩,⟨(R Z2046 u104 104),(R Z6772 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2780,Z7514,Z2780,Z2780⟩⟩,⟨⟨Z380,(R (R Z4132 u14 14) u78 78),Z380,Z380⟩,⟨Z1403,Z5252,Z1403,Z1403⟩,⟨(R u107 Z2234 107),(R Z6974 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,(R (R Z7674 u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨Z762,Z4648,Z762,Z762⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5856,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2363 109),(R Z7185 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1109 30),(R Z4999 u76 76),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z1888 u104 104),(R (R Z6532 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2662,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R Z273 u14 14),Z3860,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u30 Z1308 30),(R (R Z5150 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2063,(R Z6825 u88 88),Z2063,Z2063⟩,⟨Z2816,(R Z7574 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4168 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1426,Z5588,Z1426,Z1426⟩,⟨(R u43 Z2251 43),Z7027,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2989,(R (R (R Z7722 u64 64) u104 104) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4758 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,Z6086,Z1625,Z1625⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7234 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1149 23),(R (R Z5058 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1959,(R Z6666 u104 104),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z7429 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3886,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1327,(R (R Z5166 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2175,Z6887,Z2175,Z2175⟩,⟨Z2846,(R Z7620 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),Z4220,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z5669,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u45 Z2308 45),(R Z7076 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R (R Z7802 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u84 Z923 84),Z4868,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1731,Z6218,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R u23 Z1165 23),(R (R Z5093 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z1992 u104 104),(R Z6715 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2757,(R Z7474 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u87 87),(R Z4062 u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,(R (R Z5182 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z6939,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7648 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4458,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1537 30),Z5791,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2325 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3078 u64 64),(R Z7834 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4911 u14 14) u76 76) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1781,Z6336,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R Z4965 u76 76),Z1096,Z1096⟩,⟨Z1858,(R (R Z6472 u88 88) u104 104),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7372 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2051,(R Z6781 u88 88),Z2051,Z2051⟩,⟨Z2784,(R Z7552 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4140 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1409,Z5294,Z1409,Z1409⟩,⟨(R u107 Z2239 107),(R Z6978 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2973,(R Z7679 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z775,Z4688,Z775,Z775⟩,⟨(R u23 Z1590 23),Z5980,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7190 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u30 Z3165 30)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1113 30),(R Z5017 u76 76),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 Z1898 45),(R (R Z6565 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2666,(R Z7399 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u30 Z1313 30),(R (R Z5154 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2067,Z6856,Z2067,Z2067⟩,⟨Z2827,Z7584,Z2827,Z2827⟩⟩,⟨⟨Z474,(R (R Z4176 u14 14) u78 78),Z474,Z474⟩,⟨Z1440,Z5614,Z1440,Z1440⟩,⟨(R u107 Z2271 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2994,(R (R Z7753 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4762 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6116,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2486 u104 104) u128 128),Z7246,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1153 23),(R (R Z5064 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1966,(R (R Z6685 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z3998,Z328,Z328⟩,⟨Z1341,(R (R Z5170 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2179,Z6898,Z2179,Z2179⟩,⟨Z2853,Z7628,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z554 107),Z4236,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 (R u29 Z1474 29) 30),Z5754,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u45 Z2312 45),Z7092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R (R Z7811 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z934,Z4876,Z934,Z934⟩,⟨Z1756,(R Z6244 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z7299 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3359⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨(R u23 Z1170 23),(R (R Z5097 u14 14) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1996,Z6735,Z1996,Z1996⟩,⟨Z2768,(R (R Z7485 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z357,(R Z4088 u76 76),Z357,Z357⟩,⟨Z1383,(R (R Z5186 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u43 Z2221 43),Z6946,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2921 113),(R (R Z7661 u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4556,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5798,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨Z2329,Z7153,Z2329,Z2329⟩,⟨(R Z3101 u128 128),(R (R (R Z7839 u64 64) u104 104) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z4915 u14 14) u76 76) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1807,(R Z6356 u88 88),Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1100 30),(R Z4983 u76 76),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1866,(R Z6480 u88 88),Z1866,Z1866⟩,⟨Z2642,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1290,(R (R Z5132 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2055,Z6811,Z2055,Z2055⟩,⟨(R u23 Z2794 23),Z7564,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4152 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1413,Z5302,Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2979,(R Z7683 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨Z1605,Z6032,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7200,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,(R Z5024 u76 76),Z1131,Z1131⟩,⟨(R u109 Z1925 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2670 84),Z7413,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1318 30),(R (R Z5158 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6865,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),Z7608,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z505,(R (R Z4180 u14 14) u78 78),Z505,Z505⟩,⟨Z1446,Z5629,Z1446,Z1446⟩,⟨(R Z2294 u76 76),(R (R Z7056 u16 16) u88 88),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2998,(R (R (R Z7758 u64 64) u104 104) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4766 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6140,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1157 23),(R (R Z5068 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1976,Z6692,Z1976,Z1976⟩,⟨Z2731,(R (R Z7443 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z335,Z4020,Z335,Z335⟩,⟨Z1348,(R (R Z5174 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2203,Z6913,Z2203,Z2203⟩,⟨(R Z2862 u64 64),(R Z7633 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4340,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u30 (R u29 Z1520 29) 30),Z5770,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u109 Z2316 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,(R Z7818 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z972 84),Z4885,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1771,(R (R Z6272 u16 16) u104 104),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z7303 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3761,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1203 23),(R (R Z5101 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2020,(R Z6742 u104 104),Z2020,Z2020⟩,⟨Z2772,Z7490,Z2772,Z2772⟩⟩,⟨⟨Z365,(R Z4108 u76 76),Z365,Z365⟩,⟨Z1388,(R (R Z5190 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u43 Z2225 43),(R Z6959 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7665 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4584,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,Z5814,Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7843,Z3105,Z3105⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4919 u14 14) u76 76) u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u107 Z1827 107),(R (R Z6398 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R (R Z7340 u16 16) u88 88),Z2575,Z2575⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1104 30),(R Z4988 u76 76),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1884 u104 104),(R (R (R Z6489 u64 64) u88 88) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2652 u20 20),(R (R Z7386 u16 16) u104 104),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z263,Z3848,Z263,Z263⟩,⟨Z1304,(R (R Z5136 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2059,(R Z6821 u88 88),Z2059,Z2059⟩,⟨(R u23 Z2802 23),(R Z7570 u88 88),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4160 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,Z5441,Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2985,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4751 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6052,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2457 u16 16),Z7223,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),(R Z5045 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,(R Z6658 u104 104),Z1943,Z1943⟩,⟨(R u84 Z2674 84),(R Z7424 u88 88),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1323,(R (R Z5162 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7612 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4188 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1454 84),Z5639,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2300 45),Z7068,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R (R Z7767 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z908,Z4859,Z908,Z908⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6166 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1161 23),(R (R Z5072 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1988,(R (R Z6705 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2748,Z7464,Z2748,Z2748⟩⟩,⟨⟨Z348,Z4048,Z348,Z348⟩,⟨(R Z1355 u94 94),(R (R Z5178 u14 14) u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2210 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,(R Z7640 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),Z4424,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z5779,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u109 Z2321 109),(R Z7115 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4904 u14 14) u76 76) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1775,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7317 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3765,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1210 23),(R (R Z5119 u14 14) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2038,(R (R Z6763 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2776,(R Z7508 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4124 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1392,Z5239,Z1392,Z1392⟩,⟨(R u107 Z2229 107),Z6969,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,(R Z7669 u88 88),Z2947,Z2947⟩⟩,⟨⟨Z750,Z4608,Z750,Z750⟩,⟨Z1582,Z5839,Z1582,Z1582⟩,⟨(R u109 Z2357 109),(R (R Z7176 u16 16) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7850 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z4931 u76 76),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1840,Z6444,Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z7350 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1093 u93 93),(R Z4960 u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1850,(R Z6464 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z7358 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,(R (R Z5124 u14 14) u78 78),Z1221,Z1221⟩,⟨(R Z2047 u104 104),(R Z6775 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2781,(R (R Z7530 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z381,(R (R Z4137 u14 14) u78 78),Z381,Z381⟩,⟨Z1404,Z5253,Z1404,Z1404⟩,⟨(R u107 Z2235 107),(R Z6975 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R Z7675 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z772,Z4656,Z772,Z772⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5861,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R Z2381 u78 78),(R Z7186 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1110 30),(R Z5000 u76 76),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z1889 u104 104),Z6554,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u84 Z2663 84),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z276,Z3861,Z276,Z276⟩,⟨Z1309,(R (R Z5151 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2064,(R Z6826 u88 88),Z2064,Z2064⟩,⟨Z2818,(R Z7576 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z455,(R (R Z4170 u14 14) u78 78),Z455,Z455⟩,⟨Z1429,Z5595,Z1429,Z1429⟩,⟨(R u43 Z2252 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2990,(R (R Z7726 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4759 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1626 30),Z6092,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2483 u104 104),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1150 23),(R (R Z5060 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1962,(R (R (R Z6669 u64 64) u104 104) u128 128),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7430 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,(R Z3976 u76 76),Z309,Z309⟩,⟨Z1335,(R (R Z5167 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2176,(R Z6889 u88 88),Z2176,Z2176⟩,⟨Z2847,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),Z4224,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5693,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u45 Z2309 45),Z7077,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),(R Z7803 u104 104),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u84 Z924 84),Z4869,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1742,Z6220,Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z7294 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3339⟩⟩,⟨⟨⟨Z146,Z3735,Z146,Z146⟩,⟨(R u23 Z1166 23),(R (R Z5094 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z1993 u104 104),(R Z6719 u88 88),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2762,(R Z7476 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z353,(R Z4064 u76 76),Z353,Z353⟩,⟨Z1362,(R (R Z5183 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u43 Z2216 43),Z6941,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7649 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4466,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 (R Z1545 u14 14) 30),Z5792,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u109 Z2326 109),Z7149,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R Z7835 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4912 u14 14) u76 76) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1782,(R (R Z6348 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7327 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1097 30),(R Z4979 u76 76),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1859,(R Z6474 u88 88),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z7374 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3826,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 Z1273 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2052,Z6789,Z2052,Z2052⟩,⟨Z2785,(R Z7554 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4142 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1410,Z5297,Z1410,Z1410⟩,⟨(R u107 Z2240 107),(R Z6979 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2975,(R Z7680 u88 88),Z2975,Z2975⟩⟩,⟨⟨Z776,Z4692,Z776,Z776⟩,⟨Z1591,Z6014,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7191,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1115 30),(R Z5018 u76 76),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u45 Z1905 45),(R (R Z6566 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2667 84),(R (R Z7410 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨(R u30 Z1314 30),(R (R Z5155 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2068,(R Z6857 u104 104),Z2068,Z2068⟩,⟨Z2830,(R (R Z7587 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z475,(R (R Z4177 u14 14) u78 78),Z475,Z475⟩,⟨(R u84 Z1441 84),Z5615,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2273 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2995,(R Z7754 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4763 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1657,Z6120,Z1657,Z1657⟩,⟨(R u49 Z2505 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1154 23),(R (R Z5065 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1967,(R (R Z6686 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z7434,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z4000,Z330,Z330⟩,⟨Z1342,(R (R Z5171 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2197,(R (R Z6900 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2856,(R (R Z7629 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 (R u29 Z1475 29) 30),Z5756,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 Z2313 109),Z7100,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),Z7815,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨Z1768,(R (R Z6246 u16 16) u88 88),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z7300 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3758,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1171 23),(R (R Z5098 u14 14) u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2006,(R Z6736 u88 88),Z2006,Z2006⟩,⟨Z2769,(R (R Z7487 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z359,(R Z4092 u76 76),Z359,Z359⟩,⟨Z1384,(R (R Z5187 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z6947 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z7662 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4568,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1575 29),Z5802,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2330 45),Z7155,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3102,(R Z7840 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4916 u14 14) u76 76) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u107 Z1815 107),Z6372,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z4985 u76 76),Z1101,Z1101⟩,⟨Z1867,(R Z6482 u88 88),Z1867,Z1867⟩,⟨Z2645,(R (R Z7383 u16 16) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,(R (R Z5133 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2056,(R Z6812 u104 104),Z2056,Z2056⟩,⟨Z2795,(R (R Z7565 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4154 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨(R u43 Z2244 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2982,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z823,(R (R (R Z4733 u14 14) u76 76) u78 78),Z823,Z823⟩,⟨Z1608,(R Z6038 u16 16),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7201 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5028 u76 76),Z1140,Z1140⟩,⟨(R u109 Z1930 109),Z6640,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,Z7419,Z2671,Z2671⟩⟩,⟨⟨(R Z295 u78 78),Z3878,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1319 30),(R (R Z5159 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6868 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2837 u87 87),Z7609,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4182 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u84 Z1448 84),Z5632,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2297 45),(R Z7060 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,(R (R Z7762 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4767 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z6141,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2509 113),Z7276,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1158 23),(R (R Z5069 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1979,Z6694,Z1979,Z1979⟩,⟨Z2734,Z7449,Z2734,Z2734⟩⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,⟨Z1349,(R (R Z5175 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2204,(R Z6917 u16 16),Z2204,Z2204⟩,⟨(R Z2864 u64 64),(R Z7635 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z567,Z4356,Z567,Z567⟩,⟨(R u30 (R u29 Z1521 29) 30),Z5774,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u109 Z2317 109),(R Z7111 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,(R Z7820 u104 104),Z3061,Z3061⟩⟩,⟨⟨(R Z988 u87 87),Z4891,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R Z6280 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z7305 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3762,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u23 Z1204 23),(R (R Z5115 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2021,Z6745,Z2021,Z2021⟩,⟨Z2773,Z7499,Z2773,Z2773⟩⟩,⟨⟨Z366,(R Z4116 u76 76),Z366,Z366⟩,⟨Z1389,(R (R Z5191 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u107 Z2226 107),Z6963,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1579,Z5818,Z1579,Z1579⟩,⟨(R u45 Z2335 45),Z7163,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),(R (R Z7845 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z4920 u14 14) u76 76) u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u107 Z1828 107),(R Z6404 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3601,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1106 30),(R Z4989 u76 76),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1885 u104 104),(R (R (R Z6490 u64 64) u88 88) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2659,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1305 u93 93),(R (R Z5137 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2060,(R Z6822 u88 88),Z2060,Z2060⟩,⟨(R u23 Z2805 23),(R Z7571 u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4163 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1420,Z5442,Z1420,Z1420⟩,⟨(R u43 Z2248 43),(R Z7022 u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2986,Z7695,Z2986,Z2986⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4753 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6054 u88 88),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7227 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5046 u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1950,(R Z6660 u104 104),Z1950,Z1950⟩,⟨Z2675,(R Z7426 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R Z299 u78 78),Z3883,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1324 30),(R (R Z5163 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z7613,Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),Z4196,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u84 Z1457 84),Z5647,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2301 45),(R Z7070 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),(R (R Z7768 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u84 Z920 84),Z4863,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6168 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z7285,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1162 23),(R (R Z5089 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1989,(R (R Z6708 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2749,(R (R Z7467 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4050 u14 14) u76 76) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1356 u94 94),(R (R Z5179 u14 14) u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2211 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (R Z7642 u64 64) u88 88) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4432,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R u29 Z1528 29) 30),Z5783,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u109 Z2322 109),(R Z7116 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4906 u14 14) u76 76) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1778,Z6300,Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3767,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1211 23),(R (R Z5120 u14 14) u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2041,(R Z6766 u16 16),Z2041,Z2041⟩,⟨Z2777,(R Z7509 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4129 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1397,Z5240,Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,(R Z7671 u88 88),Z2957,Z2957⟩⟩,⟨⟨Z753,Z4620,Z753,Z753⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5843,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2358 109),(R Z7181 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3134 109),(R (R Z7851 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1078,(R Z4932 u76 76),Z1078,Z1078⟩,⟨Z1841,(R (R Z6446 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z7351 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4961 u76 76),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1853,(R Z6466 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z7359 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1227 u20 20),(R (R Z5125 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2048,(R Z6777 u16 16),Z2048,Z2048⟩,⟨Z2782,Z7543,Z2782,Z2782⟩⟩,⟨⟨Z384,(R (R Z4138 u14 14) u78 78),Z384,Z384⟩,⟨Z1407,Z5255,Z1407,Z1407⟩,⟨(R u107 Z2236 107),(R (R Z6976 u88 88) u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,(R (R (R (R Z7677 u64 64) u88 88) u104 104) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z773,Z4678,Z773,Z773⟩,⟨(R u29 Z1588 29),Z5956,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,(R Z5013 u76 76),Z1111,Z1111⟩,⟨Z1890,Z6560,Z1890,Z1890⟩,⟨(R u84 Z2664 84),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨Z1310,(R (R Z5152 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2065,(R Z6827 u88 88),Z2065,Z2065⟩,⟨Z2819,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z459,(R (R Z4172 u14 14) u78 78),Z459,Z459⟩,⟨Z1432,Z5611,Z1432,Z1432⟩,⟨(R u107 Z2269 107),Z7032,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2991,(R (R Z7732 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4760 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1627 30),(R (R Z6098 u64 64) u128 128),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2484 u128 128),Z7238,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1151 23),(R (R Z5061 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1964,Z6676,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7431 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z3978 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1336,(R (R Z5168 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2177,(R Z6895 u104 104),Z2177,Z2177⟩,⟨Z2850,Z7623,Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),Z4227,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u29 Z1472 29) 30),Z5695,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u45 Z2310 45),(R (R Z7081 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R Z7805 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z926,Z4871,Z926,Z926⟩,⟨Z1754,Z6226,Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3352⟩⟩,⟨⟨⟨Z152,Z3737,Z152,Z152⟩,⟨(R u23 Z1167 23),(R (R Z5095 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1994,Z6727,Z1994,Z1994⟩,⟨Z2763,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z354,(R Z4070 u76 76),Z354,Z354⟩,⟨Z1381,(R (R Z5184 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u43 Z2217 43),Z6942,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7650 u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z618,Z4476,Z618,Z618⟩,⟨Z1572,Z5796,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7836 u64 64) u104 104) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z4913 u14 14) u76 76) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1784,Z6352,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z4981 u76 76),Z1098,Z1098⟩,⟨Z1862,(R Z6476 u88 88),Z1862,Z1862⟩,⟨Z2626,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R (R Z5130 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2053,(R Z6806 u88 88),Z2053,Z2053⟩,⟨Z2786,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4144 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨(R u107 Z2241 107),(R Z6980 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2976,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z811,Z4696,Z811,Z811⟩,⟨(R u23 Z1592 23),Z6016,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7192,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z5022 u76 76),Z1127,Z1127⟩,⟨(R u109 Z1918 109),(R Z6605 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R Z7411 u88 88),Z2668,Z2668⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨Z1315,(R (R Z5156 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2069,Z6858,Z2069,Z2069⟩,⟨Z2834,Z7593,Z2834,Z2834⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4178 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1443,Z5622,Z1443,Z1443⟩,⟨(R u107 Z2274 107),Z7040,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2996,(R Z7755 u104 104),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4764 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z6124 u88 88),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2506 113),Z7255,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1155 23),(R (R Z5066 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1969,(R (R Z6687 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z7440,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,⟨Z1343,(R (R Z5172 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2201,Z6902,Z2201,Z2201⟩,⟨Z2859,Z7630,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z557 107),Z4248,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1477 29),Z5757,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z7104,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R (R Z7816 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u84 Z970 84),Z4879,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1769,(R (R Z6248 u16 16) u88 88),Z1769,Z1769⟩,⟨Z2522,(R (R Z7301 u16 16) u104 104),Z2522,Z2522⟩,Z3378⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3759,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1172 23),(R (R Z5099 u14 14) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2017,Z6740,Z2017,Z2017⟩,⟨Z2770,(R (R Z7488 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z360,(R Z4100 u76 76),Z360,Z360⟩,⟨Z1385,(R (R Z5188 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u43 Z2223 43),Z6956,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7663 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4572,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1576 29),Z5803,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2331 45),(R Z7158 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3103 u128 128),(R (R (R Z7841 u64 64) u104 104) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4917 u14 14) u76 76) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u107 Z1818 107),Z6386,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,(R Z4986 u76 76),Z1102,Z1102⟩,⟨Z1877,(R Z6484 u88 88),Z1877,Z1877⟩,⟨(R Z2650 u20 20),(R (R Z7384 u16 16) u104 104),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨(R Z1301 u93 93),(R (R Z5134 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2057,Z6813,Z2057,Z2057⟩,⟨(R u23 Z2796 23),(R Z7567 u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4156 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1416,Z5438,Z1416,Z1416⟩,⟨(R u43 Z2245 43),Z7018,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,(R Z7685 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4738 u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1617,(R Z6040 u16 16),Z1617,Z1617⟩,⟨Z2435,(R Z7215 u88 88),Z2435,Z2435⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5042 u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1931 109),(R Z6653 u104 104),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2672 84),(R (R Z7422 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R u30 Z1320 30),(R (R Z5160 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6871 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),Z7610,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4184 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u84 Z1450 84),Z5634,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),(R (R Z7062 u16 16) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3005 43),Z7763,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z906 u20 20),Z4835,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z6160,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z7280 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1159 23),(R (R Z5070 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1986,Z6696,Z1986,Z1986⟩,⟨Z2742,Z7451,Z2742,Z2742⟩⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,⟨Z1353,(R (R Z5176 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2205,(R Z6919 u16 16),Z2205,Z2205⟩,⟨(R Z2865 u64 64),(R (R Z7637 u88 88) u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z573,Z4364,Z573,Z573⟩,⟨(R u30 (R u29 Z1523 29) 30),Z5776,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u109 Z2319 109),(R (R Z7112 u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,(R Z7821 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1017 84),Z4894,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1773,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3395⟩⟩,⟨⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u23 Z1205 23),(R (R Z5117 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2022,(R Z6748 u16 16),Z2022,Z2022⟩,⟨Z2774,(R (R Z7500 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z369,(R Z4120 u76 76),Z369,Z369⟩,⟨Z1390,(R (R Z5192 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u107 Z2227 107),Z6967,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R (R Z7667 u88 88) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),Z4600,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1580 23),Z5819,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2337 45),Z7164,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3113 45),(R (R Z7847 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1042,(R Z4924 u76 76),Z1042,Z1042⟩,⟨Z1833,Z6424,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R Z4992 u76 76),Z1107,Z1107⟩,⟨(R Z1886 u104 104),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2660,(R Z7388 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z271 u14 14),Z3858,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1306 u93 93),(R (R Z5148 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2061,(R (R Z6823 u88 88) u104 104),Z2061,Z2061⟩,⟨(R u23 Z2807 23),(R (R Z7572 u88 88) u104 104),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4164 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,Z5451,Z1423,Z1423⟩,⟨(R u43 Z2249 43),(R Z7024 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2987,(R (R Z7696 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4755 u14 14) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R Z1623 u87 87),(R Z6056 u88 88),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7228 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u94 94),(R Z5048 u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1955,(R Z6662 u104 104),Z1955,Z1955⟩,⟨Z2681,(R Z7427 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u30 Z1325 30),(R (R Z5164 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2155,(R Z6885 u16 16),Z2155,Z2155⟩,⟨Z2843,(R (R Z7617 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4204,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1462 u76 76),Z5650,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2306 45),Z7074,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R Z7797 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u84 Z921 84),Z4864,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6184,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1163 23),(R (R Z5090 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z1990 u104 104),(R (R Z6710 u64 64) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2750,Z7469,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4052 u14 14) u76 76) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1358 u94 94),(R (R Z5180 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2212 43),Z6933,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7644 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4450,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1532 30),Z5786,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2323 109),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3076,(R (R Z7831 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4908 u14 14) u76 76) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1779,(R Z6302 u88 88),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨Z194,Z3773,Z194,Z194⟩,⟨Z1215,(R (R Z5121 u14 14) u78 78),Z1215,Z1215⟩,⟨(R Z2043 u104 104),(R (R Z6767 u16 16) u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2778,(R Z7510 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4130 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1398,Z5242,Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R Z6971 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z756,Z4636,Z756,Z756⟩,⟨(R u29 Z1584 29),Z5846,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2360 109),(R Z7183 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3137 109),(R (R Z7852 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z4936 u76 76),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1843,(R Z6450 u88 88),Z1843,Z1843⟩,⟨(R u113 Z2603 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z4963 u76 76),Z1095,Z1095⟩,⟨Z1856,(R (R Z6470 u88 88) u104 104),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5126 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2050,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2050,Z2050⟩,⟨Z2783,(R (R Z7545 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z390,(R (R Z4139 u14 14) u78 78),Z390,Z390⟩,⟨Z1408,Z5276,Z1408,Z1408⟩,⟨(R u107 Z2238 107),(R Z6977 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,(R Z7678 u88 88),Z2971,Z2971⟩⟩,⟨⟨Z774,Z4680,Z774,Z774⟩,⟨(R u23 Z1589 23),Z5976,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7189,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1112 30),(R Z5014 u76 76),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 Z1892 45),Z6562,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2665,Z7398,Z2665,Z2665⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨(R u30 Z1312 30),(R (R Z5153 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2066,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2066,Z2066⟩,⟨Z2821,Z7580,Z2821,Z2821⟩⟩,⟨⟨Z463,(R (R Z4174 u14 14) u78 78),Z463,Z463⟩,⟨(R Z1435 u20 20),Z5613,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2270 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2993,(R (R Z7747 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4761 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1636 30),(R (R Z6100 u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7240,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1152 23),(R (R Z5063 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1965,Z6682,Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R Z7432 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z3980 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1337,(R (R Z5169 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2178,Z6896,Z2178,Z2178⟩,⟨Z2852,(R (R Z7626 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z551 107),Z4232,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z5697,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u45 Z2311 45),Z7091,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z927,Z4872,Z927,Z927⟩,⟨Z1755,(R Z6240 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z7296 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩⟩,⟨⟨⟨Z156,Z3738,Z156,Z156⟩,⟨(R u23 Z1168 23),(R (R Z5096 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z1995 u104 104),(R Z6732 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2764,Z7484,Z2764,Z2764⟩⟩,⟨⟨Z356,(R Z4084 u76 76),Z356,Z356⟩,⟨Z1382,(R (R Z5185 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u43 Z2218 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4496,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1573 29),Z5797,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2328 109),(R Z7152 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),(R Z7837 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R (R Z4914 u14 14) u76 76) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u43 Z1789 43),(R Z6354 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1099,(R Z4982 u76 76),Z1099,Z1099⟩,⟨Z1863,(R Z6478 u88 88),Z1863,Z1863⟩,⟨Z2628,(R Z7379 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1284,(R (R Z5131 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2054,Z6810,Z2054,Z2054⟩,⟨Z2787,Z7561,Z2787,Z2787⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4150 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1412,Z5300,Z1412,Z1412⟩,⟨Z2242,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2242,Z2242⟩,⟨Z2978,(R Z7682 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z812,Z4716,Z812,Z812⟩,⟨Z1604,Z6020,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7198,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z5023 u76 76),Z1128,Z1128⟩,⟨(R u109 Z1924 109),Z6620,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2669 84),Z7412,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨Z1317,(R (R Z5157 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),(R (R Z7596 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z495,(R (R Z4179 u14 14) u78 78),Z495,Z495⟩,⟨(R u84 Z1444 84),Z5623,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2276 107),(R Z7041 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2997,(R Z7756 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z883,(R (R Z4765 u14 14) u78 78),Z883,Z883⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),Z6132,(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1156 23),(R (R Z5067 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1975,Z6690,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7442,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,⟨Z1347,(R (R Z5173 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2202,(R Z6905 u88 88),Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R (R Z7631 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4318,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1492 29),Z5769,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2315 109),Z7105,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R (R Z7817 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z971 84),Z4884,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1770,(R (R Z6270 u16 16) u104 104),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z7302 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,⟨(R u23 Z1173 23),(R (R Z5100 u14 14) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2018,Z6741,Z2018,Z2018⟩,⟨Z2771,(R Z7489 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z363,(R Z4104 u76 76),Z363,Z363⟩,⟨Z1387,(R (R Z5189 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2930 113),(R Z7664 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z724,Z4576,Z724,Z724⟩,⟨(R u23 Z1577 23),Z5807,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2332 45),(R Z7160 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3104 u128 128),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z4918 u14 14) u76 76) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1819 107),Z6392,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1103 30),(R Z4987 u76 76),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1879,(R Z6486 u88 88),Z1879,Z1879⟩,⟨(R Z2651 u20 20),(R (R Z7385 u16 16) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z247,Z3843,Z247,Z247⟩,⟨(R Z1302 u93 93),(R (R Z5135 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2058,(R (R Z6817 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u23 Z2797 23),(R Z7568 u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4158 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1417,Z5440,Z1417,Z1417⟩,⟨(R u43 Z2246 43),Z7019,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2984,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4749 u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),Z6048,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2456 u64 64),(R Z7221 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5044 u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1939,(R Z6655 u104 104),Z1939,Z1939⟩,⟨(R u84 Z2673 84),(R Z7423 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,(R (R Z5161 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),(R (R Z7611 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4186 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1452,Z5636,Z1452,Z1452⟩,⟨(R u45 Z2299 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R (R Z7765 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z907 u20 20),Z4836,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6165 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7281 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1160 23),(R (R Z5071 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1987,(R (R Z6698 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2745,(R (R Z7452 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R Z347 u87 87),Z4044,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1354 u94 94),(R (R Z5177 u14 14) u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2206,(R (R Z6920 u16 16) u88 88),Z2206,Z2206⟩,⟨(R Z2866 u64 64),(R Z7639 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨(R u30 (R u29 Z1524 29) 30),Z5777,(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u109 Z2320 109),(R Z7114 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4901,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1774,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z7312 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3764,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u23 Z1209 23),(R (R Z5118 u14 14) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2035,(R Z6758 u104 104),Z2035,Z2035⟩,⟨Z2775,(R Z7501 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z372,(R (R Z4122 u14 14) u78 78),Z372,Z372⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u107 Z2228 107),Z6968,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7668 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),Z4604,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1581 23),Z5828,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2356 109),Z7167,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7848 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z4930 u76 76),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1837,Z6440,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7345 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z4996 u76 76),Z1108,Z1108⟩,⟨Z1887,Z6518,Z1887,Z1887⟩,⟨(R u84 Z2661 84),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z272 u14 14),Z3859,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1307,(R (R Z5149 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2062,(R Z6824 u88 88),Z2062,Z2062⟩,⟨Z2815,(R Z7573 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4166 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,Z5494,Z1425,Z1425⟩,⟨(R u43 Z2250 43),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2988,(R (R Z7711 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4756 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6062,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7232 u88 88) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5054 u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1956,(R Z6664 u104 104),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z7428 u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3885,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u30 Z1326 30),(R (R Z5165 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2173,Z6886,Z2173,Z2173⟩,⟨Z2844,(R Z7618 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨(R u30 (R u29 Z1467 29) 30),Z5652,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2307 45),Z7075,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),Z7798,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u84 Z922 84),Z4866,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6194,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩⟩,⟨⟨⟨Z139,Z3724,Z139,Z139⟩,⟨(R u23 Z1164 23),(R (R Z5092 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z1991 u104 104),Z6713,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2754,(R (R Z7473 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u87 87),(R Z4056 u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1359 u94 94),(R (R Z5181 u14 14) u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2213 43),(R Z6934 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7646 u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z589,Z4452,Z589,Z589⟩,⟨(R u30 Z1534 30),Z5789,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2324 109),Z7125,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3077 u64 64),(R Z7833 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z4909 u14 14) u76 76) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1780,(R Z6304 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z7325 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,(R (R Z5122 u14 14) u78 78),Z1216,Z1216⟩,⟨(R Z2044 u104 104),(R Z6771 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2779,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4131 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1399,Z5245,Z1399,Z1399⟩,⟨(R u107 Z2233 107),(R Z6972 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2959,(R (R Z7673 u88 88) u104 104),Z2959,Z2959⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u29 Z1585 29),Z5854,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2361 109),(R Z7184 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z4953 u76 76),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1847,(R Z6452 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z7354 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43691 ok43691)
