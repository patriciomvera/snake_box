import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s39315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 846774597621006374) (lf 57349)) (node (lf 88521357615255) (lf 684626310076760080) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671898730668) (lf 7822347328837284118582) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1007691) (lf 1044938476770623496) (lf 1007691) (lf 1007691))) (node (node (lf 79791760605864921497911300) (lf 3195187) (lf 1071986461069115448) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 9297915701458217795608) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 950357387037261832) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 1098981672567603212) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3211625) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228177935) (lf 12214255644) (lf 4228177935) (lf 4228177935)) (node (lf 114912724033677) (lf 122608164306980) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 1098968476816801812) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509573) (lf 878307491057238046) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 7379562412976084877352) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322190992) (lf 630578718380752904) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443662517) (lf 114359947362360) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1204363) (lf 3178765) (lf 8781695105466144456742) (lf 1204363)) (node (lf 123705863954577) (lf 94567664025616) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 116560715481146) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 846754804666581004) (lf 1663131) (lf 1663131))) (node (node (lf 92919001391241) (lf 3473729) (lf 1071986466303623276) (lf 92919001391241)) (node (lf 15637749925) (lf 100065759117336) (lf 15637749925) (lf 15637749925)) (node (lf 99135164195684672269221896) (lf 950367282910494732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 1044923084010487822) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431687) (lf 3309941) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 954875276826345500) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1004417077522071594) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 129754989428756) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282175639) (lf 13087637548) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 7527082324569524437036) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 8781289765007005958152) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684411689229664310) (lf 1044942876427747396) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 4630814725) (lf 3473689) (lf 7674728333653995716650) (lf 4630814725)) (node (lf 1351717) (lf 8265042144118633463824) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 113262583201856) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980386013) (lf 936836692819181580) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 112160387203096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906121) (lf 116011630624788) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 103363622928398) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080250851340) (lf 878307490117713936) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 6863008549520194945170) (lf 92369580261406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 127558314950712) (lf 44535523156041) (lf 44535523156041)) (node (lf 909415) (lf 1071946882005975076) (lf 909415) (lf 909415))) (node (node (lf 10330573028832560971784) (lf 13087719478) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105016045559987) (lf 102266661453876) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777863) (lf 1062937482117349384) (lf 1777863) (lf 1777863)) (node (lf 16980599027) (lf 7674593222366639472676) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 104466221613112) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 927825091356753944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 9298167931624653324364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 7010528436916257636364) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217805837) (lf 3473751) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992677) (lf 1008898681950502940) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162629) (lf 116011631378500) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 90170691190804) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 100066497314844) (lf 10805715081) (lf 10805715081)) (node (lf 11363716797751741415444) (lf 112160789856286) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510223433) (lf 950373883335802942) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 882798996190953514) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550660251) (lf 13423370312) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 8781397851398063046664) (lf 6510288969) (lf 6510288969)) (node (lf 16980549869) (lf 855787294299766820) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 1062940778772758566) (lf 155655)) (node (lf 105014166282383) (lf 7600743184681767469072) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 123157516910646) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432583) (lf 3424567) (lf 1062953978281427006) (lf 84122371432583)) (node (lf 57727112241161) (lf 7084360455804573614104) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1004407179635572744) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 8560226075896518934540) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204103) (lf 3244397) (lf 17043571204103) (lf 17043571204103)) (node (lf 1360147564766511118) (lf 918839882200645660) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 130306960629957) (lf 950352991003951142) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 97860293378068) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 1134996726899245086) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015642841239) (lf 7822320299542938452008) (lf 105015642841239) (lf 105015642841239)) (node (lf 696403) (lf 7674476113383164837896) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 134151156957240) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 3162383) (lf 882798990016839722) (lf 1597587)) (node (lf 1008894837821472912) (lf 7527091316375616405520) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 864796144299327646) (lf 7600959383852160712768) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 8707502790911056789516) (lf 6510321749) (lf 6510321749))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 8707800059272789360708) (lf 6198790635083801870468)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 122606285078542) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 846766899428884494) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 3187075) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92484965266054652776169490) (lf 954876376337989660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858300615) (lf 1098994318964588586) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639725) (lf 1098992666072973332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282224791) (lf 12080144436) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 100067101294636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098997070630109380) (lf 882780298318872584) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880247) (lf 1044949473497514064) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 8781695107665167712298) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 112159850332176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575585) (lf 123158187999296) (lf 12953575585) (lf 12953575585)) (node (lf 1135030266232471756) (lf 1098966279404814348) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624270987) (lf 3440975) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 116558433779736) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 116009483894820) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 936852086116188174) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956877) (lf 13087408144) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 98966650126366) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 122608298721342) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 103365234393126) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 118757994471574) (lf 13087752250) (lf 118757994471574) (lf 118757994471574)) (node (lf 103916399648939) (lf 7822284277342989189172) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023635) (lf 738665109437841416) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 846770199440212004) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 129754989428792) (lf 13356032135)) (node (lf 3691323431) (lf 10200776728) (lf 3691323431) (lf 3691323431)) (node (lf 112713432342661) (lf 123159127523406) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272225) (lf 801717703244398604) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000834017453136196747268) (lf 3539291) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906349229) (lf 11543085084) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 127557510103144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 10737877012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7674566190327676371080) (lf 112163272884252) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702859460773) (lf 123155906297886) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858317001) (lf 950373883738456132) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 1071950180540858410) (lf 16846315699) (lf 16846315699))) (node (node (lf 1279038238836817932) (lf 1008919579315667022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227823600260169882) (lf 7527136373262611120182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 7674611221371986198536) (lf 14564368585) (lf 14564368585)) (node (lf 16980484285) (lf 1062952877159186468) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1044938478783889446) (lf 1138821)) (node (lf 8191210140627843104918) (lf 927820693310242832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 8265006138411358617658) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 8707800026287440527368) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3359035) (lf 1062957276816310340) (lf 110511187370119)) (node (lf 57728185999369) (lf 8264952076524132401176) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 1044957718224109576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 8781695091172493295628) (lf 1990851) (lf 1990851))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 12953428113) (lf 12885426204) (lf 12953428113) (lf 12953428113)) (node (lf 8707854109071898132676) (lf 1004407181648838694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 12616925204) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677910023) (lf 10603749406) (lf 1677910023) (lf 1677910023)) (node (lf 855784546461073558) (lf 112161460944936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728659) (lf 720654014831771656) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 127555966599272) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 882808892466692138) (lf 1409359877)) (node (lf 303139) (lf 102264245534736) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 738678309214519308) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 105563317338136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 1004417075643023374) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 8560036925811680657422) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764486) (lf 3416479) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617462112403) (lf 1008922871206674460) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 1044951123972915250) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 801730904363253796) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616424) (lf 8265060173910305767468) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974937) (lf 747685508200841224) (lf 974937) (lf 974937)) (node (lf 2007273) (lf 1062977066146562152) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1105927) (lf 3522845) (lf 1098976173398360114) (lf 1105927)) (node (lf 125905692598437) (lf 138548129792016) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581217) (lf 112163608428616) (lf 1581217) (lf 1581217)) (node (lf 1843423) (lf 7231862344203410636812) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 1351139264859242508) (lf 927828389891653660) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5302231115) (lf 116010423418930) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 7674701296663068655630) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 864780748853870616) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 7084387480700872769566) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 122609506680912) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976937) (lf 1044926383753330726) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 112162266251316) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 8560027915313891016712) (lf 1826967) (lf 1826967)) (node (lf 1711436586065756268) (lf 846774597486788644) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 40133315338247) (lf 3162411) (lf 936856480001851448) (lf 40133315338247)) (node (lf 127005875298439) (lf 7526983234382605828120) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 138553498501216) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 936825693676175372) (lf 942181) (lf 942181))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 1008905279020367900) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 134154579869812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 127554087092244) (lf 15638241481) (lf 15638241481))) (node (node (lf 945853788618670227) (lf 123158389325852) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134152566751396) (lf 7084369471799921393704) (lf 134152566751396) (lf 134152566751396)) (node (lf 114912858284177) (lf 1071972723750453328) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727329300565) (lf 882803394237464626) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478164980977407000588) (lf 14228414548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100906021045) (lf 9298023804341949300790) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843417) (lf 855758700152291336) (lf 1843417) (lf 1843417)) (node (lf 9335178535360133824700) (lf 8707718976887310499876) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 8560226090190170095654) (lf 1138823)) (node (lf 88521357598865) (lf 7084261372214724771856) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341791) (lf 109963645616186) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 8781713103371979554824) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499205) (lf 3350935) (lf 1071971073140834384) (lf 110510650499205)) (node (lf 11342766217) (lf 7084369463003828371480) (lf 11342766217) (lf 11342766217)) (node (lf 57730333745221) (lf 950352989259120652) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 747685508603494414) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370651179753903570950) (lf 3539313) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11544101008) (lf 1008916274136809500) (lf 11544101008) (lf 11544101008)) (node (lf 8707854107422429315212) (lf 116011094589482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501035) (lf 104466221613076) (lf 8389501035) (lf 8389501035))) (node (node (lf 3691241495) (lf 13087604776) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220062870) (lf 123156577386536) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762089264516544363790356) (lf 7010402333927667777544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 936853186835775550) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 1071960076816597034) (lf 2483134469)) (node (lf 1351843) (lf 8265006115321614434320) (lf 1351843) (lf 1351843)) (node (lf 21475369022) (lf 112163071557696) (lf 21475369022) (lf 21475369022)) (node (lf 6241755165) (lf 87970325921804) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3457353) (lf 2885787659) (lf 2885787659)) (node (lf 837764100167843978) (lf 8265042148516679974936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502109321) (lf 116009617113108) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 7674611224670521081870) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3539325) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602810945683) (lf 15033171996) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 14966816824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 882795697656070180) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573011789929414664) (lf 1008913531129298998) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 138550008840236) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 103364831543304) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 1099008062188847212) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 1062952878098710578) (lf 9597689991)) (node (lf 125906229502117) (lf 819738698689249304) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 8560036924712169029644) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957921293) (lf 3490133) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 10603446300) (lf 15906218155) (lf 15906218155)) (node (lf 15772278987) (lf 14161510560) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 8781587005880947834894) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940489) (lf 10201096216) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 7822284265248361283614) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 129757338894444) (lf 44535388905489) (lf 44535388905489)) (node (lf 202317522370664) (lf 801734202898137130) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 3959660571) (lf 13087801408) (lf 3959660571) (lf 3959660571)) (node (lf 138001528610987) (lf 116560312827956) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 846767998537875464) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599029) (lf 1044925280483213348) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 1071971067906097208) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 6715371531134182948888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 116009215262728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 936852085981970444) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 3539297) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449436199) (lf 864791188308672540) (lf 7449436199) (lf 7449436199)) (node (lf 112713566560397) (lf 950357388916310052) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 801730896981164052) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004497941) (lf 1597468) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 8264961092519480180776) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 1099008065611399276) (lf 123709085556881) (lf 123709085556881)) (node (lf 112434676543674628493180980) (lf 1098976176351641650) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905971885) (lf 109963377180726) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777817) (lf 1071931485487300616) (lf 1777817) (lf 1777817)) (node (lf 1843393) (lf 9002947946860493013028) (lf 1843393) (lf 1843393)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 103365233541158) (lf 90117)) (node (lf 88521357615247) (lf 6715299469142098378768) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135011022429913260) (lf 113261912113206) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 614427) (lf 1062952875280138248) (lf 614427) (lf 614427))) (node (node (lf 79791760605869319544422404) (lf 3227955) (lf 1099008059235991608) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 116007603994632) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 7674701295563557027852) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600039) (lf 864793387331960860) (lf 7449600039) (lf 7449600039)) (node (lf 130306960662733) (lf 1004407181514620964) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 103365233393684) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322158224) (lf 846753704886501384) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664576181) (lf 127554087092280) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1335435) (lf 3195149) (lf 8781713119864653971494) (lf 1335435)) (node (lf 106113677861009) (lf 7084360451406527102992) (lf 106113677861009) (lf 106113677861009)) (node (lf 105015911309471) (lf 123157785346106) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 7010402336126691033100) (lf 2056347) (lf 2056347))) (node (node (lf 110511187435657) (lf 3506497) (lf 8560226103384309628990) (lf 110511187435657)) (node (lf 128104447385737) (lf 7084387477402337886232) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754491495030974873608) (lf 950373879980359692) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693605) (lf 1062937482520002574) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 1008918473160097820) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 1044951123436044330) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 134153036005396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 7822230229749414133804) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 87970057191432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023667) (lf 1062957274937262148) (lf 2023667) (lf 2023667)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 8707800044979138199594) (lf 9463472261)) (node (lf 29140078370853) (lf 109960827043856) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575613) (lf 8265096213702441074752) (lf 12953575613) (lf 12953575613)) (node (lf 14832804045) (lf 1044923083876270092) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 7822347312344609701912) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 116012436029460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 1071934784022183950) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250851336) (lf 9663963152) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8929061901273753084066) (lf 6641602572536254922782) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 129756532932664) (lf 53331750412365) (lf 53331750412365)) (node (lf 909391) (lf 1098968479770247204) (lf 909391) (lf 909391))) (node (node (lf 88520954929289) (lf 12482723875) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559979) (lf 7379562419573154644020) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023641) (lf 1071944681372106760) (lf 2023641) (lf 2023641)) (node (lf 16980599019) (lf 8560036937906308562980) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 107764756545592) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 954846689523630104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 7674611223571009454092) (lf 15101305041) (lf 15101305041))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185293) (lf 1134999473395925020) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 122608701145156) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274569) (lf 91270202834964) (lf 7047274569) (lf 7047274569))) (node (node (lf 114909770817673) (lf 107214597963804) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996995749) (lf 113260301500446) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750363153) (lf 1004417078864248894) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 936842191719497770) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 1135019269370642508) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 7822257256844736544822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288921) (lf 765686707202113544) (lf 6510288921) (lf 6510288921)) (node (lf 16980549853) (lf 882808892064038948) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 1071947978161717286) (lf 155659)) (node (lf 87421577519247) (lf 83572547584016) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 138550679928886) (lf 4362592315) (lf 4362592315)) (node (lf 1810643) (lf 8781532959386884407304) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454791) (lf 3178809) (lf 1071961177536184382) (lf 92918464454791)) (node (lf 31338833158153) (lf 7379508360984463310872) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 950373879711924232) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 8707800028486463782924) (lf 1990891) (lf 1990891))) (node (node (lf 43431850270727) (lf 3285391) (lf 43431850270727) (lf 43431850270727)) (node (lf 1360147564766478350) (lf 927847081589604380) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 121509793800333) (lf 122606687027238) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 103366038798356) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 135802505322675) (lf 109962437656616) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 8559919828922833928200) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 104466222415934) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 1044928579018096682) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 7822239221555506102288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105565935583390) (lf 7822320312737077985344) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321741) (lf 8781289767206029213708) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 8707908152260916215888) (lf 7379382255801213173892)) (node (lf 3959791659) (lf 7527136356769936703512) (lf 3959791659) (lf 3959791659)) (node (lf 128106595147973) (lf 950352989393338382) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 7674584203072756809742) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319406406334308386) (lf 1008919572671741980) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858300559) (lf 116010422566962) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307900154029) (lf 1099008059235991572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 102266124582956) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098999269653364932) (lf 936823494652624904) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 1062963872007028816) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 8781713122063677227050) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 8265069165716397735952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559201) (lf 138551351017536) (lf 12953559201) (lf 12953559201)) (node (lf 794719) (lf 738667308461096972) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3457359) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 123155503644696) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 122606553661476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 1044938477173276686) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059469) (lf 89620398440472) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 7084369466302363254814) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 116011631607876) (lf 5436465225) (lf 5436465225)) (node (lf 16040935630) (lf 855775199403425830) (lf 16040935630) (lf 16040935630))) (node (node (lf 118757524684936) (lf 900827140743299136) (lf 118757524684936) (lf 118757524684936)) (node (lf 103916399648923) (lf 8265006135112823734324) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728663) (lf 846766899026231304) (lf 1728663) (lf 1728663)) (node (lf 1135045111048913082) (lf 7010528450110397169700) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 130854501072952) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 6198817661073102192664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 138552290541646) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 103363488710668) (lf 15101206689) (lf 15101206689))) (node (node (lf 95117487743115) (lf 3318163) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218125) (lf 819754091852234780) (lf 15906218125) (lf 15906218125)) (node (lf 100344237589254090412032012) (lf 129756533358700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 12617777172) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 116559171977244) (lf 3422724115) (lf 3422724115)) (node (lf 103366241173668) (lf 138549069316126) (lf 103366241173668) (lf 103366241173668)) (node (lf 123709085573325) (lf 1062965523690389572) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 1098971778305130538) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557187765) (lf 7600923349557583544374) (lf 106115557187765) (lf 106115557187765)) (node (lf 1777877) (lf 8781415865796572561416) (lf 1777877) (lf 1777877)) (node (lf 16980353213) (lf 1071960076413943844) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1062952877293404198) (lf 1204357)) (node (lf 8191210140627843104910) (lf 1008885487810871312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 105565599039546) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 8781587002582412951560) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111943) (lf 3391803) (lf 1071964476071067716) (lf 110512261111943)) (node (lf 11342766245) (lf 9297969744653746339864) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 950337596096102412) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 8781713105571002810380) (lf 1990819) (lf 1990819))) (node (node (lf 2080497675) (lf 3457393) (lf 2080497675) (lf 2080497675)) (node (lf 12953395345) (lf 918844280247222300) (lf 12953395345) (lf 12953395345)) (node (lf 8117504253868195217548) (lf 1044957720237375526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 114354578456596) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 13087522846) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161190) (lf 113260972589096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 6124958618387998687240) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 129754989854828) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 936852087995236394) (lf 2483101701)) (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 7600977398250670227520) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369941) (lf 747685508469276684) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 7527172385566955733016) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 1062972117136277518) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 8781397854696597929998) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394254614662) (lf 3441021) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602945179827) (lf 1135023662652096540) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 1062965522482430002) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 90170691354660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759285257) (lf 954863182198259747) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 112161729380396) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 729111) (lf 765699906710355976) (lf 729111) (lf 729111)) (node (lf 2007257) (lf 1071984265401319528) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 855787295239290930) (lf 1006706695)) (node (lf 99517145063557) (lf 711652306021744664) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 8265069196502723313736) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 7674584201973245181964) (lf 1827023) (lf 1827023))) (node (node (lf 15944059559947) (lf 3391829) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234469) (lf 954849988058529820) (lf 11611234469) (lf 11611234469)) (node (lf 13893214411) (lf 122607493185586) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 8781505941087655018510) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805715087) (lf 878307490654584856) (lf 10805715087) (lf 10805715087)) (node (lf 29140480991253) (lf 102265185058846) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 127557510332520) (lf 5436465169) (lf 5436465169)) (node (lf 7449976913) (lf 1062940782262845478) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080612379) (lf 1008913531800387648) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276699) (lf 7822347327737772490804) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 8781388844198808289288) (lf 2023623) (lf 2023623)) (node (lf 1711436586065756252) (lf 9002812838871671652388) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 22541666164743) (lf 3244331) (lf 1062957271447273528) (lf 22541666164743)) (node (lf 819747502366670982) (lf 7822131139562495524888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670172896167502018) (lf 116009886015530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827459) (lf 1044912086343680012) (lf 827459) (lf 827459))) (node (node (lf 112709673787525) (lf 3473761) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 1135006070465789980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 134155385176180) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 129753110380564) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004465171) (lf 138549404860444) (lf 29139004465171) (lf 29139004465171)) (node (lf 134153036538020) (lf 7379517376979811090472) (lf 134153036538020) (lf 134153036538020)) (node (lf 123709085573265) (lf 1071979320820219984) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329169461) (lf 936846589766008882) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072873654419468) (lf 14227767363) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 139100906021037) (lf 105565330604086) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272217) (lf 936823494652919816) (lf 15101272217) (lf 15101272217)) (node (lf 2072801) (lf 8560226089090658467876) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 8707800042780114944038) (lf 1204359)) (node (lf 106113677910169) (lf 86871082516496) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228309023) (lf 112162668904506) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 720654015100207116) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325701) (lf 3375425) (lf 1062977068025610344) (lf 92919001325701)) (node (lf 15637749927) (lf 7379517368183718068248) (lf 15637749927) (lf 15637749927)) (node (lf 57729259970569) (lf 950357387305697292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 765699907113009166) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3178869) (lf 87420906365067) (lf 87420906365067)) (node (lf 12886311056) (lf 1135017065582231580) (lf 12886311056) (lf 12886311056)) (node (lf 8707854109071898083468) (lf 950363986388828202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 107764756545556) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893331) (lf 918841537910636588) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558581) (lf 138549740404776) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 7674485120582419595272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298262528114529304756) (lf 1062953976402378814) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 1098981674580869162) (lf 4630618117)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 7822347334334842257472) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369885) (lf 103364831576076) (lf 8389369885) (lf 8389369885))) (node (node (lf 2885804043) (lf 3375437) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578930204834) (lf 109961363914776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 116009885581332) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 8560054940210190172174) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3383707) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 16912449564) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 122608297689144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930401964) (lf 936838893184614436) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330573028832560988180) (lf 12214255651) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104751532957909018) (lf 7084369478396991160372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103367511432038938879508502) (lf 882793497022201864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615731) (lf 747687701855387684) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 1098981675117740082) (lf 10134560903)) (node (lf 125906229436549) (lf 864774695634042904) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8781397853597086302220) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 864783491727163420) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 14966816928) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 8707908115977032499214) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864357) (lf 8265006123018195828766) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 130856045215854) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370640) (lf 93469226237994) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 3959676955) (lf 954873085252239432) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 9298167918430513791028) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 7010510420318724866056) (lf 6510288981) (lf 6510288981)) (node (lf 16980599021) (lf 1062939679261130788) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 1098992666072973368) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 7084306412609045069848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 87970057805832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1044938477039058956) (lf 1925349) (lf 1925349))) (node (node (lf 918813498284261508) (lf 3260771) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210703) (lf 918834384642424860) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871693) (lf 116009483042852) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 90163711868948) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 878300893987373086) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508531) (lf 100066832859176) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085524113) (lf 720652915320127496) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101521842143284) (lf 12617777208) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044787683500) (lf 7822338321638029361206) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761931) (lf 1098953083654176776) (lf 761931) (lf 761931)) (node (lf 16913268928) (lf 8781695104366632828964) (lf 16913268928) (lf 16913268928)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 855775192826708006) (lf 155653)) (node (lf 105014166282395) (lf 7379382255796850196496) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671898681516) (lf 9298113876334496874550) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1007643) (lf 1071960074534895624) (lf 1007643) (lf 1007643))) (node (node (lf 79791760605869320014209030) (lf 3391797) (lf 936853188714823742) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 6715389545532692463640) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 116011094310920) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 8707718963693170966540) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 7449403407) (lf 12482723868) (lf 7449403407) (lf 7449403407)) (node (lf 121510062301325) (lf 1044957720103157796) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 93462246801428) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840614172431630340) (lf 954870333990141982) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 105564391079976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 7010393326728413020168) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 134706483601589) (lf 129753110380600) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597579) (lf 3244301) (lf 846774597889441834) (lf 1597579)) (node (lf 123705863905425) (lf 98965710602256) (lf 123705863905425) (lf 123705863905425)) (node (lf 864796144299327646) (lf 138550948364346) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956932425629850) (lf 7674485122781442850828) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261177481) (lf 3522881) (lf 9002947961154144174142) (lf 110512261177481)) (node (lf 15637749897) (lf 7822257240352062128152) (lf 15637749897) (lf 15637749897)) (node (lf 99135754527527676485877768) (lf 1062965519932293132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1071944681774759950) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955787) (lf 3277175) (lf 113810124955787) (lf 113810124955787)) (node (lf 30240126951443) (lf 1135019264605519900) (lf 30240126951443) (lf 30240126951443)) (node (lf 100949364644900102929465358) (lf 1062965521945559082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 1062963868517138452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159251) (lf 12080021539) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 98967589650476) (lf 31339772715033) (lf 31339772715033)) (node (lf 990910679573217476) (lf 74770548949000) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023655) (lf 1071964474192019524) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 8781587021274110623786) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 7600977371862391160848) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575585) (lf 9298113881832055013440) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 1062937482385784844) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403045515) (lf 3359055) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 113259898847256) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 127557509644308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 855787292823371790) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250834952) (lf 10939924496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 134154579509304) (lf 5436465229) (lf 5436465229)) (node (lf 131407344877774) (lf 765703206855852070) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119307817394313) (lf 12483584058) (lf 119307817394313) (lf 119307817394313)) (node (lf 105016045559963) (lf 7527136372163099492404) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777815) (lf 1098966279136378888) (lf 1777815) (lf 1777815)) (node (lf 16980598971) (lf 8781397866791225835556) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 114361826410552) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1008889885857382424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 138552156323916) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 8560054939110678544396) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218149) (lf 11274616860) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162573) (lf 116012436684880) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047258185) (lf 93469226123284) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940553) (lf 107215269134364) (lf 14026940553) (lf 14026940553)) (node (lf 134702859460787) (lf 9298113863140357341214) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 1044957721847988286) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 1044928582776586282) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 13691543628) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 846770197561163784) (lf 5973286937) (lf 5973286937)) (node (lf 16980549821) (lf 936852087592583204) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 855787294433984550) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 837748699420655632) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244511) (lf 7527136375461634375738) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 9002893888271801679880) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499207) (lf 3211577) (lf 936856487249707076) (lf 110510650499207)) (node (lf 57728185999397) (lf 7527082313574408159256) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 1004417075240370184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 8781587004781436207116) (lf 1925315) (lf 1925315))) (node (node (lf 2080514063) (lf 3375473) (lf 2080514063) (lf 2080514063)) (node (lf 12953428137) (lf 954868679756480540) (lf 12953428137) (lf 12953428137)) (node (lf 130305886822541) (lf 116011094556710) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1062947375842476052) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910035) (lf 10603487262) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 7822338313941447966760) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 8707493781512778776584) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 107764757299268) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 3408145) (lf 1062942977796014122) (lf 1089541)) (node (lf 1008911880453079184) (lf 100065222246416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565935550622) (lf 8265042170506912530496) (lf 105565935550622) (lf 105565935550622)) (node (lf 8389402717) (lf 87970325626892) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 8781695128555888640080) (lf 7379454313395251101828)) (node (lf 3020251147) (lf 7600923333064909127704) (lf 3020251147) (lf 3020251147)) (node (lf 110514274869385) (lf 116011094360078) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 8781388847497343172622) (lf 16443580645) (lf 16443580645))) (node (node (lf 927820697673220230) (lf 3375485) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031301390908245950482) (lf 1135020364117164060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858267791) (lf 116011094655026) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 747687708834709540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 837769597188259894) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 105564659515436) (lf 35737953443865) (lf 35737953443865)) (node (lf 729171) (lf 1044909887320129544) (lf 729171) (lf 729171)) (node (lf 2023669) (lf 1071971071261786192) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 103366038847538) (lf 13221798021)) (node (lf 99517413531813) (lf 116557896908816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581245) (lf 7600977402648716738632) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 846766899294666764) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3490127) (lf 13624500363) (lf 13624500363)) (node (lf 1351139264859291684) (lf 138548666662936) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8560262142083443753096) (lf 116009886548010) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 1062952875682791438) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520417992841) (lf 107212584484888) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579237) (lf 7822239229252087496734) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 122608701374532) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040902862) (lf 882796797167697958) (lf 16040902862) (lf 16040902862))) (node (node (lf 972865490711134344) (lf 918841539252813888) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001394393267) (lf 105565196386356) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827015) (lf 7231862342004387381256) (lf 1827015) (lf 1827015)) (node (lf 2072701) (lf 7674611236765148987428) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3211559) (lf 134153036005432) (lf 1122313)) (node (lf 100616656707719) (lf 6641539518842936737816) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 123159530176596) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 855760899175546892) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112709673787531) (lf 3375457) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460010125) (lf 864790088797028380) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 130856044986478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257833) (lf 107762877497364) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013723795) (lf 116561319460892) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 94569274638376) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 114912858316945) (lf 1062965524495695952) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 97867272749106) (lf 2007157) (lf 2007157))) (node (node (lf 1279072873654468628) (lf 1008922877850550356) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557187757) (lf 7822284278442500816950) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564368537) (lf 7674647250169005228040) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527037) (lf 1098981674178215972) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1071960076548161574) (lf 1335429)) (node (lf 8191210140627843072142) (lf 1134986279256293392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341815) (lf 7600959380553625829434) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 9002947931467330224136) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432581) (lf 3506491) (lf 1044949475376562256) (lf 84122371432581)) (node (lf 92919941079177) (lf 98966247473176) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 116007872135180) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 87970459844622) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080497671) (lf 3482023) (lf 2080497671) (lf 2080497671)) (node (lf 105564660367504) (lf 927851479636181020) (lf 105564660367504) (lf 105564660367504)) (node (lf 8707800064226900869260) (lf 950357389318963242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 129749620293652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080563219) (lf 878307491728326696) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220161174) (lf 116559507521576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327135043605) (lf 6272532570977943535624) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 130854501482606) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 1044938479052324906) (lf 4630585349)) (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 8265060184905422045248) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820701) (lf 765699906978791436) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 7600959361861928157208) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 14161281044) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 765690005736996878) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 14227767324) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 1098994319501459506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598604) (lf 103365100175396) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 48932092846101) (lf 954863182198366262) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511056563710483300376) (lf 116559775957036) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 680007) (lf 801728703729385480) (lf 680007) (lf 680007)) (node (lf 1908953) (lf 1099005863165591656) (lf 1908953) (lf 1908953)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 936852088532107314) (lf 2617319431)) (node (lf 125906229469349) (lf 756688302966538264) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 116561655005256) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 747674507715854348) (lf 1826975) (lf 1826975))) (node (node (lf 42332338626571) (lf 3424597) (lf 42332338626571) (lf 42332338626571)) (node (lf 12684992683) (lf 1008893184392282140) (lf 12684992683) (lf 12684992683)) (node (lf 15772262603) (lf 14161281080) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8560226076996030562318) (lf 15638257831) (lf 15638257831))) (node (node (lf 14026940559) (lf 10200834072) (lf 14026940559) (lf 14026940559)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 127558315638888) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944145) (lf 1071947981517602854) (lf 7449944145) (lf 7449944145))) (node (node (lf 1946378259) (lf 1135014321366990912) (lf 1946378259) (lf 1946378259)) (node (lf 138001528610995) (lf 113261777895476) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 6272640657369000624136) (lf 1630359) (lf 1630359)) (node (lf 1711436586065690716) (lf 103365099323428) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 1044949469739221048) (lf 22541666230281)) (node (lf 1035927981128999074) (lf 86871619387416) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7822338331541218279556) (lf 116007603699720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1062926485121597452) (lf 942183) (lf 942183))) (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228210727) (lf 12080021532) (lf 4228210727) (lf 4228210727)) (node (lf 114912724082829) (lf 1004393987374891044) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 130852622024724) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801122323) (lf 138551552344092) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 7527091329569755938856) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1098994321514725456) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 1044932980823097394) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 7527172402059630149686) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777865) (lf 1044909887320424456) (lf 1777865) (lf 1777865)) (node (lf 2072769) (lf 8707800041680603316260) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 8781587019075087368230) (lf 1335431)) (node (lf 123705863954585) (lf 92368640737296) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691405495) (lf 8265069188806141919290) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 6124958620587021942796) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3408193) (lf 1071984267280367720) (lf 110511187370117)) (node (lf 128104447402121) (lf 7527091320773662916632) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 116007872430092) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 103364831592462) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431691) (lf 3195253) (lf 113809185431691) (lf 113809185431691)) (node (lf 12886278288) (lf 13422362652) (lf 12886278288) (lf 12886278288)) (node (lf 1695823) (lf 950367284923760682) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 114361826410516) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671562903) (lf 1135014320024813612) (lf 10671562903) (lf 10671562903)) (node (lf 31339772813353) (lf 6862999537914772619308) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726246480931749908) (lf 8559928836122088685576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1071961175657136190) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 7674701312056231444522) (lf 2483200005)) (node (lf 1400995) (lf 7527172381168909221904) (lf 1400995) (lf 1400995)) (node (lf 21475369016) (lf 8265069192104676802624) (lf 21475369016) (lf 21475369016)) (node (lf 15101305045) (lf 855771899526365196) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 1053936882281627786) (lf 7822338305145354944536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 14160429076) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 8781415869095107444750) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 107212047613968) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 7822176178857304195102) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 116011630624824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413527748780) (lf 1044925284241702948) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84628054252196339615170568) (lf 12215148598) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11585104751532957843482) (lf 7822239241346715402292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777875) (lf 936836692550746120) (lf 1777875) (lf 1777875)) (node (lf 8389615723) (lf 846768000416923684) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 7674701316454277955634) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 900803493189877784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 113263388508236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 765688906225369100) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 918826688060915740) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 116011228725310) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 8781695092272004923406) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817677) (lf 107212987154460) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 130856850522222) (lf 53331750395921) (lf 53331750395921)) (node (lf 202317522337872) (lf 103365502828586) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10671579283) (lf 1008916280780783688) (lf 10671579283) (lf 10671579283)) (node (lf 138001260109995) (lf 123157382692916) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 7674593206973476683784) (lf 5973385289) (lf 5973385289)) (node (lf 16980598973) (lf 1071946878650089508) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 79790579942186610048679940) (lf 3522863) (lf 1062977062656868408) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 7379454317788934766616) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 950350789967396872) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1062952875548573708) (lf 1990885) (lf 1990885))) (node (node (lf 7527046280383705464964) (lf 3309923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600043) (lf 927841584031383580) (lf 7449600043) (lf 7449600043)) (node (lf 121510062301381) (lf 122606552809508) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 103365099159572) (lf 7315742795) (lf 7315742795))) (node (node (lf 46732801155093) (lf 819744752982736926) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 8264979106917989695528) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 6124949611188743929864) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549875) (lf 104464342564920) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777367054) (lf 16912769148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401697964) (lf 9298077847537477845046) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1007709) (lf 882808890184990728) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 765703199876530214) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 1044926379994841126) (lf 90119)) (node (lf 88521357582479) (lf 7526956208386795044880) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 7674701293364533772296) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605869320014209028) (lf 3359031) (lf 1044939579771912254) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 94568200896536) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 122608164077576) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 8707745985290935238668) (lf 1892547) (lf 1892547))) (node (node (lf 17043571204107) (lf 3178861) (lf 17043571204107) (lf 17043571204107)) (node (lf 7449600015) (lf 900825483422728220) (lf 7449600015) (lf 7449600015)) (node (lf 130306155323533) (lf 1098994318561935396) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 103365501861908) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371454885892) (lf 1008913529518686238) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841255) (lf 7527172394363048755240) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 130852622024760) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 3293453) (lf 103365501976618) (lf 1335443)) (node (lf 864779649745617040) (lf 7084369458605781860368) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105565935583414) (lf 7527172407557188288576) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810525) (lf 8559928838321111941132) (lf 1810525) (lf 1810525))) (node (node (lf 110512261243017) (lf 3547567) (lf 8781713133058793504830) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 9297996766251510611992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 1098994316951322636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1098966279539032078) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610018867) (lf 13690830876) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929432590) (lf 1071972721200316458) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 1071971067906097172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 7822239236948668891180) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269854716114) (lf 103363219980296) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023607) (lf 1098986071956291652) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 8707908131370195288106) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 8265060158517142978576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 116561118134336) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 1071944681640542220) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3408207) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 9298113859841822457880) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 129756532932628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986864231) (lf 882808890587643918) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 7084360459103108497438) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 116011228954686) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040935654) (lf 91270202982438) (lf 16040935654) (lf 16040935654))) (node (node (lf 87971199107208) (lf 12482797626) (lf 87971199107208) (lf 87971199107208)) (node (lf 138001528627387) (lf 7600923348458071916596) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728711) (lf 6125057697579801018376) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 765702100364902436) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 127555966140472) (lf 11208417415)) (node (lf 1368103) (lf 1134990677302804504) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 116562057658446) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 8781415867995595816972) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992653) (lf 918828887084204060) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 122609506451536) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 97867272699924) (lf 7047028777) (lf 7047028777))) (node (node (lf 14027071633) (lf 109964249595932) (lf 14027071633) (lf 14027071633)) (node (lf 134702322573477) (lf 116558836432926) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 1071979319612260414) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 1062942981286101034) (lf 16577880243) (lf 16577880243))) (node (node (lf 837756402512576650) (lf 13691805772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224218816401005428890) (lf 7379562420672666271798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272277) (lf 7231889363602151653384) (lf 15101272277) (lf 15101272277)) (node (lf 16980484317) (lf 1044938478649671716) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 936852087726800934) (lf 1106053)) (node (lf 8191075032088930599054) (lf 918813493921284112) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592311) (lf 7822284280641524072506) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 8560226073697495678984) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325703) (lf 3277113) (lf 1044942878306795588) (lf 92919001325703)) (node (lf 57727112224777) (lf 7822230218754297856024) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1044951121154342920) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 8707908114877520871436) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611218065) (lf 1008911876090232860) (lf 11611218065) (lf 11611218065)) (node (lf 130306960629901) (lf 122608164323366) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1098976173398310932) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 10940039198) (lf 2080579607) (lf 2080579607)) (node (lf 105015642742935) (lf 9298077839840896450600) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990867) (lf 8781280757807751200776) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 114361827065936) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3440913) (lf 855787294702420010) (lf 872488965)) (node (lf 1008911880453030032) (lf 7084387473004291375120) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015844192414) (lf 9298059838636526469184) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321693) (lf 103363488415756) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 8781713142954398154832) (lf 7379454317793297612932)) (node (lf 7181017131) (lf 7822284261949826400280) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 1004407180038225934) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 846767998940528654) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764490) (lf 3391869) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816619602099) (lf 13825064988) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 950367285460631602) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 765702107344224292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301653) (lf 878307492667850806) (lf 31337759301653) (lf 31337759301653)) (node (lf 94298575369917379513745432) (lf 109962706092076) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 729159) (lf 738678308946083848) (lf 729159) (lf 729159)) (node (lf 2023657) (lf 1098992669026058320) (lf 2023657) (lf 2023657)))) (node (node (node (lf 882795696314450053) (lf 3490077) (lf 1062947375842525234) (lf 882795696314450053)) (node (lf 95119098552453) (lf 123154966773776) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559201) (lf 8265060189303468556360) (lf 12953559201) (lf 12953559201)) (node (lf 778271) (lf 7010501415318493364236) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351139264859291660) (lf 918821190502694940) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1663051) (lf 122606956314666) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1071960074937548814) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956873) (lf 878288798956634136) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 100066161770526) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223439) (lf 116012436914256) (lf 6510223439) (lf 6510223439)) (node (lf 131407344877774) (lf 936839992696242214) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 118757994471560) (lf 954870336271843392) (lf 118757994471560) (lf 118757994471560)) (node (lf 103916399583387) (lf 109963242962996) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023647) (lf 7674584199774221926408) (lf 2023647) (lf 2023647)) (node (lf 14020088513050675347548) (lf 801730897383931940) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 936853181466918968) (lf 13745036271623)) (node (lf 127005875314855) (lf 7084261376612771282968) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 138552693194836) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 882782497342423052) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 954862082686615580) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 130856850292846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608430249) (lf 114359947362324) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013756563) (lf 123156241842204) (lf 12013756563) (lf 12013756563)) (node (lf 134153036538034) (lf 98967321215016) (lf 134153036538034) (lf 134153036538034)) (node (lf 123709085573321) (lf 1062972121565462608) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727329415253) (lf 103366039699506) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1279072873654468620) (lf 14227767331) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399665325) (lf 8265006136212335362102) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272265) (lf 103363220275208) (lf 15101272265) (lf 15101272265)) (node (lf 139104664395965) (lf 7674701308757696561188) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 7674701309857208188966) (lf 1597573)) (node (lf 8191210140077751713934) (lf 9663905808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 8265042167208377647162) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 8781695088973470040072) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454789) (lf 3522875) (lf 1062963873886077008) (lf 92918464454789)) (node (lf 128104447402149) (lf 6863008534118911098904) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 116009215295500) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 738678309348737038) (lf 1876069) (lf 1876069))) (node (node (lf 5301854223) (lf 3506545) (lf 5301854223) (lf 5301854223)) (node (lf 12886311080) (lf 954873077803057180) (lf 12886311080) (lf 12886311080)) (node (lf 8707854109071898132620) (lf 116009885696042) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 134148203675668) (lf 1941613) (lf 1941613))) (node (node (lf 2080563207) (lf 954855490918711336) (lf 2080563207) (lf 2080563207)) (node (lf 1107986125593821334) (lf 9298167911833444024360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632900) (lf 846754804398145544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 134153036365940) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1062952877561839658) (lf 1409392645)) (node (lf 417827) (lf 7600923328666862616592) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 9298077853035035983936) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 801728703997820940) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 129205167022219) (lf 7822320290746845429784) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107668906181) (lf 14966587412) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 846770197963816974) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213615283) (lf 1135030259721961500) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 14161510456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598572) (lf 855774099891798052) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 87970057486344) (lf 778263) (lf 778263)) (node (lf 135256306680024) (lf 1071986464424575084) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 1044938479589195826) (lf 2617368583)) (node (lf 99517413499013) (lf 810731499300290584) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 846767998806310924) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559941) (lf 3473749) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234445) (lf 1134993975837704220) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 14966587448) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 8707800029585975410702) (lf 16577847527) (lf 16577847527))) (node (node (lf 88520417976457) (lf 10939990040) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 7600923336363444011038) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 129756533588076) (lf 5436448841) (lf 5436448841)) (node (lf 7315726417) (lf 1098969579281874982) (lf 7315726417) (lf 7315726417))) (node (node (lf 1946378251) (lf 12886237248) (lf 1946378251) (lf 1946378251)) (node (lf 105015911211163) (lf 8265096207105371308084) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 747672308692598792) (lf 2023575) (lf 2023575)) (node (lf 1711436585663037532) (lf 936838887815708708) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 40133852274697) (lf 3457325) (lf 1062963868517138488) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 6641584554839210524696) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 87970057707528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 882808890453426188) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 2886000655) (lf 837769590141796380) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871749) (lf 950352990869733412) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 134151156957204) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944596496389) (lf 1335324) (lf 15944596496389) (lf 15944596496389)) (node (lf 34638441930803) (lf 7822239234749645635624) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912724066449) (lf 1071986468652433516) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 1062947379332612146) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960965571011592206) (lf 1135030264486920288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139101174472885) (lf 7822320307239519846454) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564270233) (lf 1062924286098341896) (lf 14564270233) (lf 14564270233)) (node (lf 16980385985) (lf 8781587017975575740452) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 8707908129171172032550) (lf 1597575)) (node (lf 106113677910161) (lf 6715389541134645952528) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405471) (lf 113262180548666) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 6272532573176966791180) (lf 2056395) (lf 2056395))) (node (node (lf 110512261111941) (lf 3440961) (lf 1099005865044639848) (lf 110512261111941)) (node (lf 11342749833) (lf 7822239225953552613400) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527527676485877828) (lf 116011094343692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 936836692953399310) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 3277173) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564660367504) (lf 927853678659469340) (lf 105564660367504) (lf 105564660367504)) (node (lf 61028331806735) (lf 950373881993625642) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389500973) (lf 127555966140436) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893319) (lf 11544059948) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 7084360466799689891884) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 8707502788712033533960) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 936856485370658884) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 8707718980185845383210) (lf 4630683653)) (node (lf 1466531) (lf 7600959357463881646096) (lf 1466531) (lf 1466531)) (node (lf 12953575613) (lf 9298086860234290741312) (lf 12953575613) (lf 12953575613)) (node (lf 15101305037) (lf 882793497290637324) (lf 15101305037) (lf 15101305037))) (node (node (lf 10403029131) (lf 3457357) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 9298077831044803428376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 14161510420) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 8781451897892126474254) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1224988445433233416) (lf 878301992559493136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 133603213598867) (lf 8264898036627138740254) (lf 133603213598867) (lf 133603213598867)) (node (lf 1712209) (lf 127557509644344) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1062939682751217700) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988168) (lf 12214362166) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104749883086422042) (lf 100067638165556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827033) (lf 1044923083607834632) (lf 1827033) (lf 1827033)) (node (lf 8389615675) (lf 7010510435711887654948) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 9003074055346641010738) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 918817891967795224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 846770197829599244) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957888517) (lf 3408215) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 954855485616750620) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 122608298491966) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 8781713106670514438158) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940557) (lf 107213658325020) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 134154580099188) (lf 5436448785) (lf 5436448785)) (node (lf 202317388120144) (lf 855777398426681386) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10671579275) (lf 13423108168) (lf 10671579275) (lf 10671579275)) (node (lf 7010609527555859234970) (lf 138550545711156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 8560036922513145774088) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 1098968476816965668) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 79791760533807327459983364) (lf 3162419) (lf 1071984262045827128) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 7822176175558769311768) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 950352988990685192) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1071960074803331084) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401546) (lf 3342691) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436175) (lf 1008906378532012060) (lf 7449436175) (lf 7449436175)) (node (lf 130306155323589) (lf 116011094540324) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 936838887815544852) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004465157) (lf 878301993499017246) (lf 29139004465157) (lf 29139004465157)) (node (lf 65425170178103) (lf 102265856147496) (lf 65425170178103) (lf 65425170178103)) (node (lf 941365585509941392) (lf 6272523563778688778248) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443662549) (lf 107762877497400) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 16913031292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1135012671898730676) (lf 112162400469046) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 761883) (lf 936852085713534984) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 846770199574429734) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p39315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200400651598d6e1cda8abc7110c4911ee22a850d08f5455622986a50b2a118a43fc50909ee1892422c92910fd205e40b8844a2a7187c28b5151901e24828a7c47b1c11453622a847aa29701a42ec51498d9e1be28a3c8af228b242c48f480b8ec222bc405891f0eed450611c804905da097289ec06304ed44de36a8e0ea22b08e488a486b925221aa47fc239009a1af413148138cee204c47f5135a22e37a2896c73522231c143838624923b1c0c3a3491b8d2a00ac138869500561eac0d583988fff00841598346899b08e435d876504ca004c1a2425b847244b46f98dab099a0d2c1a7835d04b637b46ff8e1505261aec6ee82650026201c1e09110899b36ac8968239099a0a4c8918e0904b6451448e8e0712360984007827704e61b541ba83871c1e37b434e816b1bfe0da470a85950ec21ffc196491d899a4514149825b228244d248dcdab0d76385489684cd0526448c35884c7123a1a5c33c91431bd2451412d8e09007e114c11c827504ee01440318d9b017644dc89e8e07070e37b40b58761001a1ddc48d87fca26f0dd46d586bb1c2a44b4266829322461ac4263891d0d2e451412d91351c0e0e1c89b5143852644be11c914304c219e433d912ea28b0a4c12d912d047208d411b8de91bda450c13086790cf609d419782baa287003c00882770d060af28a0c29304b644b411c83b7227a37a415d82b90cf60044130513d877244f212dd12d2246382411c825f04b6097248dc929123544d66f9913506ee44f689e8deca26b44b426682932246382489a913d1b5638542ca86a5226f37b43b08ba10fff21fc3ff891b0eed44d62668293225a08e435d825f06d237fa88dc709057944464408e06974305ac194488185ea2e846f444cda25a377426688811bd208e47038ba186060c048884881899a381c17a8ddc899b133470a88811bfe384435d912d04720da41328011009201346c48e090a2a139c5d082c91bd20f0c15c510d90fe24a444548819bba133470a86bb225a1f8489a44cd9bba44b46f988811bda13341ba837d1c0e37fc6f3c23906c644325d1c455009a1af423b491d8b261654704883988aa013435e8478900704d418d44cd9bba22046f68dab225a08e42668595100513366ee912d110237b411c84cd1007382402686bd227a0992266cdab007e116c22988390542383c896869b04fa08cc88d87ff10d6133402b8d9b1bce223440188ab123a11845d1877a9bcf37cc1d88431226e36f25d1d12d110237b43b68c8b0f9a379c708871f1bfe0d8c5d1913f8bd616a26f3c6b70e6e1c0c3848de6a237114c34d88a91236118c3bd84df0e3a1f3488d48399b5644b46f991231c12114c352803f0b2a44fc70791410ef61f3441c886b0ffe22a423184df0e3a446e39d8e10907337cc1438233099a015c6cd911b0631203e4078838a2830a1c48e8803111a0ec42188316a27f44b44408ded04721ac412f913d86c637fa89dc92910e122061198dab225a37cc0b5876106f20cb443f87ff123622048918e090d4a16543bb4881a25a37cc1bc82330ec236ac0b5832d1102200c436887f0ffe222c13e82a11c1e13341d880571b7a10c489ccd9b226f054c18d51358e6e1c0c3848e1305f237a2899c645080944c60ad8dbca25f09dc00c82bc8a3717141cc45158a36183428a512d85c237fa895c5f7099544a61048226904f23ac41351278b261dea892c825115b248c45648078eca0d1a12dcdab00923624016801108a608e433d86970d6e1aec12d8e111c2a139c2ca8463115222b43ff880710e2242415e8de9046a1bfc05c82c905621c941db87cd080637fa891c239009a1af413051218636447e2228dbca23b248c431511b82a636f288cc713019a0afa88bc3c91bfd445635d8765068e004c132511385ee366a888cd9b1c26031c887c70f057944361e083410686004c33e82648e7b18f42f3866c8e771cec33d873ca21720ac098c93b10a504be0978019026144267f3835f1e3d3836229804108c6117c70684950b2a36aa706ce15092a3832883c0cd0c49441606280c90c49440e063870905814406381874e9173245445c4e0b8ca217bc2bd866c9bcf379c17c8e13092a382a6f3cde9092a379a87fc6510b16179c2ec50fd8ca215ac2698536a1a7194c86950fb81820b5c07c44b7896e12ac2ec50f98e1e1d2287bc711057943d68758744a1e70f9c878c7c90f8e1a52877d0cb042e43b60ef802a899b1b1413544c7899a170426350eb8e1a1c2c31250e98bee072a873c5f70399439647790e39262234a870c1df019d437e31a859903d6437646a89271095436e31781eb0cb6436642488cd926223ba40ac8151199435e329848109a615a429b50d58ca215bc869c4810a75434624086510ade14da867c7c50fe11d3638782c08e971d34341874a9077214c49d883aa19b17e40e643e183b20eea0e7c7130c49071e0e785c5038d0f7e1f0862307bd432e0d181dd042d4326393872d0d29431e2af80db028142f632781d321794316394872f0d29430e0f08210a1830e6c2048323070542fe22985610ab6117a85ec411216d42ee3aa8753213542e632585db0c52197285bc19903f142d6315855d09d542ce32585670bc61982858c62b0c961574728c5e30cb1030e05f80c30c49373611882469b0f373401c80331b0d3736728802f1b99) (ReplayFast.packedGroup 6 0x10dc8dec8f5237723dc45151b18c5246c28dcc1a1236546de09b81eaa36b1e9c0d491b3865e0e528d8c17d2319466e0c1919aa35f108c0d490c2a35b178c32e489383b61efc32781990646105c1dd8893126221540fc51ab8902132a8d4c931125d469e327840d03b607e28d2c93311aa166a8d1c8ef2171467e46c88f7126e1f4a469c4a7116b234c49888b4a33b233485c51678bf2459a46ac92711a9466e31a918d8b12176c2cd90e52171460e2cd81bb2303234c498883ca2fb166c8bbc8d5124e212c0f65167843644e60ce81c8a26b1f4c32e88cd919a24ba898c1a1039144862c5878d21d61a5288fc76d0fa544663be87870d29445e47b885a9c2b43640f6484992622122708c5671c1b01b40a14e09882242f46f4c4371bbb214c49d889a9b3707b46c4c8531276211a646c19d21851cf6328873c9917077c10842478082091a5cfc64308ca16925cec4db21a1247e3878746911b1e948b348818d161a3c0b78346908723dc42148718baa1312431c84510bd1c0635587388df708c4194800504950b560a480f882070dd41d840b59c12096c6e788811b1200e408180b505aa08c444683b707a244d46f482450172217c4318929124621c441282b10df61bfc3808e111c26247c26f80e7026a448248fd1830e7122366ff80b5087e0b5411f8c8b191a10046de87dd0fd622346f49119057222c60658624911b096c05a82d5062e466c44682a6910302d411f82d5110245dc6f48dff087e22c46ee82f71b36052418d48b1816a22046ff843f111b0e1c2134881816a0f046ff4103816a37cc12d8dcf04fe0a346ee918d1c1d03fe07f8011020502d68cf80b487fb17d42ec40b5816a37a470382d51b7a0bec89c40b5a22e37fc703888122fa09f470482d507fa02d45ce840b089a2e7a05ac44d1be6383c1b28e151b56382412d8dcf0d3e4674432890b123e218c491882510c224ac44682d51162096c6e78dab007a0b5418d80b522623622458c25b1b9e1a7c20087cd0ef605ec1da40b585aa02d46f480b91006038a05ac2d5047e0ae418d80b523010ff6704888104fa096c6e78e0722fa383c34f919d10ce23ac45882d5047e447c70891a11bd20b146c487e907fa1cec1b284df0a1a38328d0c7090575467612d8dcf0462092401e8daaa2fb0b5411f829b22f9220670388811be6096c6e7828d233a383a1fec44d0fd20ff2440c2d504b6373c4408de91bfe46841628d891b7a112c0ad831ea3430b545b648819c0e0b5411f82b90576220400c868304ee37728cfc4511b79467612d8dcf05aa37cc11f827d04fe377436a91371b36467417d8de8a33b0ae400c8276a23f096c88f8dcea3370c6c18b81530536366c17b8ddca23f0b1c1658de922ee36221dac3b5081e0eca704cdf304b646746e742d59be6096c6e78231058638240d68dff05aa0ba41738de91c22362435186ff007202e488f8e0f051a091c42f8861125224ac438888d0562466c703841508160ebc8cec3591b55466e6ff82d51bd20b9c6c480b90586096c6e7823105d2384437f80390d4637cc88f8e0f051a091c42f892910e20ac41db843f0ea2384c213842b0e960e1c6ee82a705ee45ac0918d9aa23f37fc704911f078210fc89491998bf2072a8c6c23f070e1b5414d8274a23f37fc16a8de9047e381c8c68ddd05f6447a8c8c5c30bae072a894c19d0712109288fd1371b35444e38182f29c13444c6ee8e0900c644a488f8dfea26f1b5414d913ca25337cc11f825b1b9e09f4146913704ed447e8c88de905ce362405c825b1b9e00e41748e110dfe1a8c1618231048e217c4308929125621c444682b1223e381c20a840b1be6096c6e78dab06b20ec288fc2e91c22444c6ee8e0900c608fc1c3827304f60a6c36d8e0f0ea2384a704d1131bba38248c88de91b360bfc70986db0e8d444e8c88de9231a444c88f91291b79461603085d8a2d7111c18e4e099c1236241738dfe9c1338248c28e109c1346446f480b904b6373c01c80d10df61a0c161823f04621c5c35182f31c120edc1e082b11c0e21cc4918863048e0bec17a827d1b3644f46ee4e09858646446f4825b01a21c5c1798e091b9e1a8c05c80390df61a2c3418df3047e08c41a3834906960fd41ba824b10be2184494892b1b7a21c444682b122d6381c17d82f50816366c6ee913d04fa0ec28b5c3871bba0bdc6cd912982a644a2704c25b1b9e1a8c05c80390df637cc11880131b560d641258dbd10be218c2258929124621c448482b1076e38241ff833122d6377417a82f71c0e366c8a7c2090849382612d8dcf0d461bec346867b19161f3439284df09ce453c704864508ee17a43f285a6a32f18f42d351958f4e464e2fa86f70f6d464616a8dfea29f137c273914ea31f031c15e518d85ea381a8c5c45309ce118a8c4c625018613e40804e0d9c1a38228c3c8eb116144d612d8dcf058a44d28c2c2e91bfd460e33c8746a30304d407144fb820213ec2878624a2ff120c265517d910237728bdc2831bb945e636286e8a2ef030415c51758a1618928b9c48f0dd145c6242802aa2df02e4074516d88a61654230516b847e1a0c345827b00360d228b4c5e90bb1459e36e85d8a2cb1c0c39b516383ca078c01548239256208a8b0c68b0e8d1ff63fe800ca2bf078c1f1515d8e1e456e3678746865708cc1bc832a9003)) (q (ReplayFast.packedGroup 6 0x16ee47085ba9023237c2dd400d90220032404c80900192016402800ca5db1b14135c23304d519663258658a5d706640fcc64f03f14ba62f1865b8c96196a973c3d105761a2c15c8021068d47de2f4864323ed168e32285a2a41f19449074c8b8caa322a646c6551919455601f9154a31f08f48c7513d847644f2881c23d2205201e11f8806a22b0d9c88a44cd86ce133287bc23d21ed1d3611e874c84cb08e413242638472098a239c45508e511e622a84788ed7163c3b541718b2205c212fc23904bd098611c826084bb08e412e4279847609e213dc23b04f50ae611e82b88cdb19443364277847609da13ac23b04e909ce11d82728b57162c2d545a58b1616922d4c58b0b51137622c84dc88eb115423a447788aa11da29bc6530a6d123622b848c858308f416042bb847a0aea15fc23d057d0af611e82bc8a73194c29c45358ca614d229dc6530a7514f6329853c9b9f096c6e74ded816a37b21a3c23f068d0d2611f8348868b08fc1a24341847e0d021a1c23f06854b960d090cc842b195410a420f8caa083a861c6552185084632a82108427195410952c78bde4b1a927c423249d44de11d9136a2870b4c8a150cb8caa432a971c0d10289085e32a8216a5c31c747c252df8906176296ec1f70c06148a96dc4810ae2132a728c1930bc6192c0df920b1ca14b662698516a5af010c05452d58aee13122d1c58b0f26168a969c65309021762968c76d0f6d4b3e1ae835f1fa9470e32a91c2a59b12c42ec52cb884606a41ca52c9899e034428b51a58ee64692963c6510c7e15d433652678c960e9493352c583a607b295ec63b23d54a4e3b992bc916f1d7494988b6918324dc47b88c0a34b162431d91a4a587236449b51b98f4e46e289ac64b226924be498892f0fa54b060d081caa34b1f4c0c191a4916b22d424f51ad8c9646b295fc11b023e00aa429c93b10a642da95ec63b251d1976325865ca577074c85b51e9a3d206da95cc4d30c7e15ac28852b7843a46ba95ac651043a3232959c64f031e07e2958c63502f647aa90ec23924394abe3208e0aa55b1f0c3e08694a1bb184431187f0924f249c45b45998b1205ec8f590dd0b314aae21992a9a4e606fa953d29b086521464538850a54b0e8491948839246220a951c0db1c8147fe32a84810ae247fa92ec5ed24b94a86079802aa53f16242cc529d81b607ba94dc84911394a660a188b7124e20ba94bc47f09494a56462882aa527249c4885291844a382a90ac5eb242945f631a917ca51f060c8be528d88ba127a945c18303d9203600688eb10194a2631781d310bb193c42e525d8f2e4972887c23d221d4a1e0c781ba8b4f162c32285a6a50b0794941c4d70c4942de32790b6a503212441652698c7249a246cc8f711b120ce4538832a4ff20fc417527d9c2e374c1418de0918b24ec462527b8d9e1d1293cc7c507e2473288dc04301f1070611e911a836f07042d981b6a4ef221c44d52758c0a17f40f65273907e227a90ac58b242949c62a8862f0c961344936882b106224ec48a88c511e6148c2d7865aa4df16cc2d88384a3ef162c8fb526d81b6151c0a04b9f8b162e7a935c8f9114a10f2489c915122549a606d81f2a4cf064c90645a388d6168a932c423249e46bc931c153045d48563c49214a4c306a492fc7a7073148c62ef9230a4bb162c90a525b833a08640e4487d914e21f292cc269070921ee48a887aa4af05ec0f652038c9e480a92ac4371bba469a8f9c64f021a47cc21c5253a3522272928c63b02f2488c8f381baa49f19540d481e1042d49360ec9222a49717542e98394a49319143f8524789a618928ddc40b072523d63108518872746ec47a43918722175c1c95245909e23dc49b5243834249062f681c8a47f183c30883e2a35f19548d7523d8bda47f291dc0a321cd48e604a8089005548de2c4845d0b2d221e49d888691bb24ec46e85ba8b4f17b42d348a5914e2292465c915119548d603b81bea467103c21b523182f606ea85bc41b216d48be2048436a45b0c8c1f046598bc2158432c522b8246435a914c58f0c49489e36a86f8a44b030c015522382f207b2910c5b90371487e03b81b8a43b1ac412f52178caa485a90dc5e10ac6196a90cc5cf0bae485e20f90c2a42b19142d351ad8c5e46b28ecc89b114624ec47b885311ea47640fc52138be2465e2c5919690bb46b40c788f903f2229c42e52119ef63e5c1ad8f34a41f18fc2bc866c9113249c444520d8c5e178c8d681bb241723c441fc927107d48263d287a30d29481e498892f0fa9481644d88a3127623dc42988f503f217fc32e52039bd207e2900c7511f2147268e48852a27f162c89f485b90b646ee8dd8438a3ff048c29b51fd8b16190c2d351fba0ca0d647f251f98b16169a8fbc4650b4547d62b684d30a2547ce451911703f547c63558736a3df162c2d151ed91ee23d28f5c1d903d947a60f691e7909220f28f2c1d3031e366c0fc483b907606ea8f1c18f234d47862058438a3bf101c21c40b3890a1762058c0b1001e02ca8eec6ab0df1476e327810d03f947662d9865ca3af1e043c78694a3ab05ec8bec58922f9474e19783dea3a31efc3e951cf8646414a8e6c32f07c5472e2fc81c887070e7c1c151c9927623b28e3c655084206a410851c58bf244c28e1c1df0236083a8c1c5df0b12460a8e0d0b9237f) (q (ReplayFast.packedGroup 6 0x48c2a24c84f1129511e03a81b6a34721248d148fb8aba036c47d464b82f6192aa22d3a50a4d50ae0c987732855510e9829441a3522152a1fc937109e23aaa1ec33d065e1e6a981c011015546de0c781d30bbe05ec31a93030b36234446d813110a246dc0fb543b8ff22eb2a1cc0db01a6117ca1bc8b3001950d602480f8a86701d40a15431818e00aaa17c09300554d9621083eb26c9214e42988eca2b31c248ac4e1582f618d40e98e15235950b686c91aca8570e7c8c15429873e06eaa13c0c10579509602e92d6a847011c8a6542188b21892a0fc11703ed507603c8142a837062c1ca541988b6144aa0bc8f91066050aa0ac6290cb5504e8e490b8a82304340a1540f82624e728edc41b23b5503620b81db11da04c4975540b8e26033415e54098b8a170c20e91b2a80f10640fd527983c249e2a02c04904c91bd637786f50d294e6608793990a49500e08781f6a803076c20c92b295cf1c7457353ff84c2003c13b4e5180ea39429fec8b310d14fee35a8476a7f3077c092820ea7ef074c0fc53f581b61c7473e53f3891a176246bceeb1e6a0d647bd45978f2247e2278c59711ae13c29d0d3a103ed4fc606180f8a7df04340fd53ed8776225e44b8938a7d7135c28c53e9a58a4f9e86c865ca7cb47b432e53e3833e02b29f0c0bd01f14f7e0d081cca7bb120429a53db91de4cae42491a926554f6630084eca7af24dc8f6865ea7ab023c0cf9198a7a7134447053d18f461daa9e7c04b08e94f362eb81c8a797188428b53c98d7211e29e3c47f25f94cde31485db0aaa117499b53c5824200aa99dd33b0b354f0e23c86b50a2d4f06031827aa77f4e043f853bd8f8a0fc43f846fd8dfa23829ddd1c90cb54ee605081c6a76f02840e653b5867a1daa9d9c6790cf61d1a9d8c19d23314ebe2e085d503954eb63798694a757134c29e521b88fe486a9d4c6bd22993ea67d48f4f05063cea9d3c5d703994e9646588f2a74706740e653a18b72148a9cfc54325f94e7620b81db25d54e6e3d18342a733180c0fb5397890216029cac6e10ebd13ae06d84eaa727063c0e9937891a7117431888d3253d4e460258476a71f4b0c3e7535b907e4d6a9c6c81712714e2e05e80fca713249c2535303a606166a9c3c17d26064e12910c4a7094a165491053858c6605f43b9859aa70716e40df53818c3e14629bfc66b045d4df602380aaa6f717a43c6846b23dd4de608681f6a6ef13b49bac8bf10994dce37b86f308ed4dc6465885881670184059536fa55a18929b6c047008614529b5c511009611e2275c639109222f40f5860309d54da626a869486671ea4199876aa6cf030c07e536583c20cbc92783e307be1f248c7536387ba18929b0c1e1042d4d7e0218512a63f069498f535d818e443a9adc857119224c29acc5b909414d5e38b875aa6ab1db48fc5353890214da9a8c1111db14d3e09b8522a69b11fc291534b808e11d29a4c6b30f6d4d1e3598736a68b135431250db8356436a9a1c18f03a607da9a0c13111da1972872d0e50b2d4cfe317865d03a64cf6476813103ed4b6e05285f50dee4b6a99dd0e311de197299cc45d253e13a446bc8bf11ad4cde94f90e3266b23bc32d48b58c62117445a929ea667205448b5331834600aa997c215265b083c0f08426a65749d43e953298e3a1d6a993c5e30cc14c9622e8eeca64701b4250493392661f4a990c6e10f6d4c7e1988170a63b1ae423b531b89a614d298cc4d10a454c5e3018522a62b1a7c6e653138cb643942cd5311834605c2987c407042d4c3640688e4a61702d412d836ca6131abc23b53078ea21482982c63b23a14c0e8c081b8a603013435e8264a5ff04c44768660a5fb134429052fb909223aa974c62f25d14be61978390a5ef029437b922309954bd632b87faa5e71edc22d86e1093d4bc627486010fa947968f280e6a5df134c29b52dd8bea1bdc947c4c92447174c3db521b8e86149a906c6f7098d48163578472a3cb201441251d98f4e1eda8eac481098539461d28e50a343011c2d2518d8356462e02f85d8a2431e448f750ef88de47ba86fc7170fa9436e0d2802a9743151438e88bb89d2148446288ba92771dfc89049318c9a4b72495c7030e7124a631a928e8c97192c90649258c964812491c64f23c9245631a91d49217192c8ec480b86a2202a482c65521dd23f62c490de91f7192c86d48f78c524632475c63b244523a6325921a848f1aa412348e7847a4682453c6a123151ffe01187fe846f08dc5d041fb8c9e07ea330c64b0cc10cb611b832c865308dc19442b1846a0ac222fc45308bd1186229846088c7114c231424b8462092a291c64d0a45166e2c4859a8b2f16242cb459d8b12167232fc64b0cbd07fe32781fe83ef193c0fb41fd8c9e07f2293c64d0a4d148632685208a4b1934292424984620922122c2310489225e453889691c723dc471484f91ee213a402c923100920064958800915724ac45548619256218245fc915117d21de48a88769063245441848df9262237a45ec93111792216498888490eb24c443a48e192762382448c93b112121e649d88789133226448248b3913222ca40ec8eb10391e8648587a0911f242c4474837921620da3fec9290ff920a649488288f4324943d0467791f619da472c8fd0ced181e474860691c7239c30348e191c6181a46fc8e50c0d) (ReplayFast.packedGroup 6 0x509638a86949a830564a124d138d060af2685c5cf0b7e5412682c7e10f6d33d66858cf51a0a09fc6894cf5850e0a3467a4d0b9a1635041418cfc93d301244f455358cf60982a99c0c1057154be358952b80920982a8bd26b217154563f487faaa13054c09755038daa09d2431c863049134ee32885d10caa16fc69d52b383b64aca66fc6b12a05324666f8c90aa0b54ac3db550385464736022826084f30a7413c4d65865e10b269dc22b2a2e072a69ccd3910cd337e2188cdf2a5134e640e807c9a230204687c81d10cd340e341873899bf058421886510ba219542df950899530a9418f4c9199b6324466f83f11951337ea8a8cde995310c4a8f4c9188621954a8f83f1085532260878ca884f31b5402e827897272e4c13e85cf0ba2195464883f507de10ac8e68d3b05c234446818c8907313246a928c912a5e5412125c32910c6092a648cc912a4a2e4c13e85cf0ba2358ca818399239a34ec6818c89851a0a2c6b28cef191132465c9950304fa34e4680827f051a0a2c6488d0e9a2309f469d8d0304fe0a341458d10aa0754941729502aa63337c8e6c6552a2a54748e6552588a2336aa90c06304e54736a8a8c129a2332446884d638c2e18548e64d4980ba09da648c27504e61b5402e8c9099df0174657c6d504ed2e4e6b18caf1a92194c224874b19de194c3a18b929a930c346b14caf9ac60c34a9086150c2e32bc1f1832f2a4a3522a96c13700a601f2a92c6552a032d0420d8b7a995f358ca8086552a5a32bc5a081172a4954b63298655062204baa80d50108322dfaa92c653172515f6247857c9ac75484a9895051ac60c3ca948cda9ac7185c30a952107ca5494a968d6319bd54c616c95212a0554be16c9502aa5b54a466f4d638ca60c3c0b381532a4a1d2c6b38d63195e147c5c9552b8ca21f843fd55298ca21954116552784ee007c34a427184e20e5aa92cb7f170a19542068b40aa4710ac1ca552187f20fd4a8fc6510ff5547620c8b5caa370a6402e95198db609daa8bc6510caa058411655158caa104c2058b52aa27015413555038c2a194430495030ff5544609a812eaa1f04d407d55058caa10b4a82842aaa1b1cac34a527b8e1e49eaa85c0c70e9954260e5822aaa0b185c30a9504aa0f159c3304fc38f223f0aa0ac5db2829541619783e6aa071e2c3f855018caa2d025c3c4e1170d53fe02c812aa9fb194c3a554fb8db644f2a7cc039048953de8658449041d44961ac8fec81cb00ec22f912501c953d60198dcca9e701a40318536a9e31c2416c918ea9df00e46e654ed810253ae459881ea9d317cc112920ea9cf1d0c2a78524a9cb1d941a254ad8086051ca564c4d8ab63132a71c5450a96313a626c54f0ac23132a70c7030e69537e2f586450f1247baa6ec12521c14dbe323936ea9b712ec357804708f13f0e2fc91fd1f8616a2947c5f5251d13c62ee84f08a9317842a4865aa94f1784a5354d98bc21982a6bc1a90842087c10a54d58c5e46fc32e50078de61eda7e1c7a703421edc0e58df5808e1abc25d84769bbf1c2435b82dd0e7137466ef8fd91f860a146e84ddf9bea09fc1458dde9beb37d41409006a9a7244c47954d18c8a191c8a654cf802a008c07c50539b7e3d441408f3ca003409482982f52001192e0c9864aa9833f941628e789c9b533ca608e5f058e3932a60c2c92981533e73e8fe9058a40daa66c2c9212d532e0a4815f0a6d532610180c5025127a635b826093bb27742a589e8a627176c98954c7906623e2a62c0db0289530e35d825e9453038406c8a28a9830b2c7e454bfa1b207ba99ac849266952f638782baa0a30b1c7794fd3a85a49327e7c2691e8d3c3e14f825c9e13030ca4d80f89df33c247878fd306ba3be2787c35b06b23c3a784d0511e120d7c7e754bb8d6e097a9e0c63901c207c20f9c6db278107a60f485ff03e552e629294b78bf6196aa5ac62b0cb552ce315855b0cb552c60938125005552be02594ad817a03eaa55c04d0b4952a633d8748a94f18b432d54a5a3ce4af2a51c60f0c220f92a50d0cb293e085c4828621091214daa4fc5d5034e14dca4ec4db00552e7e2f48b9ea937012c2d252bfa9124afc876d489042a084c0d390ec812f025c045802aa8c70124a315499817a04b2a4bc5e30cb9525644c8868a927187c288549183c2084aa47c131257552362e285d50991504ea0992eaa91712240908536a91307740d18210a90f1dcc47b533b8c524cea9fed3fd08bd4c460ee9310a90b068c90b543981ae50e2a41c81d120552062978580a8ff010c07d547d8a8651ee2688524a30705f48c15479821a050299cc76906894cc60d39330a60f155c2689307267120ee0bd85df03a620eaa3bc74318cd51d638e87bf0fa950ae0be942aa8e71a2c39c44f18c62117427848e391c624da8c1c633230520ee0cc883b25d5467e8cf859aa8e304cc2b98128a8df4474412546d8e461f52a35c6bb04c951a620d841516a512f625e84af0bb1519e36986d10bb1234e2ab88d29573176c2ef85dd1571519629f8534a8c71adc1778264a8c3064c0dd545f88ba4a7aa2ed1ed0cb5516e1f190f707bd516600882bca85718cca1542df85be0702a2bc2b50d2951560ec863b03dd514e2b3865ea8a310440cc8925924a10daa27c0a70342439aa26d423098550a60bc9428a3b706648ed544b907e)))) (q (q (ReplayFast.packedGroup 6 0x36c2af81ef278f213442888bf127256622a0c541278d598620981172af1597e44e8438acbb171c312565b81ea1452b2cc7bf2b4a1f4ab2bc10f2af159562b5866caca715ec39e56518be619b2b27c46f2ad94cce316865c956b1d7499985269413229446d4a05940a154c2b28ab4940b28142a58a08ac9b104c21c52f18c6e4bc2b25c913126959260e991f2902b2054451564783a6104c0fc537781b64ddc94e53198a864c62b22c83311b5590e3d592deab9b0b6cae6536785864d9aadfc4cf2b7d59068d081caac7f1ad4239563d834258ee05390e8a8db18dca3644dd8e261372b1cd4412739587e487875e89df587c2775637913e10f2b1ac5ef090215bc2624de9831e37a28b8c45722e158ce8d487d0ac633b643358ea4ac5f179ca4d9196a89b15bc24085ef289a5682b16c6b50d56130ab15c131280158a637082a6ac4f18140fb56258abe037439084ecac47442c0a056218ae6522ab0fc45b0eda55b2b0ec5730e79467e0be919eac371efc6095207913a181490352fda5fa00aa6b2c3e71aca0f923c9c7930e5e1fc2b0cc545022e51ea97ed0db04da022c090848900d516d626888c511c216d497e561780925722b0acfd5209a0d4c78853eda7da4742b09c27b090e1b6c29e55ef8cf257bab08c68704ed55a634384570d1a1164ab4560f817a581ab06c41b1811582e14f95e2ac130b6439d560780b204a2b02c39907221ea41a353a9809a4ea2b01c7210ebd58061268372abff02f409455fd8d021a3c39c55fb84e609d4033888ca32f179c8cb931d275957e625a91a108ed57de06682c0a8e719f4a3955f5847e0cec48d55f3888e3df2abad57512694c262599308abe31ad43838734abdf1a0c39a55ed8b8617141ca55eb8ec61f2aaf4c10f0a45579e02c80a8abcb57847c255e38d760b8ca9555e19de606cc6e055df85ca1ceaaeec391073206941a355db8d72012c8a6438987160e242ec55d98f7e308aaebc2eb0e7516fe2df8624abab19f43458734aba7121426555d18a8652d2ae7c6b704c9573606080fca78b04749e255cb85660f92ae4c6bb04c5571e20c8c22ab8b122429e55c38b8201aaae0c8cd23a1146e2e1851aa72f13249cb84c6ab7f041429e55bd89022342addc2992b73017405650e58aaa1174872865aab6f234486d55b58a7214f42408584ab6708e41b543bd85560ef2ad8c913114156be208840d17c94ede9db8b52ab5b076c8f955ab886a494c3e855a98e8651ec999875aab4f157c3a1947b26664ca2a3dc74328f556969298438ab47003c0088128ab4317bc2b791aaab3f3e2c33590849bd304342098de903f956767be866b20dd5636ac68f7aab37076c2069202ab334f643ea558fab1e3e12acbd5911f254f662fe93d8ab2b1eac24390fea85f17bc2b784810986132c023942eab271c743e855918cd6425aac7c66b20ed56363359064ab17422481b83b920b1562622b858d0bb1561e19a8171833605c2ac2c5bd0b9607229e6c5c32799560e0cf806aab0308fc11d8396aa9f17242c78347072d4ede206954e94971abc8a6498b80b2010c056496d8abe156c2a28a4a92d725ac4b6802a92c3258c4b0802a810f51ec999875c810b0214000808692ff06849db497d92fa25fc01549899312262c015557f8ae24d4aabec5ef0ade19b2a2fc5730cda17042e285370c42083a318c63128bd553e2048b4eaa4f08eca9351838ee6460aa3ac63728e94a7631c929ca70f177c9c35429832650a2469c5dd11a547ce20991f2a9ef1c24aa754e38a9e538a989c629262553760d194f6a24b0d7489252c58c5e4b126a0c2991a81136e26d94dc9e1f0114787557b818e0ae293cc42324f14e162ef9384848f08c412348a78076229aab9c19d2ae54eb62f393ac8b4717a42d149e38306278aabcc85b03f5527629d853909125272abbc6590ac223ccabac9130ebd5526197825504a65522ab9c21b242d45a62c591689177134445d4ba189a218dc5d051a5a52618148d2557183c219543e286470c494fa60f0820ea47301dc0a15063843206740e691c32471278e31485db27d126768348e6b09ce418a4cdc99b133a1c844f1556f81421be28cfc773233d5176a2e893693371c7438f899aaadb179c31e91ee9e2f116434684570d0e15cc78b527d88aa116431f85790a213fee7fd927d05120a3c7e2556b8aee557278bc7470a693c0677c8f17069a3c02ab4c7470a79559e00b867f2acb0a7c1304ffb9c2e40841408ffaaac7115422b85f709915586a4690e6a9835304819555f848239321ebc3d70c4913c62ac84f0aabb115422b80a30bee1312aadc629297e5052aacc2a12a5d555e0ec87d6aaab17ac2d255538bf2163422b87a703421762aa8d2e921b24932aa7c2d90e71553677383551dc1552e4e6845d139d55261c8826d04de458c87883e2a60f0fbc126836c91a3047426d8536916b11fc31c85e508ba05ec94f88b511a22314983538f8c664e3c2cd53298abe4ca29d6c63d0b49245637693ac8faf177c48a47d18fa217f43eb55478e3e1d6aaa2c65f239207eaaa1c5fd0c0a2172aa0c4790a2111ee02586b508f554fe34682bcaa7b28c420b8a2caa77003c0088132a7ff1b5414986b127fd34eea928d3aaa7351a45a74d3b9a76336aa9bc29b0f6d54d615c82bb002254d2a82c23f047a0f9a16fc0c105bd) (q (ReplayFast.packedGroup 6 0x7249f181c6a2a3071cafc873c8ef305ac2ca8761030a45443bc56e7830a5b9c23157afaf5e4e5c2c257af8bea17c42c257ad89b214f2bd5c01b004204b299ec1d3267a197abd4c1d328255e9e6878246ab0757ecac1554583a65512bd2c2232f47028c0e357a18442382abcfd3d32f3b531c0a0511fa23e484abcdc86b108a544c33a832ca9d753ac22f5799a1b24af2bcbc0450d62098abcac76506854cd631b80db266a5152bc9c053005e04dc0405791818e0b02bc7c5512bed5e3602c80ab002204b2bc5c5b30b7212920d8c5e50b7206c425257898bda47e2bc3c41d2a910afe38882be99cf33946738624af0b18ccba757838752460abc0c63b23525a848e8577f925a5a84982577da1722334982577b8e121c141f257798a6a14e42448128aeef55543cd577580ba0a540574efb9df60d5c7ef57739e863b842ca8f38a7e722349f957718e220aeabb7c179124547562b491d4a6af435c0829356a7a718ac2ae865ea4db193431593d28a8f13442a381110a4a4a54936576d8b16163c3cd532d843a06749968800a473159491c576b8dee029cad057698ac648e2a2fc12328be088430686110a6e17541074801833a087410a40d588a621b443788ab1002207422f80d501015d9e017869909ce5d9624d845eaec70b74ae75761889a3deabafc13514661594616575d830638babadc41103325d660e9885aa4d749aca295757844625fabaac1cd00ba0a6413b57538c5e1972ba8c0ff1c895d3e0bd8922ae9b076c20681faae9706843d39580ae93536c28c5747873610caa5cc1fd03f616cca5c5399918a04c49cc540790b2501c46585af0a4d57de316865e8bf74c5c47685faab5f23bc8d492ff8c5a5b8a877c78d0bd643ba959d2ff256551ee2a2947aa76f56bc9db545f8442517a0b8c1e302e14ed63d493b4abe313dcaf846318bba18c24c5c147131553760ee94dc8e271c4cafb52218bca4882aa4c2392a913c262c58f08a93f068ca4f48b58a8a22d29ecd3d90a255d1626a8714ab8318b4ae09332ae871e248fb57418dee1322b9fc3670eca1e6ab9ec62d2dd14d5e0a080d126ad57a636d891e8bf7043c2a8972f0cc217fc2fd85af03f64dc4af4573b818e598ab9cc413021a0c2ab9bc29b06394a6694c84a4ae6b476c5d45733a9b6011c23c86b90f6d5cc61d3843cae5f154432f931711d95cb620d8bf2ae571baca5bc483098524c62a8810f0bc223a423f88ed296e2314498545187365142b94c54f0cbd4c863b69320925f24bc44e57278d761e6ab92c6e72aed5c8e3b99664ae43476c8e4865ea417482c0dc571f8e121cdab8ec3c107315c6e359879aae33180ca7357178f8e1f2448a90f10f4a1edab8ac45908aa1462afac33d2be95c4e2c8858f06895c462e385368dc71b8c98656fb822e5beab87c06d25b95c369d28522ae17121c29b5709a1d61d1aae2c4d32b895c1e86b8bc6ad9f1584b6741bf80ea06fa728c5671ca15c162f591fcae075b4455d41bf874a06fa472c76f0ee22392b80c01f004a115c0948536a62f2314098810f03fa07ec2dc9316adff46f433056fd82624062adec5712b79573602495ccadf7104c0fe5341a6824062b7ccbb3049a2e42b7bc4d7019d50862c69420946715842b38a32adeb146428a84d30b055bce0d09522ade3023c9604171867605c2ad9c23f2b655bbe2b696ed89a614e2b75c7330fe15ba646687d4adcf20dc45756e58b22163c1a4565d89a6597429e56e38f7e5b8638f87d4adbf2b14923c653248d4e8646281310c0a18049d056dd88e21692b6dd1db17c95b66082873f08fa4eaab6bc5d300d55b564558900a733043c9cc535789a615a4b6885170e7e4d5a9ccd3990b72149ab69c10d247140660ed9018ada3134c2b493dca96f216409888cb11da52dc29152298d2a43c491454b98bfe196aa03c8590262232c47694b8a0330434a03485390a6196a7f9ce0f1fe60a0480c56cf8a9e30a2438c871247548962e5819f24495b3624385d8ad275a4c47653a78b864e9ab65c17b0b355b2620c8be0ad8f106494456c581860402b61d1f90b5617a45d156c189a6522a613c5610ab6309ab5fc6b522995af61638f5cad7700cc3518248ad73191c9de56b784da01aaa6cc8a323da5362b5ac90b08715ace2b08660ad63170429b539f88fe536447688c5273d4f969f288a2ad5f191c07a87332cd95ab619990c90fe15aae2088b00ad53066420881fcad4f22744249274ad4b534c3ae56a3881a3062b50c76d24255a7e1fc8f8aad3b08fc11e83dea4931e5c924569b882610eab23c18f2c8d49660cc841b24b15a6635a86b323dd5a5e2a5847f022e2ad2b49c8c52c314f6635a8736a6eb5a4cb38937527b15a4e31d9692ad2b57ec7e756938e4659c4b48d2450fa94bbe2b692eead1f1db42d4568d882e2172b45c6830e6d30562b0854f18295a263478736ad0f11c4289519f8c66467a8c2c06523095a168f686588f0b1e14199485d8c5a2172b41c05900555a0621c929b03dd59fe2168f7cacfb00cc124558783c6561ab3dc16506394f0e9e18512acf34a6c21c5677882259d60cc9202ace715e439e56718c7203840f7566f86420eeab11d62303f559b6269856d0a2d59ae15983e6acd3139c52f4ab58e862ad2b33c0d903dd599638f87d0acc7018c094485b90b607e2accc71d0c76) (ReplayFast.packedGroup 6 0xb1479a46278c4e01b47758f7b038e627a313cabd0c4e0b0c59098978fd21cea590c2c9275200bc03682c31f462c841b4921d298657947d8988104fa0a4c34e8f530d8a0154a41c6e92906020a590c2c91de64ea47d18b211f712af67ad8f5d0c4e4ea47b0806d05863b940e381b33136625c55e8f6ab1374ea47b08f67313a1a841b4921d298609f4149989ab13f06cc503ca0701ba03845004a07940e036452f4abd8b2a293406e8abcb13b01b40e38f671dca3dac7ad8f610366139c2ca8abcb1373d9c7b28f611e8a5d9c24d86c50561189e16186272d8662641b487e523bd5b0e3f09894a3bf113420246278586189cc4c873b0fea0c6a313c06d0c4e5b0c8ef58819f62126c7d156c381c20b0cb618645142a1c8c0e398810e7657928efd6c30c1e1844322863d148e283c161844d146a1014200836307d2071c2038a07087246f48d646278586036406e813d23be113431351df8c8a5b0a313d6c30c1e1844313863d16462c2420084050cbe0d8c47c83e9114a477ac4ccf9305923d72c4bc7ed0e756256161873a9643165452680d901ba2c82c49c2c301fd624624780aab11f1da41a3588d86d251aac40ca0101ba297a62ecb2718ba318cc408bff081e496c56083a33119620662e8c63235e306c8f088a323da46b48e28ac098bb1fcc6328c5d235e306c8e28ac131024a6e94d91e098bb2ffc62e925b158131761d1840f311a318ca2f8c5d0e961d0c7c350cd81424332c46d81b23822b0462f988b833a4902291c52318b95e2e44f8927107e5e2c91a588983a65ad631796b4b10f448c2d45885844246bac41d245257962069588c5f0c7a179c0ec88eb0b2e2f42a5fc62f03b20364a5f865eb0ff018c096587d809a16aac3dc44d1f1561e6117822d033a4d8241dc411074620eac3bc63502f610344915875a6621762c39c1db10b561c623f854d0a4d61be937859ab0db21f446754d9a9b210ea3e0c7c1066561ae317983b81b260eac34c17b253d619e2fa84c4918323043ea44ef909a214445f89390faa1f4430084eea8db59c4302946cb0cb0784312536387b64d8ab65c6352d9524ce46a8605126561860bc83a930c207a4c31c849113a10f2c30c13d30bf10f493981b6b0bb116c250585b81a61ff44548462b0b31e44b825857808602ac00c80faa72704c49c941eb8c6a05ec0f558558dee60b2c29d28103d161463b69704ac9f18f42c5964f2fd2491c87e86d921e1613e3228624b09b10c43fd584b82624fdac24c1e1033a08641085847833a08649f458458f164432b2ec6472cb9496e2fc925ab087123c22e85591c824f3c7cf57898f225e22c20c3df07ca078ca72583fa8ce1be2c1ec06d233160eebce865eb07304148ef8216b06f4fbc8859478b06b02840e553ef88264fbac19c5f10cd960c62fa92d2b05f037472253bf8c8e1ccc9df582d8bea132aa57c501295d60ae297874ab0532dfc20c8b40b04f1aec1ef94a306ce1d9447f9776afcf0674bf35825847e08ec1c857658d3a5d92005c00b000e0de4196867504d5608e81a901105ee3b2ac10d04505ee40727e0d8211f820a247f9582184820a3c7f94d87806a361a1d9c3510765439e05390e6b03f1d0c185581d8336472ac0dd1bf2359606609b81b8b02f1034ad25815803a008c09644e98b1e0d1a24fc4e90ea2127a55ac11115695f7e3b997deb02703240965811aa96272ac07c8b3103e01fa072c49b01c960360cf918aad1719e4b45567d8d4e59f2912c19b244946d621191b4b01717cc112897e8da31b44a3384b7301317ac23c43fd8df21e9c1fe5807b00e42ee85d90950ea2425ac03d099213a1d5c85057bb82b6052410756d58246535aae5cd89223954260ef820ea59f0a2c1428fbca0db3c44967906ca43b0a8490e53d18056458cae5528b8736382288ec6352515443632387332779220e34a90f10f020cdc9e84873841254221d9c3b3221a5eea37dc0310d36126c2ca846105635b54374424b8df621cc15880030016092a37dd11d11061beac02c2e11e1d600e1e48346b003067410e93e8afff1e9c1ca57fd83420e52bfdd1ed292d595631f9654aff318ecb7057f78ab6197abfac6790daa5fce3cd87b6a4b30e7492c57f1853632baa5ac8910779233646694b4877b1efc1de43e18f7e0f829f2d3e508715fbe2099758afdb4c14190876d06e15fae9a28694afd315acb7657e7843a17cc0e451b38f4e46cabf2c8a523c15f8e0348276af6718b42f193e52f655f8647c88a524654fb63df93ecafbf1efc19193ecaceb0e6cb3a57dd8b9616f40e557db8c7a46848cb57d981de03dc01554258b1a163c30c861b28495f5e7758f9706ba3dea3bdc6a50ef55f563578478afa7138424b845ea28f12cc239473985861ce23bdc59522da451c3bd57d19d2e3cdc17d8f2eaf9f057c07f57cd86a60d5c7a157cb9f160ee47ae57c98e6e1a0c37c57c78dfe0ac2be2ce2d0ef238dabe1c2e9063d5f0607c80bf041d416e00c801101593fb682d8efd1fda0d5c7e8505ba0b63c2c1aa8f22a0b70d7c1a9905aaf7f006400880a8af7b05ac0c257bb8ec20cb2bdcc6a706be00f412457a7806a5e9c04057b78d3e0922bcdc3792f355ed613f8248a95b52bca5684c4af670e8c91754618746518291ac5e524695ec60ce81cd20c60544afcc1dd041d517e2b9945ea7c7))) (q (ReplayFast.packedGroup 6 0x36446d9c04905a9350641a890111561c84bb248358d421ba23f7c6a1097e021438b82c31e6a626402487ef04fa0a7c15082931b723e447a4803509361b1417b8e9d017a052407e84df05625d923f7c717010a3cd4c4c804905860974a9795e31f223bac7cb834b05861fbc3bdc03f0e3e1dea3f7c48f093609e46dc47758d4200d4c5188af228a1c7c3ba44bf9eb620d47b086a1097e123c0428f2f0e2e0b0c6a08f451ed63d743f7825d04be01143588ee51b6655847b2835d052206cc53b4f458586248435d87ef04c20124c4c4d419eba09f441a8f610d4212fc24780851e5e1c5c16187ef12424874c0282931ed63d946d98f450d8a1bec77248a7807e45b23f7c7ef007e3b9241ac0851e5e0b0c35e88352aca36ca41acf5b010a3cbc1619123106a0a4c7a24835810a3cbc02682c30d7a09941a5912304fa12fc24780551dca00c40d980831032203c7ac83631eb9203e0b5979a897f021479784bf1b66203c13e82931e8a3d6c4538f61009a0b0c35e8265106a11e4b828ba2906b0d2c02686bd08f2164c1b38ee51eb200c40d9816b2f7a5e6c41a48a7810a3cbc40782a11eca12fc34c87171eba36cc24d80350fde248445347ef86d23b947b587ef22d9203e0428f2f0e2e0b0c8918f610d42203c7b2921d2a5e626471a836909ce3b947b587ef22a9203e25f8db3010a3cbc16191231ec2126c01a86a10e2e3b9440798991c6a5d9c3f794c3114f229c7b54a9180aa1b14144826a914f3b946d98f5b038e06cc1ae8a8a8fdf0da47b585950fdd203e8918f610d420124af1825d1ed616548b68f5d0fdf0d8c7ac880b1eb512fe0428f2f0586337c7b28699008a1c5c7879565053e1aec35e8f6b1ec209e4c4c8e3506c6229a13cc1590fdd021616382cb1c6a02146d9815900861c5c161827900825af407f80f90a023d8c25f8757101d218e1bc83b2897f0a9425d905a879b11342004279879a0d2c1208f77058e02146d982cb1c6a1a8c38b8777058609e442f886710d6461c25f880f051a218c24782c7010a36cc35187170e421d5c22f8f63096a5af2431c1590086218c54880ab199f006407c4a9185323d140ac804301f202fc05e8e9b00ae4bb41ba837906fa3d647af83c1087e44a4107842490c7056402187efa0b603e225fc6a3058e0b2c71a80851b6609047bb83cd069609e4433918702b2010c38b82a50fde12fc2fc93e2897f0b1c0428db30d46090438b848f097612fcc408f6309c2117a3f7c043058602c4bdf848f097603f4c4084c189be117a13cc15900860924bda827d051a3d147b2827900ba35040d080ad09820722201c7df0fde4fc21e6c2411eee1c5c35182c7059638d40428db3079a05640218ccf313a1ddc16180ff01f2100c28580c30fba477a201c2c7059638d416180851b66056407f804301f2135c38b87770a22191c8ef43cda0a205640218ccf313a1ddc12082c30806627c07f80f909be14042828021018662042ca915510163d641e6988e88070564021905106b200f4667989d0eee0b0c07f80f90a02141406187630fbe10142019777087e0edc1e686ad1ebe3d644078377051a218c11b4085858e2a440428ee4952309047bb828b0e2e2a44c408033058e0b2c71a86a30eee0d2cb5d885f10ce461cbe98f6302be62a422f9765091e3d94c558ee4b1630de41d798af88620c6ac56c44d063d62ae1a591551ed61ab41b28f5902d65e6c7a292278536489ac54c2c3314b137c07f5127891e14049c84a918e2e0b1c8938a9120a206cc7ad53cf82be0c6a548c2c71dca0b1c1658e350d462a441a580849523012c01982c315220922893c28b1eb52a46433881d152201f409a804b01fe4f842808e9b02763d8a548c0531d360b5605e82d4810b09047bb828b06b25aec433881d230e01b40e381b3007a0b1c1658e350d461c5c16198a5313e62a4b5e804b1522020c0428053026a4f8474d4a91858e0b2c71a871705861a8c01e835903660a2cb5d886510ce461cc4f98a92d7a012c53b881d228a123c89385011ec612747b2829b2faa3d1490980551522158c03e5127858e0b2c71a86a3151a4f3c3919126b1535f4c8aa8f6309be5f3ac52cf7703660d6403681c70e2e1ddc38f87e515256206b5e8f389eef3ccc1638f5a92430b0ca6186bb28d6501413e802d009a0114c528921243a0a4cc548f671de63e8cc408fb12bca3d4c11a80b908a61b1402a8083103221ac3fe951302d60dd42668f76b1530b247728f611eca3d6c7a2849b2ece06cc02a98a79166207c04158a584fa0b0c7168e451c7e35ec90e82930d42390c7198e39093601540d98083103622acc51c72108bd6266c4c8e3ab13f3dac1638fb8b13b33341638ceaad7b3e8c1638f60a0a34144772480f9eca0b1c7d84777ad7a3e4a313c2c30c4e2af4c4f82c53139189e31382c3101e62644908045053e3c3cab2988d22460d2c1b186970eee0b247b58f61114f3b947ac8f5b0b2a202c45347779f463ee47798f771f0a00ec3bb49219b820b246d9480f8c4e0b0c35b9565312e36e23bbc5950ec205ac405877708c62484070880f030d55960229564b13f2af479782c30592628a9fdc04727f5189e1618627157a627c16482c53147625c79f58a1805e138cbb2589f8c4e2af41618f2f313b0b2cc4b8f66b137138c09e8a3c96431b14a894abd9eba) (q (ReplayFast.packedGroup 6 0x74c429488b821a287a431d1e7246120d601a97649017036cb11452780ee11fc088854d02864a5429347ef8bba166a3efd2cf1bb11e760fb88ed0ef716cc32d47798aee145a3bac5e328511d862f181bf832606fa285c63b2edd12fe88b939c893309d4a9082730d0e003c8764491804a00a40f3942088c7074c94941bda30206f2201d4c330fa09721d9c6352e9d0dc6af587cb0ed20dc218ad779025d0b562809308810b012c8c4403f810a12fc16483151c6200fc79c8f35058609e479d82d502923a5c22682f71e5a0ecc3ab8f3c87670a6c18b4363903201f216ac085097e0b2418a8e31007e3ce40258f351996332416182d501fe03e428580c306c61f741e64363878e5f4218ac03f097e0b24161840308c638fc7bf8049311a3e9c2488f9f02be3bb424c83631ee211340b58315063e09f414f83b3036636ea18ac3791e9a0a4c18a44999efe0b0c024988d1f4e057c776835d19c63384c028dbb038e06cc390871f151a2a4c28287dd27e1124616182c91c7e55643ab8fa088c7100c25f8085009a0b0c35e826506c6448c13e988d059255941498491093209e46bd8e391c9238b471b84631c6512667c08f731f5e373c77784631e9d1246161912305260a8435e9565009a09941b1827d311a1d5c7788fb51eea36fc7c18f5108c706cc0b58862880700fc38b82c331323e3489182a11f2209e43ab8f8e84f3057c28080fe807f09e4036803f0fde12fc1648085058612447188f771e7a3b840e381b308063cb414d91371d2e118c79d815f3159118e02980350d42125cbe9813b301d100e2318ee103660b2471880350d42116c2298055050a100c79d8497314e5f4a201cee10366332c66482c302be126479884031e865dcc41a835d151d100e35680ff0eca13d428297770fbe100c31280130796201a24cc285036605ac1a7849911161d82231cee103660b2471880350d42114c161834b08c60d943568f3102d6126444588a92fa63cec0af80ff09be117c24792271e5a0a143b0c2c33161126624c8e97226e3cb4142979a88c70b24718845b05865dcc231845b2ee60d2c77081b3059238c401a82c3115e22cc41b881f030a00243ba876110691dd63ba871f158d1dd61f882ab15491d8609a815f00fe125c79d4463806a1a84be98d4108c5126611a80bb00a61ff2248c279007e1fbc25f82c90922390c1618049311a3ed47c1803500da116c77881c703660d742ca84991eea0d8c54785ab089a44ca24cc5950d421262248c279006a1fbc35084bf05920b0c2608e391c5a48740d9834b06d20d8c7248e370b2a5f140b5849089830b0caac449982d61de4248c7232dcd09e601f87ef097e0b241618279092235ecaac8dbe89230b0c66f80451c863e0cc46980502b23ed41b18ef10ec23dd213cc0851b5e021401f8f3d058612fc3f782c91c620a940ac98ac81fb17b48f7403f81fa126c24784bf0592021401f8ee11b4638b414f804502b21dd201fc085097e00fc07e87ef092a126c1648e3105861304797403f81fa124424c849509361fbc22d84bf05921c5c161803f124209e42ca8279300a35ec0e38db718f631dc8a084c1280a0d743bd81af106a29344058145200e20ac3ce88dc906b16ac32180fe901717ac2f88a4d17ae0514a6395068ef744fc5474279b00a371201fc0fd0936123c3f784bf05920b0c1b4803f1b8a09e4724403f81fa126c24784bf05920b0c01f8db71c7209e614f804504f100fe2ca87ef06c60d2c01f80fd092a126c24786a1097e0b243bd8d7b1c8238dc14f8165101602c423181ad0e465f123bdc04909821d846da829f0eeb02b4058819f23951d862ca803f0d420b0c40598a508c513060ac815f1b7903f607e87ef097e130416482c3106a01248a095e304c20d2c1b18679315a0ab437086a108b6114c11a81590292057c26381c7170e0bdc6d8827700a21d846db8f811dd23db401a97d302d650da3b0c7611dee37140d9829114f91d863bd8da31dce1d843ba4db19dc61dec7ab4b879d4e1dec74a4835906a38f421f8316906b0bd417e82fb1c66391ca7d8e1a898303f437087ef08b612fc1648085058638c426088352fa210fc18a815902be3ddc6d78f3b098e0a445c3483589be12fc04282c30fde03f41648e3109823a5c41a813502b236bc01a80532eca22cc40f808105223cca41ac2c30fde03f4c5644c1829262b207ec4bf0592021416180fd005a00d46d884c11c6236bc0ac93e105ee3a5a260cdb105920a7c17b8ee481fb03f436286750fde12fc1648085058636c426082931e8e38cc024988d1eae1dd41ae8ee28983021425f82c901fa13043628db100a609f435082c31c623ddc41a845f2fa6350626f97cf1e7520d6459881f010606cc77044c18d861b142608e311d2e3cb47a0814900c6526429787571e75130636282c3052638cc6d98e9881fb20d46a0827d0d4212fc16482c31e8a0a4c7198e990dd2012405e8149120203f445584c09e8b021441a87ef097e0b241618e311d2e0524797483584fa1a8425f82c9010a0b0c17b88351202240c455881d08be137c6d88053010204d47a2829301fe38c27a2c0ff1c6520d613e88349e5f113418d4db19e5e36c41498dae9e5f0a6414f8f2c9a8309f43f784bf0592021416182f705ea3504772829f1c623cdc0ac843f06353b961618daf1af6) (ReplayFast.packedGroup 6 0x501c9cc879c996304b49274c898c5e495a5c9c84f257927de07a873693db1024b4049ddb1064c124dcd42d2561127e2a7941511e2249c47788bd0c52178423f84d108ba127c9cf48e38f7e193426888e2933701dc4cd85f51395266e22a845700da01dcba089ca931304440a1497d8eda3d3249fc5db21c90e4e3c891f682a305444c489eb072615244ad89fb12f2153c974955111de26ac4248691257a1fd44ff469188aa05ec6e289f48bf73c0477c835106aa3bea0a8c15112920e4c49f821b076e00a434885fb06ea0d240a889eb0d1a0094343801f058209ec096874f022225f474d82f91d3125f675f8ec306f23aca49fc9930bf624fc4c481510a9227ac4a4972f13f524fe20b899287270e4c4ec45fb82a217e44c4839313d6009400f85fb128226bcaa9914b130204ac1168c888bf705442fc8989076e27ac34680250d0e007c4f6899b0bf6554c8a5812b05821d3c4be8583127e153c4ee497d814e1bdcab1493f9ae632c417f8d208bf7101c4f580170d1a00a40128687003e26e449f85510bf625f410d819d0e8a439c096874326a1266e4c483b702a227042fc89eb08aa005c22c868d0d2200a401286870cfe007c0d095530f4e452c1ca860902560d1c3fa8b930e9e03e439b85190b02266c6bb8cb30a3e35ba4f6c15113da270434686910d0e19fc0d087a72a4e0e624f6c44913d61a340128687003e471449f8745025a1d0c4d0c1111d4925ee9dd93f68b5b0d647b645498a9225c431d863513d905464f5815111da26842a7897b282a16b24d0c98913f525ee0a888ed233d16b631693da82a326244fd81510a9318b49ad4151826227ac1c989d9044617e422a85ad2ad627842a488ef23521fd44ff897b2dc61f544d0871701ea1454b8a86090c22554c0a889c1273a264a2d6c9eb072627643fa854f13ce27fc4bd897903b249b4a3a85ad119926261c989878ff227620a8c025003e06749d1820f02a204b24c2c221241d12464bc89f5116a27821c9c393092227ac0ed966092f71efc4ff439393ee256c1c997e713f5257610c8ea6929f06748e544918726261c3f9839313ee253c4ae801f004a005c0148989130e1944aa9897d081248cc4c283b70d1a1a440ec897b2b4a51d43e5849092f718ccbef43938726264c1c9897b27e244fa9edc62f27b544fe0ed840d0cae10c41db84550d2200a44ff94df227e554c3d38c91068e5bca9f8c7bf0c5a264c20681db12164f8c21b85b303324ccc4e088ed11de554c44891a919220eec8e8835113554f8e206987292f727dc4ad439393ee27ac1c9895b0caa17e40ce958927c623e4452897b081210e29f1c62d0a92197cbc7853f129255744f0535b8c5e18a49ed519fae5227aa1c9c9f712b61954aa989c1233e10241c990b893ef27dc4f553518b064d4289fc9fb13ea504c4e049f793ee25e4c3b919f30ee45149ad49f792f2264c4fb913f233f11544fa94df13fd27b622a89eca27f177c958817b1096212441f88ef28c246b44c149f7a27e467c4ae89f7130a23bc91991ad130d467e32a9145233e06a48f789f4a33f2704bd989faa28b48cc4fa513f92f21efc8cf86330bbe162434883b70d1a1f343e5864d03b24ac40bd884710962124470883f11de1344a3091ad0922260e4fd897b0be245144e0497b8f4e2702248c97b1306261c648863f092127de22a884923524ac4982913f130927b64fb94df13d94f6e22a80170052009400f896b29be25d29adc1db081a21748f188552352212422a897125624c144f6913f8eda44fa94ac3ad087948ce22a93aca43f1f148c4519f8bbe467a8f7c5eb0f4e56226e2c5eb1b89477e3c88fde8b4b17b42d251898caa0784a104fdf8bda16a2780cef91e020d3c1a98fdea2db0a8cbcb47778eee3cd28a5c7a7228b19540d49588a283177494951338fc21cd2894c61b0c2a1762860d13d0731392e7258e5d058e39d2828d79d0cb53ed62058c229f5f531cbb44fa78e8631027cfc62f2aa13dde17083689eeb19148f74f7381c203645244f7181c2556a7b5d11123e13d9634d849b114d2e8623f845d17413d6e8d6817927b53d6635d973e9eaf0824b034f5185a655927a6c3f506dd3d162b394be837b17740de86309e732124a2a4f2f82f23ba2778ceeb1ddf06cc6dc4ee5a8b60af43458344933f2db4772844706ea267c10f84991f9e0e945434eeda8ce1eda772c19d043e472a771c647248d3a9e0ce90cc9d2f0e8c9194e498326392274ad5b10eb5202e2af880a9c9301dc2f283a32555390e0bc985e9c83132c263846922e11f0608290c68f071e0c3e04e3f8fe62ee271bc01104c938cec30958c9c6346b4716c3a32fc137163c885a88707064c19183829b7b1ea419e839487d30fa49e94dbb8c5e514a6dac0db27a643640f44db3865e4be41ca87ab2ea936c6086933e9b5f063c42d4d898f22484a471c8e328e935ee0ce8427042135062a281052b5133be1d4817d250d338e2f2921e9997043c2a6847f031e4d6c91a4c7ba95651aa63bc63524ad2f5e35c9422970f452c9f94ac782f601dc3188aa5ac8a5312405c1d3021a202a549c1d30fad2a3e0e992c51b1207e21f4d0d92539073e0e783e8853b0a7467747ef8c661fba546cf51051a3cb21b4c369298529f68f381b8943f221c860492187523ba2457c6850f560d1c1ca48538c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc05391aa989f313c2af855b1481313e51e8567189d4cf60e99578a66b59245a452fb892e626a298c6530b8e14c431251258c3214d2836c0c7025139c6738933d1ce93c8e83691251dfa0d6c7914ec3a26e3b0c99a83c125f54cf62708e6ea677006c0108128a5f711140a98209044e10b40d092e9072d444e3a3891f22253b0e2228153063a0a84152831b10e60824113822d0be6072c2e58061299204a405e80c701920bcc35592fb1d85343e6878082a66b1114104842a9d8708b432993350e5615ac31f8ec30a6a5de42438023245210aa99ac22d0ca61994312912d0f8a10aa97dc70322b54ba63d3842c87af0f641eb5297805e49f609e8080a4db1fec3d887f088c3126c23051bd817a052c297987ea377157499a4b7780822dda8d3c02f2a590dee2ed837a9eaf031c7ab519f8bbe61a28c4c5e72fb5456635097d2927f18ac49f4efb8b223bea8a2c2dd22b144fe38191f0a1df0ba4c4b4d8780da361a873c14b295d43960a3960ea14f177cb6548a78d4a229a7ecc0452ee93b0e22c8ec29f7755a40954f179e2e04aa7ccc2e32ab127a617789e889bb033426e4f6d8c8643ba7a6c6472d59246ec12891a8c9b114ca1c45b58c9a16d2792c5452b513c0608895a6810f15140434efb8b96553a761d70102553ace2f096b29d4f18f4b174e9fa8864e724bdc62f12f537b62ae979e917f18e445f86030c025a4494e48bf8c72036c2769377117e181449a87d49b23074cb334d7380864f82658ca9502f62bd25fdc7c727692fde0d9808296ef1aa49fe8246969b3f641448fba953f190cb6e4a2b8caa18942e5821093ef08f40088025018e43b24f0d57b13c127ae2d4864893c3084c0ef82b88b5b0d4c2d64829905220824dbc1a92c0926d6b39863f258e55024d9cf9b1f3a1d4c7cc49998c5e55124c3c41f024652420c2c999030a28ac31791e11013228c8f69452830b2a7c0ec862f136626d44db8b4d081a242c21b898711da23bc0988849234e5d348f581ef031606540cb80b7006e202441b8185074e2ddc0509198930f18bc4c3865e936f18bc0ce8219081648ec5fb85e127c926668dd91ac930f07642b3854f0ab615845158c0117f62fdc26990d723fe041420595791699260e2e9982c929318bc7ad469181b20502248c3670b550dee0bd933a82a361e4a48412b82a2264c4c389990ca20decaa9843102a227ac34680250cfe007c248812b12921fcc087855313fe1a444f387350e3a3b5c3358ea28d2325244ad8017003e1a442ba89e1015601dc3358d908d23089c74f44918d1a19fc24889e724fa35cc3f989f68923256c2a286910af648cc248469189be256c346867f0fe627fc39a89790e3a1a44792437b86f627023a7c1d303f50dee4f58117004a054400f8133082210c434686870e9e10b43a18ed282a30dec4fd8151043a261c1bd898292ff25fc21e4983a466260c4bc89f512b61a444d8c5df0e8b0e8ca30883f2c6d05464c3874506f605444e489831362256c1d1819312f210f44bf9144930f261c4ccc37b13f51d161bd8745130e27ea3a2c37b0e8a27ec4f389858be226124bfd44b113d1d1626f837b02a227ac34686870cfe007c4fd89c913060dd43a287f304f615144ff87350e861c7420790af2b52408c853866305ee46241ec904a86f70dec4db8cb113ce37b44bf89eb0d1a1a1c3a285430e86266410c939f12b6278474c85f5229627024ccc687003e46bc4e0827b1d32256c7538999074209a48054e998bc63a5c8de94b29bdb25fc0f089eb09a2276410f9573083e084c4ad81050bc6539c9d294b299630dec65889e699eb028c8744cb193d6150c31589932d26197a646c0a30991276e0e988ea936f0dec4f589490cae1a3434385810e8a005c01280fb0aa2279c4bc80db0e863a324d8c19d004a007c4db46098bea13221bdc37b0c111e768e495f68c1318244a4437b93d60dec4d889790e861e724d8c993136225fa4dbc12d27d126c6ab98e9886f7256c67a8609003e25fc64680251962178c4f585510cae152432d88f9106623c441f88ed002e3a6c304801f015619342c189b10326276c2c489b712ce11fc03b923511ba0dec6f649db93b601dc4c449b7832623c441f817b19c627824d8c0170052009400f89b112c226dc03b817b1b5533d62f189eb0aa2195c64685f52296152432d88f1107e23bc8718e9b0bc611544fa8979138205ecb65819324ce1db40dc970f133132364f589930bc6154432b85490cb623b4098818f2806074c4bc46098c1225fe0a889c88c1325e47598ec3034217e43d386870c12107411193df2eae35241cc46099d661e9c32b8549191a3b0c2fc95530c120684ab5845508b233d44bf8ef982ce056c2894cf583a6005c343867f003e09dc1cc8397080e0cbc485826319ea10e44ca4cf58d0e19fc37c8cf49d8727ac32b8549191a25e4b9488ed026234844ad4ebf8dce4a5a759c979191a195c2a489eb0a9e27040cc81172679323664689929d371154718c6432aa932364f58e9b235e2704646897913b255cc4ad869124ce0c4c4cc4c8d92f246bc4e08e3112b62574ab58c8d080e153c4cc89e10742536274dc21f1d33195c22c858d1aef55c43fd469182f21a444d54d7388aa11642bc863f0a2535be97d88ee9a43063c0e9941e99673db41a98f328f3b18bc0e98551021e) (q (ReplayFast.packedGroup 6 0x467b8cbb0062162c41c9301091e0d2c1b38bf714123452118cd291a2e06d463f8cbb0062000467b858b0b9616f40d981cb046209f414982a11a12348c02a86c50d361bec68e8839091e520a118c1b518fe06cc0008cf70b16448c68e859514fe0a141488d0927fe348a0dac00119ee06240008cf70b9216f4ab28cdf035f1aec3db418985c234620c3c0472d7d00060008d1682d7182c2de816102ca19b201ec15b045d00060008d188017055418e4001999a0004173815b08960c6a000c00b193200e40c48c7f0516000469197b710ca219c447881d197606cc8d38cab199a03241da8d1a8003062463f828b193200e401e800b0002342489b8cab00a602dc0b58187234d05ae118881910362184124967d0ce634a43fe83651a2a05ac65d41898002342402e829903120a346578d228313000468482992a36326411d86190b16182c6668161089632ec0d78d230daa536cbe194251a3a146469286ad09ce06245c641af80023424a8d8d2705321d44be18d248313165469440838cd6161201ec03d18fe0004684951b1a4e0a746918083000a1d44692403d9976002c0008d090b9616f4036828b0366072c53b803d0536020e2e485bd0f6d00f600585bd0b9601b40e58cbb03660a2c53b803d000234240028d252d76219c40e8189193206bc6558053010601f409d8d1f05ce0a6c13c8d23093634720d7c06d047616342c885c70b7a018c05e802b0096347489b8d230992126c545418980160a2c0028d252d76219c40e8cbb036603448d38cab03121ae43f2976c83133474354800b193200e4145824910ce461c0008d091a4a5d9c89b8d2280170d6465d40058fda4eea000c267000200141a5834d06563bec68c83c11a290016000827f0b160014433881d00161aa4351869f1a3a3494691847b29b6326463f803900aa19bc03e8187836632ea005c00100160de468a858f06ea16441a483c11a31002e0058c99000a0cb468e804110ce207442f886b000209fc68c8187031231fc02a843f05ce0c6c09a815f0102125c68f4189887e0b9c0ac8ca8830f348c36292ed2a26015c63f8cab028e10fc173831a801700141968d1d0082219c432883710be2114435800104fe08c41d88d19199a01b4229918718e6163c2c38591088232ec00583c121520d24694837522aa165433a80db09c606240c381af036a002413592ed0d9a1b2c2dd88b9094a229a005c2670b92172c1cb8d1506f2002c0b58237101a0edc02b914f195542a62c7859107820d941a346758b1645542ca84e3149a058c68f43b1800242a463f43af8c32162c30583b0865b219c40e832d193219d42c583af227e31fca6d84b52696348c23c84ff0cf219ec69287510e8e349a89fc001215301543378d39197519be09b866e8ceb000413f804718fe32ec0d991a70cdf32ac0648ccc875f0cb464c803904fe347c1d7804718fe32ec02a813d1a710ebe68f8c9910d22264433881d0c32162c30583af1a461b14374848f07634f0c23a43af8b16536cbea8c7f091e015493e432d90d22264433881d04fe162c02583af1a3e0cb469194db2faa31fc247803300aa2fdc65d43af8096162c16a85011a4611d43629172865b162c23d87571a490016196800480030004196c6a70d3e34a43d88d228003000443688610b92172c133839906560016bda803d197500062e485cb04ce0e641958d1b06fa09fc2c58005108a217c00092ed04d6348c33797b5008200cc68e94db18fd000613f858b00020154bda97b718fe1aa469194db1a390cae1a5834d2e263452002c005075e3332002cd191a360df413f866f0cea42a468a832d06560014bda88650816223c1d850a98d8a348c3378d1b0606349c2e485cb04ce0e6413f858f0b2208fc1a4834506ca0fac1f883ef197634a489f97b91a4a219c8c390a9060232ac18d8135029e34e463f50a98b16015c02a8cab18fe536c8548d1d1932139c8aa43af9a32112c68d837d0b92172c133839904fe163c2c8826b2a2600040048c7f02c20ebc68a8349068a19c61f7831a875f346c1be85c90b96099c1cc827f0b160cb4194867108165ed45f68865111e32ec1d7817b15f142a6021858d0b2202f4b414ec3997e06cc6424c7d98fa06cc65c45bf8b7a16fa69cc28100660d640d98d392f692826407881890e70b0c18d40c98192282443984d3041211142168153044e068411695950b1610ac33285f32732194c974974b1eda43c49f04a09841211140a9822710e608b4761866b22d6568c8cb40c9841211140a98ec3044e08b42f980c925d21eda064c209088a054c11687f30412054c4398ec3088a089c116866b22d610b433285f30ca6101c06495a327921db408293f1018a282426f8a17163a2cd459d855f08ba1c746b490a90d6644b2504c63927e64cf45af8b670872282491b53f396ba202c51d40c98412054cad188731d861114113822d0cd645ac21686650be604149f993f1017a03249e1840718724cf45b0541f84fa0c729f9c44502a6082411682270be64fcc9f8842ca7e708240a988731d861114113822d0cd645ac33295a3017a03249e18b26a7e3581c960516ba6a245aa9f0c5d90c4a0194a6453db89ce35a29ddc6b32ed94ed638e8b60a74b13946b5539f8a6214d29ccc01f004a04a29bbcf23078217ea91bc5dd246d4d6e8e49018a6a3) (ReplayFast.packedGroup 6 0x1762a6ac0d903d112861d4843c82ef10f44508831113e20fc03b95b1246a06dc0a284a10dca06340c8817730b548be2268f92943f0e6c20494d5245e16cc2d88a1f113538b62f18e2d2665578e19783f10f160dbaae3c3a30752301c8da8bd8ab6301dcbc5843cab53159408696d32217442c9a14b8f8e422e3aad3d09b1fce0b2c73d4dd78506375a457d1af115d3afe2f2807b1d7d56963a18c6a916b2c045fc8c0317fe22d460355958be6562610e93a2aaeb18fc923453180ca171c3128531302555ae32a834506825c4c3b498649bef38bc79082c91e0d2dc61648df694f729ec1d4839b14f129ee5b8839f14f555762728e709f8f522c269955c9c973f1c8168e4b058a3f6aab4c61107cd558e2c5949b2d89558611193b8aabb003c00c8100aab31f141f355518c1a1844067554f88ae116429a812aaa8b2b5408b8b2aa2bf0cd48af55418f8a5dc2a97d45904c1218e0e9818f10c607aaa96d5c716d13d0e1ae8f42aa27162cc275507882a3022a6cd8252daa52d609592bea95717b4a554f67807e3d9aa59c0431ae65f02a55c645260231ec7ba5443830605e45644e3785760ae433d8e3683cf05bc0f344fb802605bc27d54218042004c07c4cf986a233e2a0bc6bb280942ce022825c9e7b3ec47d184951f552a3679e8a8d1e8d3cf68598f8304fe3cf2859c283050e3cca6b6cf7b1b720a447c84b738ace5042081d42107ea0c3422394ab02063d745b9950127fe5244a908d6c96e750841fa81031eba52ac223830d23a660a40d4821505fa0bd47ca94fb1e91223e2b39417216521962b3979d2165040e11e94ab2886111ca1083f5061a3dec081950127fe52cca488f4906fa0c0c5b98f9530563e3a081c2c328420d2c16b83f51c760b4c79a94f910ca223c7bd8431020552ce24c95009b6750240d08db296eb18fcb284b738abe159c2b28b7516f24b1c5b951a7903a469aa55d42107ea520e2238f8a86130aa418454558ace1d7aa25c88d1a91512617c8f5e8a8f1d0c2a3544386220c3450e4f6f9ede510cbeb801329c9117e46b845f1edf3dec7b7834f1dd550862239420a8875f5cae488d6a2c31a148b05421861a50845b7533987be4ce41f25421a842113446b830d089a5f5c16987f5304d50fe3e294398c8e5baaa1bc06d282150b62ee91a4a84724dc42781e888bf5f5c403801308bd5086186987b305222bc9ff53ed8ace517278cd0611fc20d6478c49b783b24fb2457d489035208544db88af22794ffe5bf841516f54fce1118095038d4fc619b876a8b57190c2d553e18aee1ccc28a53db8e66191cb7a44bf897e2d029ebc62d28ea156c9eb53d9881248b434d9746897f2dec5bf8ae527b21efc25f8b6ea7b32e649ce8855026246a447690b928ea2e54c2c8b90a777157c38e88c0a74b49d43ea5383814a4b72987c62f2cce10e4c3581d1261d1bf63de86fd0fa94dae2f591d8a61f0414987532b8396071c0ce822ca5d31834ada477b905620c409888f30ef607da81fc3f92c0101ce0f481ed036e00bc0eb81d500ea01cc8f24ff18c76157c06d871d11824a72646c5d30b8632327e5c2bd28160aec0f286249cc34edc5a5cb4b082a106c5a84b4bad922d2a727cff11cc23f2c1648e4e9cc30b2c1638e609fe33a147f882c5207d3f1e72582c905963f1a949c72d0a3143ae2e490eb241149f631d932aa4774a6c95844a18bca249c41f93830941117e1b395c880771a8401d845ea46f031c09643af808e0eba8cbc41316bd461e35b82e52aca13fc172883922460a842654dcd8d3e0a3c6e651738ab629928b5c74314c145561628cfe9a0719e4681477d8efa1daa8a7c6470a2d451e0a4949886730ce43b5513f807e39147b382c51e7d440e3219246a15317ac2ec4ff58c864b62797c3a91e5d3f4e35882a10df13ebe32385129df7410c74582c51fe923063018605118213b2719c1d92b3137663cc91f89af341842278f7c9adb0bd47a44d6b8bce47e2694d7cb1edd349e42385b33095349607a85169a3f159c68f48cd8ab62334a3a4d23adc652d44964d1f8c76197c41b88ee9a3b4d6c32f46758cea376268dc5db2525346613783989a2f5a6439a4d158c764a7438e80db278d3426b74865a8da31b4437c4cf783b65a32666c5e10ac2214a25fc417097e48b265dc1d90c7216d4423924c995718bc7e948e99f5e23a2654c0130159326611181a1247523a631788e898ff18bc404c809087131cead287d497ef0e8cc0d4b8da57a51241f046758cea404253fc17d14c9282636c848c925f0764a1f93049173067410e8210914f1e348034861925e10f241bc63b0f72183c8d493550fa51bee47f86bb2eed1b369ec873a870750a42d883828d970ea4719469b9122226a25fc4bf112919d61478fbc89d316442744673881a5962337c56b09a64dac96c45bb8e3a55d4a3a4587970e0e6211bc23727b635b2220c5c90b960e5221fc4e71a950ed61db910287631abc8a34369896a4d2a196ccc71af216546b5432b8c32162c30593a9107212cc28b426b847a163c2c687090d6e1a5211bc4e3274908c624786f8836b0d9c3db4189829a579a000c00119ee06240008cf7046206d41b48d18836b06d463f800119ee08c465d803104fa0a4c1508d091a2e348c02a86c5046e347424d8bf7103221ac135837506f2133468a423780aa))) (q (ReplayFast.packedGroup 6 0x5b7603b854d02855b4e2058c20ad971d0c0889870ad933e2c8778f9aad8b605ca3a4e959d2a10d2b5ec1d3081a5a02b59c407020a0542b07c11f00d527b60ec89ec98033004a3a547d8cd641d25e9d279249e04140919477235a23b4462947d2c1e2f4a292c63b2bcd05063a1855302221d6c292814125931c5c96455738a6217620bbc56502ed4dc60c797eea4a758649b88d2096cb51d4bf2893894e746a486f92d89113494c21e45b18b622cd23bad479021a1dea2d8c7f514e61dd4b5995731112317c2d88a4d01b615749e988ef11f2212441994791fe22d923cec1a1083a46ca2d8d6b30eea55cc5b396bd1112317c3ba96b314e61e7463785b1180d5af63ba96ad844647123cec2231b6655cc63796ad0ab61e7268ac55f03a63452b5dc72117715ace3fa8c211112317c63793d714e54e4e9c98846a217157c06d810d221651e2b49c74b18aa319ca3b94478af630162a28fac8eeb1fe43ba4c01925a1d0c2da47758eea2cd24edc3ab288d261eada85808eeb1fd45648c052d765a4c4ed888918be31b48d688ed11e2231441f8775149a5acc5ec4775883e087ca488987020a30043ba947b17a53006a3d8c00917f1c742af88be980b2b2463796931112317c63691ad11de51b4478883f2d76276c5da8c07061a3012b5dc8892d26276c63691af043e2934927810518be5ad606d8decad6705e46da49db9592276c63691ad11da04c4b56cb672576301ab4fc61f0c420f8a4edcc6f18da46b4477884913b6222462f8c6d235a5a4c20e88f31226178c8d9818b16ce5a7c944546da3522124a365693ad263082b4fd33f0ab61c74b465693959231b43fa888918de178c4668c5ead230764b38568d860e1d6a6d9c41d1b6559f6bfc964b2a8d4a060f492810289348e0ec863b1a4559ce31d97f9248a599a684c47f1569222626f888914e71fe463648e98c5a1efc6844889830a2cd21ddc40906460eec21a42ab8ace5c820c2c8e905562224b398a7303090eee34d83ba94e7311c5398c7f84324712539ca4d14e631fa50fc5f90f6e072c14e8398830b59cc44482ab11d2287cb468185081218bcb3e895d062d5a365d68f4524b6293250fc8e9111259cc1558c47030a287c204862f076e59f432b87fb0432109cb4f8bd8ad070364b40567391d22224b39567d90122932b39cc4716ce10340ec96b4acdf22748f0564788320f82444c8e90556222452691671a3a2d9a444c7f522ce088c8e28b6718de301c9ce813111da222268ec62f0ace3472ab7c0a32add591612b90daa8672934a198b94a4570764b33497dacde0dba155c8e905562b241dfd1ad11f222948f08c46855725f44748ac9235a23b4098940116ce10840d4889103b25ffc19087f5158631bc1f083bf05560bec5da830d06222e545268bf780ea223a561c7bf18dd29ce2058c4692fb317c474897d030a29cc20a8bf694e707643178aaf082a478463f88a3121629348f68a731d662b0c32f497d980e0764317922b159246b447688ef112246a420a87f518de0ef41f091d1176a0c844be4185830a2fb2915cbd919562b22474c8e91669487e10c91ae91d323a46104c3b91f222944cbc40f087123a64748c5f187648ac4cb92f516ce191c3d3974b0342487c0f091af084608641cc96378f8a0c6c18e83f3287e09bc1f282b5223155863b68b3d87e650fa4cbd2f5132e0fc4ab09637167a0c6ab1bc3f12ac20c5a4cbc99725e958be3b6927c932f265cb178c46932f311c4cb8b3d062d265e1f9943f0f62265cb17ca4d180e103c63f49978c8e1ccc2fc80f52d5e5c543a58bd9132e2cf64ae8b66932f265c1d3906720d21d448354997967a265c10c97b1300d48ae61d922a835f1ac40d755618f1650fa92ccd49039548ae5f18c46987730ec4744f5b821a159cc1d4c3b987647147ad957316cd3d6e1118a4d0ace06840e985f90c5e3cbe086877b028601b40e54c3baae61fd46038b6718de48ac444ceb32bee31542b397a5149916c65ec92bb10ae04c444488ed2ea657dc2d8856724b22934ab08b9491d32cd44748c20974f0ea478848e991d22b245d386571e5e3d6c8d7924f236a08bc0828123187646b447c88a52bd5583e8d688f92c0b229425055ebab8e10f261dd1ad11de212447688c5188a2f2461d948fae3223aa7adcac911d2311c8d688ed0262591c5b34f2f8cae4994af186570456311c7978bd891d323a46104e2d91de5d4a474c7f515922e9c71691b5235e087c526924f17b231bc082862f1eb61db4474888f18aa01d48ca8b949c5b2e9c5648c5f1c5a1074197924b235a23b40988b6726863484082810d18ce4bbc5264e2d95921fd48d688ef1092276e6378b6713b62f625f1c41331112e9eb028ba715922f8c60395eb166638b458652a181da4a825fbcbf7188d2f8e6108c07166a2b245f18c6f291e0c4c52691ad11de46a4424862f061a2ed4af3d6670c0a5fe2a47d1ad11e220fc602c3eb083e5a745ca83a50ec209a4526821f09323d1a5f1cac9235a23b409892bb16cd2ef610f8986974f2cd456496050c5e46b447788492352523c6028bbd17c6579c47581790c0a5b845d383ed2c0f1144775548fa35a23c441f877517b148aea4788ec9587153c55b922b158558163fa8b351592301caf5d1ad11f2229474b8c46abcf46b447c88a517da12845de55b1a412) (q (ReplayFast.packedGroup 6 0x1d2a326d1b5065e4c1cb7a8b40832318d40c84525944a46d4b7a8a1a80df01bc56697291815075606c94232ff101bec2680730c6a1d040c6806f08722274450884921c646a44188ff103aa2a845ff817b233e18fc93a81e908b61f5406887170a321454269857518065b845fc41d58e8210e444e876f10923fc4bcb91a903c218d42189729150e2b0454a83ef063a07540ebc24d07de10e444e91a906e60dac3b683d10fa21f4c38b860505e60344b4041d5ab3e351c2b2855315762b1437b9575210e1ee43ab87d483231f5c49990a6831b06345508677169d0636bad972914e901be31a840f154226ec0bd806f087a25fc44e889f0322063442490e324fa20fc0f4919f0ee206dc03b864c80df103c55085df234a2efc0bd89bb137e18d41d68b7b03aa214403781e910ce0364a7c8ba907de093477e41d5881e2a841d68b7b0bbe46945df863511b624e4461919f214e1a943b681d517521c7c06c97972ff214944168601109a589443b82cf05a20bec020824924724ff20eac3ef2c01035e1d6807530bd01be40b885103da07a40eb81d501ae20340c8806f03711dbe0c1979a8e83282cb948a2c8b33060c658407380e61664c2682250ede47141128741276e10c42148c0b27722e6c1d08f7c8e8307d4a7487408edf1664c268225238a1dba2ccd84d0be201cc31a8805184a2b34c3b85df16d61664a2f822118d6483c62e845d0a8a31643a595a50f412016039984d0be218d42c48825155225644aa81d9100a045453a48258c6a177c41298770f7e4ac42cc885108b624e4b7194750faa1c5c43e8221241e317243ecb4516c215e4b2d4825adea2d4ca2f82210e96307c907874318ba3e5438e90ef1f6d2016a2f8221158a483c4718c5c8eb32b2c2ed8aa91596102c9f247418862302c5b58c6528be4cb44ae840f18d656940828b9b28f609a4467887d06151bf644d889d110e438cc374073b09a22d40c080728dbb458c0d0832f2b0e0e5c0158d4905661b7489483e680e701ccc2688b5310a18c2363c1ab21b6458cb354631959a5bd45b5419583a6177c6774073b09a22d40398181844a4712089d1770c6101ce45a87a7309a3c5c2f881350c6a1624039864f03a65bd4209895912aa5984bac957908725a045628197032a0414089889b113a22842b988492352244c0f686fd0302201440688250d8e2b0438e95930eb21d0447246c789be5bb4073873f264101cec42863514ea26444c6817b11ba2d041d6843d113a227c42491a9107e49d43ea86c70e3a01ca46ed8850bbe46945a4832f02f618d446e8b610e3a35045a293070eda4e3c302917c9a831c74a3680e1113a07a49e384390aae15148cb92db16c52376c4285f10c7e15e446e830f168923762ef91a516920cbc0bd898f0f4e1c7c46e9275109a21244288913113a24e421c8759080e1cfc3a1924b26362d8a46ec5df02f61e9c31a87d5271e24dc3b6884f11b22fec3db81e9233e2454068845b11b92a4e355922691bb135428948b58ede61342188c0b2e522b3445a975b16d522d61128c0b28be4cb44ae874b2b4a54845cd82691ea91dbec2684310ede07d421688dd29d20894bad8bff082622d246ed75b0cee2a823b7c5f108621dbca7488dd169e2ffca2f932d0e3a350460148dd8be21dbc11294e908625f9c2168b61081e22d638e96c88edf164ca30945f04421d2c907876f1542300c5ff88b50e86511a3d0c57b1f591dbe31a8c5d0e3a4e9456296a7132e1514b75889c8d8f2224bfc467783a6193c31a858902f6177c549883b031e07b43b6876f0ee226fc4dd884710962134428883f11aa244c49c92870372467c37e83ad00da116c5bd92dd17f2124c24b849b11ba1d7436387a10ced51865a78a75274a1c7438f8b61168a15e407a9460af3f5d6c6044929882624a2bcec0db30a6431a5bbc26916ed5e6e3b9927cad8b0e84704550d8e625432aadc55d01b6556ab5ec24d2099045620586351a465b14c3996bd267a56b408a4cef99de479c88e504d88164132bcbc84923521492bc7c63f2e9315ac96c54b5824652d2b9fd0cb06893e5e7758f8d0b2a3e5a27ac4f50a0a1892693c6350b2607bc0689749233124a60e9911d1a4e24a2b73c6852e7d572e0e995cb27dd41368f0889b113a22448d496e687034134801838120c15cbe44d889d049a22448d4972eaf17223489e56298222154c18581430eba099c0369628aeef104cbd457758c3a083abb9c611041d5dbe1f98316ae1f059428a51e5acca039a08ad70f022604540ca818123c94c8638f87598fa24c843ac43bb87360eea922d2450fa15da622d920caecf1044bb2c19910b55d360c187732e9a5cc2baac18307361dccba7c43d2e9b49f444e5741897e2e5ab25c183290d3076b25875a8363338c2b281b0982f0444a734c15982a305c60a854b18394b0e96187eeae7f1a2c3a4572f88125b9ab77c1232ddd5a9e20789972d4e31ca977c12325dd5ca62ef817b0e8951860bd85df0c6a51849d2883d0e2e438c28a845b233d4e960bd85df0c6a518441e884923524e92b90c6e70eb91a6e20591e10d360f82b8cd29b23d53afe2a58ebea4e750a49399746ae2b176c61d865cae1f10340e9967903d95c062ad875a98e71c7463956f588260eca9c6d38d0fa95bae8d488bd0e3a564c2ca92f0adcf5fb41f056e18222) (ReplayFast.packedGroup 6 0x1bc08a813f0f1610c45b4864b08565e7c337c7a70342287a325cb692bc65e7a09fc115027e01ba0cac78b28721f0c48a831c827f496c527819d0f1617e431a813f1f6a308c0ec91e12d065a0444e8bb701b621241fc866f18c6302432394390e661e9c30f8d270f6d04fe92d8a4f033a1e2c93c8c09032a265c4508831233201b40a2813f0aca154c2af810518ae31a486b8c62832b036406d8bb7221a318a08ac64b022a065456590b911de212453a81b18b324b120cac1150c96065485c8e1511f258145a4419597ba06545b441158c9606c4037864b2bc60452325c8050c961d6440690b911f248ec452843d07522f02406cc2317ba3ed495883a9254d201632586350862201454a8acb0bb642e49f288ed11de103c46288491542447492791af0c06041411794e702462b12402c4312e52201485c88f9114a49942508bbe900b10c49328c088c972014037880d0eb2205c218822f0eb2177c0bd878b0c6a192c91d81a91462308ca29856711de23e442488a510664c3c5d583f9104a074431188fb2872306a412c1a90422083c2038105087648e41d68c19232a2dfa3acc6350eb1205e2ef817b0f1618d4325923b184642e447688ef11f2231442488a5184606a49f281ed252a101c0e8860316fe085c8ca81050246305460c934d183d2016037880d24f20fc43c5843118122a840bd8805145a36d418d943f17fd201631a90b911de438c8cf845b02f642e447c88a524f207841f887c50f1610e494a840716f60f949c18bf9266e2ffc3238805277a172ca789360901b18d4b94971515952016886940b2ae11e8636c90f48d370fe43c58c9117ca27044de81d90d36556ca1c8bfe8d370fe43c5861b0f860dcc12c92ad24123bb2337c3f9184607644f6840901b610e4631889b0c8e1ccc44887f10f7225f20d8c1b1217223bc424869b256238545a941b18cde2b2a08ac11503611df65bf9731178102260cf808903991a963e287a3066e1df234dc5db0c6a2aa453a840d27c919be5b498771845193632391f48c9730244dc8be483632b2c53a97771541045608a8c091c2a2d3a08ac83b07462da43258b4e80e71c5cb5c406f80de613403981150362309452881d923e65f9c5b541d7843a47120d8cc2524762b320c6c56524410456037984d00e610c408a81d7085606340d887a703420e54190869b06e359245a941b1886218d49db81b12c921a940ec9683209a1934126831c83af5f9c2f8843103ae06a48a5831d0f4e18d4ac0837103b21efcb39971902f62a1cb5e859886e31e9c2f88593155205ec2ef8191234a1db45e09195200e1edc60c86e10dda01dc2b28ac71a124a0460d8c1f01b219bc5d5872b2a1a09341b8833283af10c440287bf0f425ca49ec8a9503ae0c723d0d23b1541099ea8687a083632f94bad8b52831b17c431a8431031a089c0d8826703b238cc40b91eb1092227421c840d14ea035c5a041b18be218d440681d91c6606c440bc17b14ea2b0420696572caa2b120d8c7a723d6277442588490eda249c41f889d232a1edc21e84390dc2103453a81b116bd203631a8aa916a605ec0c881d32f0a063c0f6876d1096465441f8ce32d452016554972917c91e8628a851708ce4da2133caa916fe05ec06b41d7ae522aa40ec87bf081259cc21c972f150d0456037984d00e628c44a1894703ae045450d41d7946248ecbf38a0a80df075c037984d00e6099a337c63f0cdd099e52885f104ce2f7c0c187a12b962daa3d0d801043a0414bce8c652caa1d2cad28ef484cf29442f897e716d6074c3d087a703420cbc8d98397080e099c40593ef18ca216443d97390e7e5694bf480c92ca91e865b581d30c6a164c2188c0b217a104442a8859109220c443d89132cce2ee4b628b9b049a10b4086880b18ca18fc3d0976b0ad6134c62c8565306e3b4406895a327851e8663595a52c511dc62b584d329e609dc24386db263518c6126836a8a4b15ac98d41d780de613403986350a4a068495b863103ae4cd43d096490ee11e8695b81a10f4e164c3b791a5113a177421c9197080e513c0539193072a19ac90686b928791dc65a4974d1681075e21891b3080e10e444e97970c9a075c18e47418bb22234bf1464dac922d12318d84d00de149495b8073143618c45128773125118c6037807303421e9c218832f072e466414c831c8a4b01bcc2685f100e61494318864d0d4a074cbad8bbf08c61dbc8a085b310aa22745fc94032e62300cbb58b7a8d4b2d3cbaa8b488c9b4ad4c00821d080e041421c889b113a2314424876f1fe22f449639655179e2f543a198708c6301ccc26806f0a4a10c4bf39649063a10c42168b4f081e265c44d889d1142231442497971062244c7f88b4516c20fbc31f8f8b0cd6567c0a0856516c65dac5af4525945a5f9cbad8a1a80df01ccc26806f0a4a2b34039984d00de14940bd8a510c62493c8da810517be5e7463283a930c2390c03b8c590aea3c4a292c7a70be2164c2928a0b0c9a2a540c191a50ede177444e88c7105a243c55d84392e622a0c8ca86f7082629d492791af25960414332866b287a5e7435c8ac123aa0504562464da36a592453a45258f4e17c40bd85df234a149406b98af03221db45fd864d134e26ac5b79195200e1edc5e797170dc2245403b856511a60ad45e882a50e565d146d586778ad6)))) (q (q (ReplayFast.packedGroup 6 0x1b040f795751026034c562800d02164d32291c65503c2255c4cb843d08720e6c2038aa1035227ca0bbc89d2d4249f206bc9ef1b12065491981e10caa035c4fe8bdf02f20ea421e8e43113a01dc4248c5903d227c406d8c6481af078432a852302ee25140bc83a90b6a18ec06b8929087a2e445ff889d2c5e46522dac63b1252617c03b8c5082ef19540f085230c7a48cc2f88b9f1eda137c2c5881502ee162c7b688151eda162c0f0865501ae10f4c2f889d00ee49f45fc89df17161db40d4842312fe16d240ac1e10caa0ea45df89a70f4e2e52291c815128a05e4499986102f20e8c31d863d0be210f406b87451252390c44d889d0b5e2e4403688c51092264437b81e92b4204dc29149458c7624a45e849338c761d1449485e518a120565cf84df074620540bbc179135226940bb8bce902b0e8c909876d2e9d06565058d89144a29444a2863d2466162c0f085f10caa24cc52489470e3a205451681a9182a290c9bd964321e2065260ac3a90aae563a40aca0b144a24cc524817910292f4e302938c9267289450589450c7a48cc2c581e10be219547b6899713e2290c4998a2d172b06a44fac42313e725fc2c349f18be215d423291f70efe1ec4a5b89bc93df31bc56495c713e22f64a218ac9149a180ec30863b13de27cc2f8892901ae10f462f81771c862e5444d889d114218fc62a806d0dee2314424883112264d5c2ba84cb11d607a4633847d0c064d3a4f8cac9149a46d460395c70c7627c44f789f513e607842f88655125210f462f817711362274450863f18aa2314bcb883112264b1c2ba8bb507de103c0a08c6721ae5b441048207276643ac6a392d28b2f17ac2cb419583c219540ca492f877e01bc497984d242a293443e8c6d184207641f44b77a7a60fa45bb88ef0c0a116c8d4968f0fa52dde06d93d307d223bc30188bd21692b1e205965893db37d43db492f877e01bc4979215309906563d38194937f22344dec58b1eda190c4ddd0f12fd526e60889270932f1e9490490f1268926462c584cf106e18924bfd2470f9243c490496cc928711b42d4492f949a21f406d863918da293421888092d6637b2494c0db27765662469c61123f116d63d385eb0b1646542c343bf8862234c1df87f328be08842da8929125e0ffc4bf874b1f2a250c4c6d7812cdd25fe110945f0e9656947ca49438e86307a497c3bf1b1216d2494c22118ba18f4b29945f0fe617c432a81e1310a36244a3892f128625f44948acc92fb088439e8155300124a63a589291589251e2c596992259250e4a18c5912662f7a4a1c3a30c7a162c32a92130f1a44b49704933881e1794939492f8e96302c60189298e3a1d0c7db48158c725a9a2dac06f11a60efca2f87f318be31bc633871d0a8a16d4564895d03022e5460392a51142244ca3b875a8b6b0efc03788d318be517c63385450fe631bc31c8815184207645619475125a51dc2da4815a8be319c110969328ee57ac40a8540877f01bcc268929242a496c2188ac9125e0efc610492f959221f44978bd3180d24be5648e9910f924a690a8c6c91f749dc93748e58a6e04aa46ed3010b5111ae23585a891b71c74b8048d3930a01bcc2684df242a21f2467c5772e55230e6118c71125e2f7245ad1f70df12216888873690fb061463641138c6a044a412c45b104921e62e2820e90775dcc336482d8ab22b1a412c4cf0a21205e19791d3072257b422082b5111a549a138c2b505661a5401587ab04e1203612b836a8aab1554946480587860f241ca47c18bf260d43bec22d23951d663a083988c630fbc31846fd859638ea34dc60b0c321462348c61d042d0d86604826917310c1e2ac807929890456968837a80df01bc3f98114832b55cc927413f8246611a08ac115027e06542fc863506c2176c85c88f9114a0c1c3d381a10d22060cb9888f713c64f945a0876d080e465480387b7244e0e62348c6350bb62d2420993e4860f0c1c9f2436197ba2da40e984132cf244720cac13f022a01bc0ca863506c2176c85c93e511de23e4205840f1092438c4528bc117ca1df40c18c7f11ee07a494f8a310eda034406c80db08b646545d593db18350d865ee8c2303b24a6c88e4195822a067409f85f900de065485c88f910660d84927921f020a1a440c181cb1c222892348c7a7249e067421183990bf223dc3b691370f6d0d8685c88f91066176c31a83610d362efc5168183101223dc34895610eb11a6e61d90b886c3612420393e4832b2f740c18361032a30221b0c9fb13f207840ce84310f4e108c927921f07320414527979d2c6e318a0cac1830c6a0e6c20789971136227443c8849110a438c0f48195149e036c06c8c63176e0fcca1f876d0b36167437e83610bba2dda0cac95d308e2e64082812304d2607c634413f827e065434d90b911f222948f0964d16a51a6e0ca813f00de578c85c88f9114a10e4183c413081e2d3a0cac13f217223e445291e10f8204540ce88ef1092176c03785f90c6a496c5188567261e2eac9f283f9217223e445291e11462159c4e289c911e6244c419878b0862103c34d87a70f061edc37081950eba306c18390c68f830454037925b24f204fc85c88f91066176c3c58635315e44349f287598862101c2078151145a1f045ff46918862101c2078151175228b408285670d21192e3d397fc827f) (q (ReplayFast.packedGroup 6 0x6ee0068c4b17e600340bc8193073e18f431d85f10a4628ec110920f2f4230e4618871d0bca06ec5e992508a4700340bc8193073e18ec4948c39173e30c42f28ce324a220f43028522867b1ea419e92ca80cb01943fa80650fe6308238cc00d2875019603288b9159625f4610444983421124bff8d7906422e341ae87189843003462448b991721fe400681d716b930560068b5c91731fe4603406580ca22e4565897da2ce2da245cc7fb00cb01943fc800d180e2d741ff8427001a22e4308862103ba55ac2138bcd17e6304c20a91ce80cb1fe40068b5d001a301c0328c4b179a17cc10e920f28be6004082800d12fa310461c8c4728f61dbc4634065801a2f3495a821d033a60040f085f30ca200346258a3b0c7624a461c92c72caa30c43a58065285a311a603c00d15611eae3d58d188c630cbc3184be38256048c7dd433186624c425ecc0ff0c863c225dad1a710cd2c360088b0c972b47f45d14b879536117454e4b678e3e49144304b0d89ae4f0a564d45707c92b0e269837126dd2ad603b807915052a3e228987a94e7154c55a4a4daa9e52724fec647252527ce07a93e088c31a7423049ef82aa5202407c34f101d27b60198dcc8077139c01d47c78f8e4fc20a3c1471ae5277e0a68f56937b18d48cf49b7806a45624dac5b1161926a62f68a9e85ab012c16a40d5805e03522c9c5933085269634297f4931b18dc9e349598af226d24aac5d1244925161f59786901f0a14407449984761262499c06d1f8124be329965c90c318ec6c848218ca24b1cb2a8b8690270854645812c8ffb043cb1144ef8e4613ba3c2c7c70f091bee801906b060a3b02365c1e509ae48a22a6c54d032649fc91a454d80ee15340a246c1866a4c42277c63b01c213bcb384673aaea12248b1452d8af218f42c584d32aea58840f192a12d0e458a291c63b07ab46a488f43718ca61eacb6641e98a5a17620cbc6e70b7505ae44b83e080df1044b3a400d8d96003403781e9032e204c3c48fc30efe0f5431e83712c922944112980b02d61bec5cd87b115190dc63b681a107aa1e9c2f884310c761b0421583990ffa148c33983708d831e3421886c103020c72360c63d0b1617c4960963d23421b023fec63d0b1619449488521170d065e0cb806f0d9600340f483d50fe6074c56684131b5d0efe8c680aa832f0034365806f03d20f540e9863b10261db43c8886126e22a544ac895508265924bf7817302fe5a0421c933d032e02dc44e87fd235220841df4861a4fa0f1a409c06f24261b2a360c17123110f563d386c1034243fc32895532e963f0c31e858b0be210c4909878d275a490c0e58225234246342569189015a05c4335842b2de60e64403826f170e05bc99d893b2dd905c62f887a70ca206840e5918d2aa65d2c0b89163005625fc26b8b870c4a0e5c1ea83988e3318ec4db46c18d823624909876d0e3229d40bc8b488e3349f444e8a7509422d22251c18b037107a6365806f001a07a4251975b0e3259245164745a2c626f238cd75b03a61484b308c0289472d3c25186c18fe62daa290c2252c39128e31e978924261db45a4839b0946148450d44a38c7618f4494843d10c22d8444d889d113e181430088c5109246a449381ef0fa2034438b93ad173e116c2518b5e8a4353a41128b611ef61c748778f8489471024ba48b628813159423f934d0a4204dc3a884a283d31b2c38c88130fe607a4605928b17bd07a60f481d3177e1b0420441e983d2102238cc6cb0fe60034409806f169e2d2453a8b6b073605e431d843d0e8a22742f28849235249f45af92750eda47dc38c4815814a4832409c6cb1b1201ba38cd3b50fa905ae0d087a70be21944112980b25ca05ac3a0406f80de1b2c38c800d10262d9cb2481811499204e5b384132eb2063c5644719801a01bc5b3975b180d1b2ec26800d00de485436546d1896e1b42365cc6d17c62d9a360c3a930c623aa301ca4d07d206122dac5f90f2261648ef81c7279a27b22bfc12b0ca647ba219c18f0752480a204ca9525162a821e3c4132cbd0efeac991e487274b1454788490b6638b21c1c179258907a61d18e08801b24bc3f9892f2fce01bc1df892f001a0f1c2bf838314a21e9c0d490ff08623094566840b07260ffc5ef8179075210cc8308f7b113a227c1048849107e3b040f48137036d0e4e2f887912ada476422d86e1095610e462c889f00ee17942b29388870729446128acd181607641d18193081210cc44d889d113e221c424883f07064a7491a8bdf18ca0e4c62c457f925e0f1c03783bf001a148c4c684310c762aa44948c1b30b20ffc3658bc08a47263451843c780de31bc03783bf149a24bc1e38ac917b2510c1d48602878f01bc1df8a4d125e00341e3863b184207645618e3323c25b4cb408c5f113a034431f856b14e50f1e5649477149a319c610855302222b0c8f0967d209a22845da824d106250ca0cac6e11a1105de7ca92011f250196c0a812b0e7a18f42c585f10afe3db44cb806521fd042ebd590ca81af121c87e400dafce0032032cb8700ca14c491b83c71e923d74069c2f91f2900364f781951b12035c566863b152a255c4aa89590c7a48cc2c581e10be219544948ac11eda27c455d85650a46226c44e8177118a21248d4899102e605fc909876d0efe1f443e989bd0e361c6430287b90f76) (ReplayFast.packedGroup 6 0x28640888b5694e7063c9f149a98e862cba4d2d4752882478a4c8c9911c7e1c8459249918e3e2b9a4bec71322ad237646e96bb18c1237638f871d1761204633e868b0e6d18e638887ca8927003431c863b186d0dfe22d806d074a0dfc5c28811241a124c618487180ee1794493883f12f9209641083968c0f16244de88250c0d14b60c981bf0372338c5c2806d25ba30c20b8d3ad0bce18f48a8406580ca14b206fc03f1f250196006817100ca20dc0dd817911ba1fcc90a82c30fea310c06f87e11e464c0490e8f0f29763c6c78f8da709364b7461640df826a05e406f815b1dd5037e161975d10e237dc06f80e12602487478791431e363c7c6d38f03093620d402a828929d923760328179037620dc0d687f30fea2372475ce6b1faa0b1481346fd9f261bf479a41bb80ca05c40dd8bdd11d601940bc88372c0d23ae032817103761fea46ec22f1dd506ee3fc81bb112f00345e641bb8ff2225c3fc81bb001a312c5ae871f03a623ac428893911b35a843e84897801a311c2918c4a90e33bf479082cb1c5d20de226817118420b0c3f984048fdf42cc0e347a9a98623723b7c21f235d03f62f6930118f603f22cec71f0e422afa231c71f0e4230da0f8cfeb1cfe0b1481c406582e2003403281f1159631243fa800d189217e45ee81d302e231c431d87a9106e16c40c1877308c6293cb918937109e23649e0859d0fde318c22d8c57014615dc438446383a6118c3b785b310aa4de241bcc71001a31240b882c3106e225c39d899102e2318c39180e10bf22f741618e7d134a4c04a0b85a8934b318c391800d18923fa4121831317312646006844d1891225e1618b9f1eda26a41328896918749040cd819f2541225e638871f18ae2f74161844d06262e6412186e71fd25f247f348378f5231c40068c4917ba05c452780d910c2213443b871f16ce0b441ad97608f5331c40068c4917ba05c41118a4f10c2214449c8d1518c61ea4b9185b08f5331c40b8800d1892088c5278861109a20c406c8b670eda47dc62b856528f107c63fc800d15621fcc41b800d179a074c1618c4b080a18ec3d48c47030607c442889392e451ea60068c4b106e0b0c31e87a90e7a1c7c44b8a3b29d24a4439d8ea71cf9225e31d800d12523e4c71d8507187120de00680d901c228eca748c388f5317cc32881d3058600341128a3b01b22184426885110ee24e438f96652ce60b441ad87b917b239aa296cbdd001a1fe45e6417182e200345d687f9176d142e6cd934282e314b40b887f917b905c629687f90fea31c43d481710a5a1fe428581f52a5a1144461452d82e21ea40068c49089200345e681d311d6211c09893430a46311c42889390c7a34840868c41147614b43e8876d1ad514b638b871d187203d4ba444498fe6312a0b8c171176e1ea40b8852d106e225c565899118462f740fa952d0892471244bc8370a5a05c43d4889713231fd4638489798122f744498c22906f14b40b88897106d1d164d48744912f2b2c3fa83ed083a06843d383990bf20c3444b858b134a496244bc30d2a4a1d0241bc17117ba14b40b88c0907da20dc1868b98906f0e742288f7a8a5b30840b8c7f30f521fe40b844098dc229ca0b8c00d179a05c420443c59eda15e431e858b0be2194429684d30c4643c4289897f090e11c4adb4181878a0f2c1ca4171801a2ac40068c4b0c76060451d892902e230e46098837188e5bf4bbf41718c7600344948c390c7e20dc623858b13523db45cf8170906f074c00684630ede45042d98b8c881300345d68837001a312c31d8bf31562264451d94e918721c745e984092c36304c3ea8417112e48b25e9cc4b29d230e438e822520d257bcbd194e918721c74834830f18622e148ee86e720cd26460068c4b17e62ac409a889318261024ac685650aa630c4620976b063920de1ff800d175a2644204c00d18962ac45f9839d170a10241878a3a881300341ce8b850836003431d8929187206644ec89d70be2074c97588550ede311c4d4883727aa458c2044b818c7e0ba41739748932300346258ab117e62e044c88a3b044a106c7be49918332106c4c84b8d90aa30c40fb9403020a435c6204991801a18ec4948c3927ee567442a85650ede30c45cf8c46881318ec00689d913ae17c432881d312524fdc61c885510ae216431f884923521dbc49388cb03de311c2c5955513e22644909957508b630c43b68c4108121f425c0c1f508591ea63d487f5001a1ea43f98c48959301dc03a8b8093f328ec03a8b849173080c86847a98f521fe445c8bdc93eb43c456449bf82f65c142d848b98f521fe463880650f521fe445c8b6891870fb408183ab1ef522e65db88b90622293a45cc63b02f224a463185230b6222e461188c3257a2e7c3b6884b18ae16ac493883f0bca01dc2b2845b12fb4d6467148b98a4616c43218f6d0bd6162c4fd89f90caa0fb420f81e1132e22e460481a907320cf42c589be917305e41cf8f10907b1c7452447a980ca1fec0068b5d001a2f340ddc00d189606ec62385238bbe46920ddc00d189606ec2f8800d0a4628eca2f8221241e62146208c391826586c2a287431975148e3d381a921fe11f431d800d13b2275c0bc892918722e7c61885e500ee15942918c13249a2774425876d124e6174ab645239eda1e9c0d4863d0b1617c432881e113e9))) (q (ReplayFast.packedGroup 6 0x22748a891a9165e1f543e984d30e2e1db43b9851117f61edc59a97dd08de519c4dd4ccb801a2b6450b843114d2089c1d492c72caa2c746658b2e98e710c48a487cd086a0ffc1e3800d15ea285c4bf8b01073607842f8843d113e20fc639958914d131ce1cd800d12f225dc328942b03262cd491a89f1163925fe0f0800d12f225dc31f85f10ca24adc0d4924f14d204141d4843d113a22848718831270a2cd42c58f6d13e225fc58e96dd165d10d61e38435229130762ff9206886b10d41f798ae886b003450b8b05086a56b456c4435801a10c43e68401142e0034aca8a690c7e00342188bb10872226c45088c51062244c5c08b2f028204442ba96dd16390f1e8a487cd001a10c41e38c1d07fe3a5457a8ad9164e31cc53491cf2d562c041cd84348a4346a48b7918c886b1c7400684352b56226c3b988c5166a58642908b2ea39f08949724e95801a517c11091af15ea2c9c59789a916021c742a2839b081e3a5260ec00d183a2b648c18a69234f08940e35183801a2c9c639c18f0c6e104c639860510b530763e6800d2b2a517c5938a690e3a269458083a3183a0fbc39d89a90e96420260ec00d08622c1457b9475127226c64528434934b517c0068b2f0a8a1c74c428b0513523074a3a43c78be2452400683c7234e2b645938a690c6e1c749608b012d565d9c9038438878f0f1c8a487cd001a10c40d689b1044e2b645938a170e3a269458283ef15d21cec07f982e93630f1c8a4800d164e285c38e855f234a2c048cf91a923064554ac98b350b2a26c28d2c00d236a2d9458243c7a2920f1c8d291a7801a565453451a5a29200348ac91a7231a24e445291a4a34f45248ac800d230622748d2c4a115e9467e44e8e96878f00341e39159231a24e4452964d15b14636006959315ea1dcc59a43c7801a456456c83c7230700348b7855f142d45be38e916ea2eb003421881ad044e45648c5818f22ee0ea48ba9183166945d639e853f22e9462e0068ad8a2eb1c748bb83a922e945f60068a16a2ef003457a5175887a22748b7d157275945660068b26a2af116c8aac8bd23524bc28a9c89317fd45462a99316a2931fcc86fc00d167521463908e8a8c0f05ec31d81d303da212c42888d51272437c3034de39096214446a86069b0358acbbf4b719b022dc46f14dd585fe0c146ea5141a22238ac09e8ed8a23f127468889eca22304ec09b8e8c9c3f4444731813b1c3d444609b813d1d7142160c785e3267d314e2838c529b9b421484c82fd206531366e68c4ca06b431481a508d8e120b7435b952e93a33adc1628ea892df27446c14461806a1182472c8e512dd37960b68340989b42546ff849b211920a6626882893a337941628dca91cb00344e841a3834657e222cc45708b22392886c709221a239a295c0192605137629584dca21b1f147e550f98002455464f5035a99e432407f4fe79fce39ec1629034a1df2af471d50c7852e1ac41fec3fd2a05400e8018db887fb1b54657806907f942f62809090999f003c66750b585860af2859c5d72dad0b6e06082db286942a603b8db8a14f0b8ca025087a066533473c506185c650d2826c48f0b0940be0a98f92a023059c7c9500d82b63e4a801ce3b026e3a727f8c05b23153f5616180f89f83017c68a4cb180aa32c27dace571cd60a146c14f579b7238ec09e8f8e9c5b502c3a5891f26ba38b278fc25f04ba19eca2c4f1b8bd617d441c4f118c1e454a785c60f27013c2630893ca9e0713e48ba43fd80ce0ff2776c5832b8a1612762c6b122913b0e6f28e030592360a753cec31a6d390e96b80b100b6017c2fa86f10976144430c861309aa56c271fc159008656e2385c70b0e8d1c36367874b0e8e4ecc3869353229138b636c85369c2b0bdc81b4c4f8aca313a3efce150fbe400a70ace1505024b3c7ea4e159b9609fc6f74e1189a653ca704c4450eed31460078c509bfb018c8a34dcd9c12423c24e8dfc9b4f37346d34e09892a125c7004d919b22426a6e6cdcd1d5e0bd475b4dcd86020bec7ff4daf9b5e3f441a78efc9b5f0d341ac8f0a9b4f3b1480682f7205d35066a090969ae735cc7f38dcb05223f526b9cd7305160a347004d73a0ce0a3c6f746759ae619d26cdcecd1c420b2c7544d1384e609d400c8d129b233f9c16390349ae735cc14182891b9502ce05994989ae73f9c7008281202135ae2c590a89abf425c7f282cb1cf1350681982c71fc9039605b813701c9349e0e281c30bb1348638790f92b7a0b0268cc019002202ba15dc2c30575345632a987499df4cc410b4cbf87ba1da41a44ae389ce2aaa25fc4bf15c532ee024804d0a3132c60178080992302b405885f9301931ee6af8d4b0b2a32fa4efd08913be3e4a637c48f08ed31b609a812898cf1c0c16c88e71f961f149d9873698c31c3c62a4c5d98ba51bca774c5d807245ba4c5c29900b2451cb68898a98ab0b5ca134c5382be0bac07f4a3d8ace28f2628c67904ed30ee35b82e52ac928f62ad8a3c986f05942c240e58d32139c0724a3d8ac228f25ecc6b52721038e05b813701c52f4e1be92ec8a5f14bc87c431f85860c7a581c11116152bde57b8b03082a2be25d8cb11171b102c5824af78816103c57b47118e225e42414d4e318a6155c62d4119905204625b3c557148d2b9e3a18c68957f541c6114a199432043408b8a369433) (q (ReplayFast.packedGroup 6 0x65e22481718f9a17cc3fc806f03f2028405194e9044a05c49a5819707de1cec8988365001a2cd458e8991164e2b94580845d074241ca1b2cbad188e2e1461c8c310e3e11742ab86e722aa243cb014197844a53a41b2800d160a2c745938ae50aae065a1b2c7cd188e2e1461c8c3108ba1c743738fa10b6e3e8a0b8c22529d205c20fcc7f90ce25f9c0fc81a106c907e61e385f32fce1fe4037806d03f219ac332840916222fcc5ae8a3b1826311c45f8589086a30e20fcc1f9081300349db8b0515b22c040ed976483f32d2c5888bf316ba28ec6098c470332074c45f8589187207e431f9655086a2164620853f1062043c0a143c78c7a5e221b2c3650ff210aa1b2c7a70c960d9450f437f96b2003456942e9945e003450641718be618f46ec8170822717cc9ef406f80de0f1c3f98112832b4a8428a4113832a0ba411086650cd219ac3a787f9081201bc32b80650c0e0fbc5d6837f189601bc5ae806f08c6074c61c80e109de59c4623898d0bbe05ec08988fd0a8a30c422d963518810dfe6258b5d0c76195c03283ef1e2e19440d2cddd13ae063c0e9864f0b12177c0bd83b303da101c4258849107e23540dc89bd08b60dfc5f987a7065e46cc22081a503564a8428985150c4236da303c65700ca1fe40ca82e904421994335874f00de181c2498b5d104a312c037961b0c6920960e98937109e07b4410c17b1bb9181e6258b5d2c36193c3038c131b02311a174c74f0ff20654204806f0cae1fcc2f88065241e0ba41f78bad0e76118caf047d78e963e9c7db42e9832a1fe43a787f308021fcc0378c4b0be2483c0378c390e3a0ba4af2474f832a1fe40378de3044a2ac231ac7d50e3a30e22dbd5ef23b90c6e0e9874f03ee101ca0d419598521fe40378a3b0ff2195c03286710ff201bc60987f906361fcc20088211592195c032840900de312c31d961b125230e431f81950cd63774178c1d90fae0bc43b685b71be227e403b84cfa32a30c20cacc4b0c7624a461c863f0f4e06a432b80650be260cc9639655104a14fc618819518810bc62c4863502f6210c0f682f1108e212c47088d5099e50644de48258eda0d944ee8825036631e2564d59500de2ac2410c06f18e6195c0328d8900de304c62381d90c6a177c0bd87d703da1db4425883f11aa26f422d852d17e50c6e03787f916222b2403787f9162220843fc806f14761fe4037831b16b922de3a58dc28a9b1b9c45b8ebe86370c6c3fc806f0a9a0fbc5d6939310c13ce645f8c392caa31022a6c31b0ff206b4113806f117e30e49638c130a9a37ce0c78ddd1be3177c0bd8a7d25790c6e41087f900de28ec3fc8de3044e1994334866b00de5e2431d892906360fbc5ae8c471872304c2c4843525822fca6f1c7f900de071c5584dbfaf9a3de41af8f309b6f3dac9a48884985301bc1e3440980de1fe458884091593195c41b48df80f236fa431c84b25791026037840908931fe422448218fe61fe40378c4a88131fe4204443583a6193c31d87bf273a215442491a911be07bc96487d48813378c21a806f081253a455889850af218fc214cb5d1592063c327860702f648c48f39274881317c46f184350c7e01bc20488213066595429f886318e628ec21483ef175a2d7462081d310c2043c42393a12ce510a62148b5d18262fcc20b8f7c90c74b945584195832a4762410c06f0cd620846398a3b10c60fbc5d68b5d17e621840cc884702625cb49fb486388522d746098bf3082e4e748378df110aa04f479c48218be231cc9608226881310d403781ad0812089c9638db71476153603b8c30881317c46f184350f9a01bc43192c72caa10245d68401147646d406c8bf318621534620440980de0fbc2048a3b258e304c4108ac9b0b2311a410c17b0c7607648b791e9032601dc5f34409947606a43d385f12caa4b1c3288db719aa01dc56488210bb230a412682a708fa1022431c31b0cd6378c21a806f1be628ec1f7866b00de304c5f9819322de311c4318b9f186145be0bd94a5246137ce1f7863b0f4e304c51d81d910c630c45cf8c4702f606448f4876d232627e26f1c06f1621218e2b280771be5210e6f19256886b10d403787f91872210c5888ab1117e469c51d4843987218dc38e8b1103a6210c1f78bad01c213bc4318c469087063cb0d87d5126e210c9188ddd9b12311a639d595156110d603787f9086a2c445ae87cd28be31cc1f7874b175a1cec38f8c410e8630e40708545215e057c7494c739b12238e61c8c1328be18ec0ec8c41188e162447144358ff201bc1ea83c6886728ec4948c3887ab30e431d892914750f1e3fc8b1080df45243e6800d08620f1c0378f1729d226145348ad9031e10d41ff840515ea0ea4bc18b35078a5aac21984370bfe18141ea889c878b0034a748a6915ea0ea407a898515b2063c4bb83c5165e5a6c6ee96fa886b0034a748a69130a2b640c78435183b0fbc574841308dd216e234986688df1c7c21c8c1d10b510d600693e3160901be1e391490f9a0034218843507fe25dc4bc8af5142e31cc56c846f16025aac037843903a217fc302889b113a04c48a891a92d522cbc3e981050eda1dccb278b3488df17c41e3800d086a2bd46398ccb15b2285c21891490f9a0ffc31f86510f4e068497281810cd606843d3800d15ea25e44bb841323e610e42ff86051136) (ReplayFast.packedGroup 6 0x312a1f5c84b12b60fd41f5844311fa25fc2d885db167630945b58c0b082e06644bd85670ac22944bd28c5892b7459c1fac44307ea2ee41f58b3b159a309431785210bc64f9c0ec969103da26fc632495782f62382221c06f309a01bc221897512b61fea494c957125125d61fa83ef1825110e2218975109625fe0d0844f239525d642583f512e64bfc49b91ed0c5a2094999865f0b62178c2ad9859158125ce574889f150d110e221884b07ea256e1f5895b125318b45828b531756074c38f84350e9e28c460d89291552088c9dc97a516fe5c9460c495b87ea0fac4abc62d160a2eac38f84351462496c55491ad11de21248d4946d0faa1f4460d894391c649d2494c1d3292e23bc4248c7730b20612221c443109514863b687912aae16c2235c9bf1725110e22183f50a4223f42d885db0c6611ac4128ae888d7076423548fd889e16d2235c82508d62d12290c52115b22c0467b8a688a431efc44f8a75150e148455048e38eda26fa221d16708852386bcc933288870fd4316844315d229a497f85e3126e2334293858923da2c9c50b8b2f0cb2134c8ff8b1c88870fd4221844f03b2227c543895712b610d4412874f141616c456092bf0bd62a7a44fc1d90c5a178c21991ad119a57044778bb30eda21244df81ec909701bc3fd4633960218cc5d44847a2e6297a421c71f0e9e1f448ce8184905740147df828b1bb518a6314871f2dd242e2412d19d25fd208631691348faf01ec2b086e724411e062c585eb0e811d3e38f80e10ab64dd2338d41529a6551a1dec1db0779193e3c8936a8c6b18140c243338f020cca319d5af2ea5181e0e98c888c0b076464445b78bd64bcc2d545898c5a4bfc2a7945c886b18ec21a45278c5a4fb497f4521ac725fe2285c5e912850ef620c83bc89df048c97785d5042911ae20b9412889317a423544359b7623bc42491a92bcd10cead791ac8853074c2854409a49e5cfa200c40114ae0e6c52c440187460ea457543d58f4e06841cb43bf965a003461f41f98e86149a0eac6e71b5906369be935e82e3017c87e410f80b6017c87f406f8fe606340ea810f0ff2437c03783ff2316261474a406f8ff20754006817100de07e4a2f8985077e0fbc4c8873b0e962cbc59389a90a8a059485743bf930a00345348b27160a2694a3a8af7160224e41d189b083f3043c8c581d4831b06343f987f907fe0754006810f02e201bc03683bf08020f544b9897515ae2854579924f0752041421e889f114220fc41881b7028605f42af8b3303f22c921eac06f0ff205c408781d507fe0efc200800d2316285c57a83a912fe10f41ea8b268803003459d800d231625e44bb8a1715ea2c04a15919f166a10d40fc8b2687ab10d444e418d8fe636241df81d5021e01bc036818d231646d40068b351602177c1d18193255210f20c6c1d5001a2cec3fc8171021e07542f8918b077e0034037806d12f225dc5828a17166a1efc31985df07aa46943d38b270c7e2ec421c9659113a227c3b691a9124e20fc8ec87d50dc2536c38b818d163a15d48c98e430a290f560068af7160210e41d1819325510f1637091d8877f05c40d281d583aa1122178c5450c761efc0ec8c0083ab1fe40ea8b1083f318f42f891a10b1607843288f6d13e2265c2958fc10155075632b8837021e1fe417883ef03aa2eb438f87cd16ba0884a2f89850e761f5a0eac7f905e2043c0ea91b516b9075617881f90ff218ec21987f9021e0fbc5d68b5d03c201bc03686511476275c5f980d90326276441081d5250218142b28409186227c462342f185e2043c3fc806f077e2d74471822102ca1cf21dfc7f9130a2d72178c1f9078a1fe41ea87f9182618fc3fc87cd0f4e17c4b0d840102e201bc3288a3b085219ac1788c470b1646845cf83be885328ec963965518825e347d3874b13410f160fc87f900de01b46098bf303b2064c2048ddc86cb177c0bd81b883f305c43fc8ab0821f043c8a481f909de063c087842906ca00343fc806f00da1f342028af5270e2cd48c1800d15ea0ea40c78f17078a2e7cb558b1d086e1794954442986ca043c0b881a508524522277c3650ff21fcc1ff442982e2043c00681f522ea17c46658af486cb07e41b29149021d0d960c7810f001a3074087800d14e62c120fcc10f001a05c453441a5801a29a2087c7f30ff207e43fc8b1106ca1fe41f78bad02e201bc03685f1021e28ec0d28c4b03a62ac461c818f09de102462341a58ff2069462544098bbe31dc0bd8a7c834b1fe42f885790c7e3c5c1f781f50ca218ec55881a50851043e5d681f5026a0364113810f0e76118cba8410f83ea04d41138bad01b24b1cb2a852b29fe446c70d810f1e7230fa1b2c7f916221fe41ff817100de01b46258ab11be6304a0b8c7f302e20d9403784090142028c0068b3b29d200345938ae5163a1c742ab86e70a42587a204c1710ff20ffc1b28409001a162486f8a17001a2bd456c8b27043a4ad48d78435080e2c0444e97468b13003450b800d1676593444e800d164e10d62af852088130d940068435043a2b641b2800d142e01bc3fc8171080a0d940368b810812003459744098aa6102221ac36500de253c8c5800d00da285c2f9863f0cda14fcb2a800d165e102608781431056104c8a8436582e21fe40fccb11032f195c0324171832e00340b887f31675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c5c2806d277e4b7461c933718610f1657580ff001a48541e28c12899f1abc36843c580e62bfc07f91ad11e6244c478883f124e23bc871884903b21e2c0c2800d188e0dec0bd81eb137a034422d93bf1872156c27383c5266e133c5c243c58fae0f146184b2d801a311a31ac00d18250f163af85f5078901ce31a8aeb242a46d459680ff180e46b4479891311e220fc47790e30bc61e2c0068bf3188e064c0bd89bd0372116c03692dd1862158499b849b0ebe01cc61c4b2d81fe00345c28aff235a23c441f8aeb242a03fc0068b2d03260e949188c46965b003407f863515d649e45f94aff81fe301a31ac0ff001a2eb46038aeb0c6a304a575c0ff25e9157685894c70ab9124689184908aa304442a8986a8abb1574a624a8f882a2a3a56bc06f2b2d2b56037959095a701bcac64ac9830a552222cc459293d2b1622c94a0956b06149854401801a1002553c135189d262ea8d898a906f061441b40e3805e038a541c1ab2d6d20360c2880c94fb0614b0048cf8bea233a539cfc7199d0dfe2d8837e94af0a6471f4a2fa4ba52aa50fc185249128760c291d2942b0614c014a0d830a358a1b7c18506dd0dce0c2837286db06141b64405830a10121fdc18507f50ffe0c283fe93f314345ec4005830a00124f8c185300927760c295b2902f061469d4271847a09c21f7c3ef102d265e2e489968d97008c365467388ae19ca4dfc34b1edd13ee01084fa933f06147a648c1830a35921b5c18506d51f262ff88c0839f1f240e749898b9e43aa2c9c4df0b2525d6037959e9287159468445318b9a14c2302d1872751117e1a5845e8947015469c43f78f8e24543db42978ad24b6207fc7f501fd05160c2817b06e61e442d840ff828a03fc5dc829707ee302c186860487ef0c445dc42978caa10840d483110f4e0e645668a51061a159c8d688f9106623c441f892717361e0403a89890b62223ca628c6b06f61f5c0828c6521ae316207fc3f7028a18bc0c28297128646b450688f1107e25d420f89dd0946064c728899f01fe338c1868baf2326114490c40ff8ace46b44798913141a06144df8373049a5be439d80ff01b637b438e968d1d09128e5d484a300ea0c345bd44a38ace107c8d688f9106623c441f85e3111e531408284a317fd2776510830d145a107c0d38a1d04d20e942288f4689474d844df84a292eb2834317818512ea277472889f1175658045bf49f1a35a23bc8d48a0d0bc625cc4709475137e0c345c849dda35a23bc8d485e317ca2384a3a89bf17fd25d68d688ef2352178c51888e128ea25d24a1c14507ee0a5c4a18a0b150e0c346dd88f91066159c550841f1506069c13489dd0e7e1d0c56289f1020a1144a4849f1ad6a050c5608ab52e05277620f845129223d3cc158f54834f548413981a726c1267e20f845113b9250e5548aa1082a111c5474297a36a250c4cf830d0caa10840d491b50f4e0e6414b91ad11f220cc478883f124e1e042d8837b14622dfc2b380750fae223ca6289891832041460d90d7183d0a5e50687a7030a255c2d8864f0f020a5c1b9499f92e62eaa4a1ca8708a210840d487a7073219540c291c7042a0c34081861d2f1610ce89b85f5016235b21fbc14507ee0c44189899f17510fde10f818508425364a6b96d503520c443d38313001e05543a5839904ee32bcb459806828b0fdc21989f1083e250c56685e3235a23e44198a5101b2159c4fc8145020a01dc9b085d7141a464c62c4a0d8eda1e441bd85b092871c7c21a8a0d235a23bc42491a928da5fe43e889431491283621a8a0a886728342198a511e8a3092219c433086a28c2506ca0b1e8a10d455349f98c5e03642b3905093e30fdc428c2c3063118163178acd14a239445cd43f786260fdc10f81850c0a214420f89dd893226c67bd8a8f06fa3d22428c18510a206145548f7b088e0e949ff8a8e90a310546918acd17360e947bd460597c6087c161818507f22f9490b9485177a486420f81e10b8a069cb4e9491257e055430291470e762ffc070855b10a118160c2969d25422a7c2d88aa1235a0dec477876d21c61edc4de845b0a2a5dec8f843f9954210cc60543f7843e0b0c0c291af08425364a6b96d50352278400791470f4e0e6489e83ebad1662620c2c3eb00de061459c43eb80de0fac1fb818518410fc62ed85e314c506161f58185001a0fc45c68439242a228c8f690b9166906161f583f7030a2c42174c03f1f3506164d8862f07d60fdc1fc8bad07e206143028b511eb60ba2302c3eb07ee06141fc8bad1e8a28ea0c2c18507d60fdc1f88c12830b0fac1fb83f9175a0764302925d030a30e4623855b1ee1061630283eb07ee277492e84df030a26c485c88ed16ba503c5f949dd8bf247140b092c08c6b46b486c863493630fac4d8925d07e20fdc4ee8c0f0bb6067431783f9175a496c17480d90ace196c47c8833307a05124eec9dd03b226c41f5925d0c5e0fdc1fc8bad0c0642e4477884924560fac1fb8a3a93bb496c4d84635ad22485431a49b187d60fdc1f88c130c0b0fac1fb8ab1235a23bc4248605242a311a4d2d8590b6125c64b8800d13a526865f7800d15fd263660a8ad892ff0034582497b833a52cc0e34975937e29224abc5db12ad0fae03783eb12b7113462488fd80de23d60068b3888872d6c0068ad4882f184447a43f5a1be) (ReplayFast.packedGroup 6 0x4fe2d885db00e6263c5b58993005623345b084d725420cf45b193c52b7a15b409f96ec867b176c2c48311168904fe9e18311297a5542085c7f50b6204fc61285b1027e042c1888928827f042c039813f217223b40988b6b28022b3209fc7bf0c520c444b9410b946229444ab8a0a80e701cc90a852280e718d4085837b0c5e003462385230bb6159c3e2865b11de21240398bcd03061f549898bad0eda0fcca1c9269187101ce08585670c5e176c32d88f9106604fc085837b001a275c291878b00e618d40c287c50ace27640f0819d067a31043c18c39298a01b4874433d86f600342a889b9175a50e461c413f86f60034291878b00e618d408585670c5e176c32d88f3122623e441988ed118a078461896cb18820cf4301813e867b0034618878b0dce2e1481f8802827f1f142b381350cae51543ae87170e7e4ef449792e8821701cc2fc819d02160dec0068635147604fcc238219243e2574620833d17e62e14134854f0e963e9c0aa901c8c6b042c1bd86348fab060ca6a47d383064cda3d1c6870d1a1d1caa747838902191c2b490d7248e049c09285910056027442d413f982604fc51d47618c5e2dda301c19d020a38348cc43318f22477cc2c8ba306e50a8e4778dba82171d841bd810b0a4648540ec800d179a1b44301410b8ec2148c198810b05450a5e11f823906d9042e3c580730bf20edc0ce865523320dbcb7284b10caa01cc0ce85f9076e1e2c1b796e501fe27741bd842724ba1edc3d183490052042c0ec862f001a180c85c88ef109228ec0f7922b07d203445d68c39218a191c14b44b18f5e4b32198c2a300e60dec32a86570a4617e43c591d90de25d2caa986eb255a1e0c0c292c106e60dbc33784b119be0e24862860b24d90a8e03983b706f6067432a800d14660a8c291878b147652fc5d68373049a17e48cc837306de0114056801b0692163c3d1980c854701cc2fc865706f61f4c3fd878b23b20cc496082a306e50cc6039878b001a0dec51986570bf247641988fc32e961e9c32a955325820dcc337973320b60114762820900563244776805f0c32330c6b88d690a6e35d42ca94768fa7253c03947b9805645c4b0747818cb2158437396a48ec3496c039452d843235ea291c37b25e913ae10d819d042a4fcca5a437ba2ce01ca19ec6552a425dd4afd40ff8f4a4b7a039c52d00e6148c0bc85e301fe003419e91ad195623bc4788849107e50a45138be10ace53545d6837b0ec22fc43e283f30f12537ca1c845b09d62fa23b0c5e3235a23c441f942902f200344a488bf0eda2fa42d591f708b61e045f3437b801a0cf40398523235a23bc424865701fe05e429685e311e220fca148a2729aa2eb46558be1045e2fb41bd87fb0eda0fccbeb452d8cae03fc19e822f235e14b4291c00d067a2ac2039c073067a225a1e2d0cb068d0cf63fa83c5235a23c441f88ef109201cc19e852317be05e4a6a89db17720c345cd4523867a03fc528433d8f720f148d688f1107e23bc42485e30faa1d840bc94291292148ca6a8db50eda16c4b8289e717fe279419e8bb28ec301cc3ea87b9086a2e9403989a713560f148d688f1107e1f4c2d8833d177e1d841868b6e8fa7159c8d688f9106623c441f88ef21c6178c0bd837b137a1db422d87d3177e064c3b081b919c62dbc03692dd179d1f4e92787a7020a48e40a18bcf00ea464c5b747818ac621c219ec3ed0bd6162c20f81e10caa06a43d38399067a1e0444687d28fab0f148d688ef2352212407f80730c5e28940bc89490a4649d43ea876d0b625c1441e47d3914e27d23dcc3c50fa632ac3dc8c251292148c45f876d0b625c1460d47d38f720f1403991ad11de46a42f18bc117be46ec470930511c62f423dcc3c501fe01cc5128cab146118062c59102878b1fd456683c5115e592c2d88dbb11de46a447688c5117e162c3eb81e10c5e2b0432197050eda1f4c30087b9182e5b7a53bc78107311f5e55487f50fae17ac0ec88af07d22b043218acd173e2aec2f093552b8122be07f8a0a8faf16c455483c50da3060c31791a323d50f160398a9481ff0f142f180ff00e646b4478883f0da200345e6942917e51b46368924f02a646ba368c3c501fe14b6039800d179a32ac60943c5801a2ac407fc7f5043e01cc1e285e3235a23c441f80ff03c2107c3b78bbd04261d2c082852d28522f543a1854f02aa3eb2296d1ad11de212447688c5177e302ca478c0281ff0f1403980ff00e614b48d688f1107e178ca1488ef23522f045ef895728ea4c142d8985117a114b68d688ef109201cc3178bbf249a2f921e2c311043e01cc07f83c503c2107ca428213023611341fc43c58a5a16c42f5858b00e603fc10f83cd078a0c4c32a95fb1e9226fc1348a768a5b01cc10f852d177a1d2c2cc8a951dea521cad2452d80e6087c1e685991dd50fe67729338878b2a141fc8a9681ff087c2108313115d01ce1e28aeb15fe01cc07f86d124f2003490a878b167a1f5c623800d0a5a28ea3ebc00d144e2fb45f4817b1b691b461e2807315d62bfc07f92150da249e40068bf28a5b46b4478883f11de438c2f1800d06f605ec4de876d08b614b2368c00d188e05ec933830f17090f1603980ff15d60f1457f8635242a1e2c0c281d9235a23c441f88ef21c621242f1800d165a2fcc0bd81eb137a064c93381b901a2)) (q (ReplayFast.packedGroup 6 0x1e440c285eb1f86193c08385e311c216a46fa84511dde3dea083c07327ae29c207ec6d1184a117c36882a301fa10bc3b98b9f0bd6074c31789c7138630645f285671b76347c2f0819911de23c499f8931109246a44938109020e307c96281ef0c0205fc0b9813711a638c43b6845b10421f4425387bb0f7a1c6c37147738ee6068421785eb054603f40e9862f0ace3cba3b9c2a303a6117c27686d11551117e368845f17811d76798834f1e651b461518d1d01f90a8e0398b5300e62dac07e842f054646a4c2893048b6f178c0c78db088bf616421740fd885e01cc31780fd08be16dc3ae8a31173e306436885e10ac2214c5f2475d8c5e01cc21780fd08be16dc3ae8a51173e31643688659281a302a3aec42f173e1d74368877314851d765cf97050eda3a7cae085e117f11b46368842e8b6f190c5a98b6b143603d41118b9f16be178432c856111d223bc47887172352249cb3691d116c61db423f85ab0b6e116c99193a688bf03f43ae845f062228c222fc45f2d8e2b3222fc42f173e117c55d87738bc26144ae0475d80e62d4c5b5845f14e91b4611192428b3717ac8fc445f8bc6238447195c0877b11948fb88cf0aee1dfc13340fd885e3db432183cd0b36074c1de8c25138a27245188bab0e3e24a45e084ed155203f411188c31f265c7c87743bd885e166c1e685eb077a28845dc985912e62e94111889308be5d5c5d443bd885e166c1e698590da20ef45288bdf04460c4c22f43bda5fe24b444883bc8da310bcc2c8b9f0da231645668bdf0ac23e7a368c62f25fe227c49b96851575166e039862f16a62dac5a292ff126e47b45cf865916bd13b66b791ac894b006c654442f8fea07aa0f9c62f0cba166c47641b18b62592c0d841eb8b6206c44f185b10362592c30141b18b62176c31781b10cba07cc476859b0c0e07aa0f9c629036316c42ed81b103e610bc039862f16d61974476813123b6302a217c1eb0f3a10ba0f9c1f303d610bc2d881b10f3a12942b385db0c5e197447c8833021a504499f806d031643a2252c1b10b62176c317865d11da04c48ed81b10ace16c42ed862f0cba23b409888ef10922184b9a88f9106601cc5fc810d13325074186950083e707ac217862f00e616c42ed81b10cba23bc3ce88f3122622f40c284a516be2d3c31a848109da2d84b6890d703e6114422389b089db159c31780db0e3a236cb5a84ed0e7e56fa31ac135025e2d8c3a587430222114475244a58c5e01cc2d885db0362197447688c5086a5b2c5a28b63060e0c345a043078ac618bc32e88f9106623c4493807300f21b9c183941d0f021294b6c8b608c671dec0a1462980e62d22217c42f03d6181c31785b10bb606c4314865d11da04c4b6d46298b62176c31793410361181e22891c4885f10bc301c07316d510be0f5842f0b62176c317865d11de180c8d4807316a64c143b684450cdd180e8e2842f80e610bc5a78a8f16a507ae2d885db0362180c85c81eb0c522a542d885db036242e42c488ed03d6074c09886068c5316c42ed81b10c0642e40f588ed0262406455441eb91e220fc477884911da04c40e9817b031e4d0cc0c81ea8c07180c32b8073036204d411485b10bb618bc32e88ef109218a4536817b29aa2d0c1f68eea8c5316c403981b114ea05ec0c28657026a08a477546038b6201cc3018b5283631fd42d8862903a606c43198d1b14a118ce0d8810b144918a603981b11435166e09881d30c5106c62cd85b113c606c42d8859b217223b409881d3021618a685b8bbe836316c42cd90b911de212408596ad0361166e3fa810b0b62176c039862f0c52088c5a48b6b03061dcc2cd90e311de1964bd18b5e8c5301cc2cc8b49290e2daa303d0b715411626197841d25f228748a1836a88cf0cbc1b5841d143a18c44a280252a7d0c6e0c2915e835701141b94115844636ca085c5b10216045418d90b9035623b409881d3088342dc516431b80e6286a08ac115021616c418d90b9035623b409881d3216e1fd4605431b822a042c18d83110b6242e447682230bf202249f9813103a642dc2d890b903561f344ee81d3030a27045d491630e3e210c7c9876d06e6111c35b977b0e6d0c6e2d881152172042c0d585b1217223b409881d3216e42e447788490c0e2a820d5c9dd11da04c40c2832f083a502497c87a707be0c6c1b591b3020a06bc0d58fbb128a09dc34186292a5d04560858073022a18cc2c48441088e4fcc0398993044617e4044898f22c606143e6862f06260c445a08273168a09a438f90132e4a5a2c408873b2ef62d7c8eb869523e2119c64687b68c6716c40398a7502f618cc9338313168118ce0858115088301cc5a741158b6201cc197841d23720dac53a841d065e110450687a725f2502486381148c530accb22460394ea255c5b5455186b63b8209fcc9916bd042e2d8810b027e15440e98bc11a361fd46124551827e01cc5a9413f821616c42a8813f217223b43688131144a4e74b568bbe827f042c09f45898fea2daa2a8c10b0b6204fc85c88ed0da258ac54a413f8b6201cc3688b48821716c4085813f146201cc5a981d3217223b409896ad216e2f9209fc7f5021616c4039813f14a2286cbbe90b90eda148e476836f11220c84b23413f8bf216c42ed822327e60224c0e813f217223b4098939d238a0cf660583110c65) (q (ReplayFast.packedGroup 6 0x3f420e81a11b7a15fcc12862d126e47b442786592bee07bc2a7924304461f2432987451ee51f2651f8b9f1489166e38f859b0c862d843a780e10ab61f2241ec1d30e9e1c7c3168bd10c86166c3b687d1126e47b48d68659173e2a2a1f6c3ed034217ac3d3858b0c5a210c429876d2cca24dc8f68659163a3264969883c90a70fb4421871f0bd61e9c31681030f6e1b84abb8b1d1932464c18c484382062ba21f6c10307da1db4574862d2cca24dcbfd8a6887db5c143e683ec907b599449b91ed094a57da410cf6d116905fe0bf94971401041e3d3858b0f22193c0838655084206a41cc90c706e5041e3e6810701fa3f0c40143bd81ea190c1de481180de256a1f6ca690bc64ccc479891311da04c43688b2715b20fb42ad818f2e7a5a34b1348038fae18b459d47d794d22b642f1865d11da04c4a008b04862323bc8718a69270a2bd2081c31102050fb63168a6915b21b441f694968fab0e9458047bd963a5c945724635954e28f45b38a408c6704340888ad08abb25e421789fa894f186c30a94672559117e57a807317b9040e3fa8102861321ec184443395960dec53443edaa865cf219fcaf303d62f6a186c97d05810c1e22b8455098507ce04995d2836343c48b1802b07c60cfc4fa4103861a040a0d3d18119c503fe2fa80fe82ff159cafb410388a2040c3fc83ed034e06c40bf8655084206a48e3837b042a187441b87a7073210cc3a0417f87da05fc07e88372a5a520a0bfc1b107da18cc0bf8c71159a129c5b5417f8362069c1f6863303e601d40bf8b690c6a178c447855d060e04145b090d716bd05fe20e81d308be063c086806503ee05fc42b85b1107e0d920f9cacb03e629d2319ca51149e07cc50d43ed8ff21ef431981a707da10840d48215020a285c3ea8bf7166d1f5621081a90f4e0e6410a91c70c42322c59c80750bc618b432e88f91066018ca7d8105227a04b40a1848728c90fb650b8b39167601d431683ec8f7b18cc0d38a1716762ce48d785e3266623e44198ad90ace01d4a084633836229a20d3c7f9034e2e640d381b10c6601cca8087bd25122d023dec07314d607cc540463395ca069e0d881a718122c040398b4f03e6302a0d3c1a70c6606c456583a5088e2afc7be41a78c6606c456583a5088e3df43de81a71f9d1ef6b068b688c6706c431980fd14d20e9407e87732be518ce0d88633085e162c2f587d5074a1ef23eac07314ea07cc56646338c66107c0d38a69074a1e0c7a346338faa2cea0d8c1030ff206c2303d47b30da607a1f6cad9160a076c08685670c6506c630381b10fae31c41bd8c0b14a218bc1558b6a86170e7465941b18fae06c41f680fd106d06c64018c090fae200c03285b50616459c0d8430b949e0d84b06880b021a476c6318859106221ec185873f15ce5b4462b85652839200e3eb842f0b6a200c4df8bbe90070dec31d89bf16920aac51247d78fae2cea258c4b1307d1f5e8b387d5942e2c0459c87d515b112feba080fd097d1f5631682aa8f7b335cb4a47bb973a51fa3c2c5c10baa07320d8cb6b16d206c456c478384d22c023b9cb01082a2c1238dc55b164d1b8e29b8539090e247a368cb270e3a2cea314c67d068916de2a18b2e8a4757ec7a544a7821a2fda1f7c0250032004401083ee894b153c2b38a1088bf10bc0f985ed08a244c2220d3991f7507ce18681d30622117c0f984ed0881117e32b8073062208a421780fd028a0fb420e81030cae01cc114845f094a235c54a85b714491296169982688bf1e9c2f5969d0cae2fec8fc85a923fa1edc308845511fe37d435789f51b721bac51e85851f020a2c79d41f3828a07cc2f18a9488931e9c53b43318bda1e4419882a32c76175c8c94145885e051422885b486472e7c55d416b88362ea20a2c65700e60c8c114816b028a11040c281d30c5e2174a4b908511de21248d4831908be0a7c1b984490eda1f440f782cb1e69117e0c2862f292e23bc4248db9258a06cc7bd44498836222a0a2c32302d60514220c62f14160aac55041458cae01cc191822902d6074c07e844108be01b421787910bd60614317830d07d202c40a291f908923d44a51445f880e2172220c1d30c5e040ca4b88ed0262117c03a844088bf06146dc43efad3a4f421f4c5e3031e482ca4b433d972a16a2191c313062210bc3c885eb0547621c1b9417f865e0e440bf801f2c2105fe197878506d628741598a0d030a5a7412b825921b60fba0b9c51105be144a0b5c0fd085e041e20e832f072228342c587910c9e431c1b640fd820e3094083842f0bd603f42178c1b0ab61c74afb88ef23521f443b691570b51042625281ca820f03f43178107021231940b58c0b273a04c447697f682d703f4083810918ca05ac528935b27a505ae08481072d8e5ab456641098c06041e0838d1d01fa041c0b5842f02e604240bf82230b6a4f5c8a98bd082ff4f5c524417381fa041c0b585e3251233dc19e953c82d705ac0b9810927ae5ab452441738bc632ac4668bd082d710bc3c88fc30212148c8d64109a7ae2b02083c1d901fa01cc08383e916c1041e07e81090c52041c0398b61169e51d4191946902d5041e08486291956041c03981730bc223345b0417380e604fe09f8a1a821310bc0398791021205cc08385b50446286a0b9c073235a23b4448836f064254e41f04109885e) (ReplayFast.packedGroup 6 0x8f4a18401f8fea007a012cde120160a2c7e2401f8fe62f2c0068af0802f1e8c00b81551f75005e10d80fb002e254c006894c802f086c00f801712f21154006817b02f2273c6e289a2803f24f40068940802f086c07d812b08aa005c343867f003e0094054802912ca257c1d68075036e20fc47881452c6a259c37c81d4828b25c42a485e30ace196a014c01f002e03ec01280a9043600344ca80750051009610d80fb0256194c00b858d08ae007c012806d015617d437b83070a7e15bc4b885490bc6196c478883f0372062c0c985d90f4e258c00689ae804b086c012800d133600a601489710a9201cc1f489808053086c0958455246658d44e58da90aca552c2b58daa804b086c07d812b08aa005c0148025003e25940a2822f044e48cc2f89635229625ac4b3896300ee15941d181931b5606f42b58968828b04ac22a80170052009400f8145246617c4b2a963512d625a49928966828b04ac22a84570556259c2fa814509890aae03b8da2828b15a40a2421b88aa1a34012867f02060af43d182ab24663a6ca6f87350b0a0c6437b97af2ace086a155c7f90ab9086e0818017004a03e409f844f089644fa07dc0fb0fea27fc07d8103027e086c346867f0e6e1c7c91740fb8256194caa980170052009400f84410556003449e8961073603ec2a4926b12e103ee22082ab0662003400b8025003e04ac3299553005225841cd821b01f617e422a868d0cfe01bcb2a89690e6a2672155c331043603ec2fc812b0ca6554c346867f128225944ea82ab00de59544e6873527e90aae4b2863b05551106198821b01f617e409586532aa61154220894112ca268c4ea863b23be1394155c97100e60aaa272c9d502561154346867f2caa273439a80db0abe1c747458e870ade6042220c00d12f10cc63f9812b0ca6554c2a4833112f2003415543318fe60cc210dc441043a086c198444f8d1a009415e82f281f704ac00b868d08ae009434380f901f6040c22087470a4a0cc64b8807312f10aae4a089d313020aac4d742f385e6393409f430b96a6104c60942298f1e06bc1b941ef883e0fe20b5c5390a7613642e9848723ae0fda0a2c6f7272d04fe3018bb7027e05149808ae9001a2eb421782290fea2ee4317810702d6101c5d2830b03a62ea4975937710aa04c43b68849235223b43e881ef2ea657dc27285e1176611945d7430b95d201cc5a2416b95d201cc5a2813f028a4c04574800d175a041c5d2816b072635e41ac8fe1089e3cda0a2cae9001a2eb43fa8bb900e60512114cae9001a2eb43fa80fc827f180c574800d175a04fc2178bb6827f180c5db94df17722ba40068bad00e60514574800d175a041c039822929be2ee42f58ba9168a2e940e984ed027e0cc48e593b90b52066c5b687a929ca0c2a198cae900e62d145dc863b258a212447795f70cb2156c5d78b9f176508a6a6f8bb915d200345d68229043e088c19887190afe2d1238ccae929be00345d683310452087c5dc8145828a2d12198c603176d08a63018ae9027e0cc41148073176d04fea6f8bb90bd62ba438c8e31027d1c660dd8ae88c071c6457445db8352108410a459b986a00345914589801a2c7a2a8c6450f25149e11e945688cf03b426b914e8107059c041444992663fcc8bd8dce87d701cc032433d8aa23ba2083c7f501b203f419e40d98fea03641898107167610bc224810307d617ac3d44449820e040c5dc844d08a20fac5cd8bdf04863cd21f5c41d02060cbc50e844925f103663fa80d886f700fc79e40d981b20cf60838b3a81b31fd406c43118bda590206cc103020e2ee4317860303a6294406c85670ee9041e18881030f9a041c0f58ae886230cf421081a90622087c3e681030ede0f34a6b89e1062605243d3839907d60dea19ec7cd067a10d408381eb0c5a1f5a19ec41d02060cf41978a1d25f2119c224d12f06d510d608387cd03d60c441118c99034218b4866871f0f790fb6b4586ab2add0c4608387cd03d6040c57487cd020e07ac2d88311104a2c121bdd13d04290c463e6837b22ce041c2d881eb02064d9418890b886f71f3408381eb02062ba43e6837b020e0cf42c481eb10050dee08385b1067a176c3e681eb0f3a285c2938b04867b041c2d887cd03d642e447791a92e462bd2191c367067905fe2f185e114b904fe5d987611441041e09f837b02062ba409f81a922ce10841bd86550e3e1124191876d020e1efc58296650ede05fa191c4210f4e06a41cc85eb2a6d041e2c5813f035219542f584210f4e0e6444697ff304a452c8b3837b020e1e343bf83230d2a087c3b78881238d0c8e316876d0f9e05fe49b91ed0c5a05fa09fc10702060fb409f8435064615fe0e984ed974a13b45434323820e0fb421a81d3027e20f43a784ed064659943b6970515810c8e316893723da19641918ac0886b04fc1f68103168a166c3b69665126e47b48d68a74827f0fb409f8435034217ac31681030e8a23e441992430396088c0368b73144110d63e680fd083a10d4b32876d0cdd10d60e9874f086a1f3407e841d0f4e06841cc85eb0b1618b449b91ed0cb257dc2a792430396088c02e87c906e215fa09fc3ed0bd6040c5a287a70c5a10d438f88430eda1edc3709577027d210e21a862d2cca24dc8f68659027d1d160818dbb0cb2288464c8bae8aff074c3a784350f9a)))) (q (q (ReplayFast.packedGroup 6 0x1b3245ec2c331191c061618700916b0b0cab24279858609e2042c2c3010922be1619300914f4efc09f489f8586487244bc2c32985224e1619404857f0b0c15f489185865dc2447c2c32815222e161946a91070b0c9a3487b8586516a43bc2c32b9d21c616188e690bb0b0ca39485b858657f2429c2c319bd213e1619534909b0b0ca5e48438586443a41ec2c31e1d20de161957a904b0b0c97348038586463a3ffc2c322451fbe3ff813e8faf0b0c49547d18586379a3e7c2c32229133616184cc8f930b0c87b472b8e5604fa394c729027d0bbe177813e85cb0b9409f424f849e04fa12bc257027d0996161826485c30b8409f42ed85da04fa1f9c3f3027d0b8e171813e85cf0b9c09f42eb85d604fa07bc0f7027d0b7616e813e85a70b4c09f42d985b204fa16bc2d7027d0ad615a813e81df03bc09f424d849a04fa12fc2c304bd0986161826084bb0b0c12e431785860c5a15cc2c30571040616181008e631cc409f472f8e5e04fa128c251027d096612c813e8e6f0b0c39b43cd85860f32202c2c308090fee16183fa861f0c3c09f40eb81d604fa078c0f1027d0ace159813e8f7f50e409f47338e6604fa3b7c1a92c8503d607a813e86130c2442c40f9999e03e42c680c107c91c3ea84802a8bb716b4290c73b0f6d13be32087f0893329fc578446b838e36e47758f7b1e9226c40d9828514f1107620e8a1d22864be2214c24d06d50926688824883df040c3b781e103dd108638780cc859f1e9c2e1839883db05ac3fc802715962ce40f6817908422f720f6c1d3020604fc3fc8c710e3e18ec0138acb124610a40f6810505f6045c4268c6910ee15b426996ed059e0b3437193b322ca0344120913f0896557a210c17b13490d863fc8027020604fc5658c711672308c03295d92ff21484235893682d71fe459c80958ff220dc6388b69043e025418984ef02d61d2c573849906c2405204ac103012a04fa0b5c103043e10840d485db238e05540a48f090f4e5a2c8604017802e05aa253c017094d149e00b852684cf005c13343bd802e0ef20d8c01703611ef600b97d88f73005ca5847a9802e1ee21fbc01707ed1e8e00b90348f3b005c68a4799802e33ba3c9c01713751b2e00b86ca8eeb005c8314761802e2b0a138c01704e11b7600b86dc8ebb005ca8646c7802e1b1a3a7c017132d1d1600b92a08e77005c9044719802e262204bc017012d1bd600b93c48d2b005c9984693802e2552346c01711051a1e00b92288cff005c4cf4659802e4bf2301c0172be9174600b942e8b87005c86d45b5802e2b222d6c017122916a600b936e8b1b005c8b1457f802e4afa2aec01721d913ae00b86f4897f005c9564435802e475a20fc0172231106600b893a8547005c8784223802e24120f5c01721e5045600b90c8819b005c34a402b802e00aa04ac407083e348c61140899bfe1d54700402786261fd404a8ae50446045401385b50375009e04a8115004e4fcc11185ed011244e45cd80cd020604fc21a81ea819b040c226873b019907ae04a8b9f17162dec6668b40822b1fe404a8114804f2774013411595ca07ac5cc40cd819a15743fc8313012a040c09f82a3085e2e5c38f844709d6422459f841908362df408a8b788547025457240cd802e157418980950446040c09f87f9038e622c92185ed2482028c0b28159097e0a8c2ea819b22c61e6401591cd11a20dac6af82f3197e20a432180cc8abb088c2ae8159038d15761118103027e0c4c3f786fc812b088c04a81c687db1a04b44410b8b7a172c0e64095844602540858c3b04fa040c3fa855c8217025408187f507d902563fc8103027e11340ac809504461bf204ac14f012a028c0b2827d0446040c09a8239224655947878cdf0a4a19e435d8fdf1a921fd4c0e93b3149a20a408586d12156406c14390768217040c08588dd1f551576b458d491519152628c815f0a2114960ac970e832b005c0ca44ed80de5452272c7e90701115e2ea85c525a911561a58064889f443c179439d94f60e741d383ab153111065aa800d159d033600b85d10b9618944aa80cd05e50fa6b678c2d0a9630f219ec33d07d20d647a143e99f120d7c799434d869a16b43ae434d9dce3ba41a68ee0867b0cf477b43b9877233ec6a283551a550ee61dc8cf91a0d0ee61a6835b1a690e06037844d0ff50dde2fc87b680831aa4020828d092a4ff4bdb420ba92228ac10590c285fb391c71a82fd1c790d468cb8c3086630b8c149952a86330c64198904f06ae420a198c31906ba0d3c82f43199e563c341a88f14860f1c8438f8bfc81b3540406c8b98857b0d6c1af8f1485570a6c1fe421b92da086c2a78553148d086e4b68a450ace316a0eac5c30ba6132427f84ca81ff005c07f9118837b00fc7d541b98f4e109a0dbc02713ae00344bb4027889a040c09f89a703aa08f411f81b70d1e08e43408027037206f47e882c70e6e562a013c017047a08fc1ef86930d1e08e40138015004608ec340821b1e32246c4d68377070106de0ea8103027e1a3c11e82390d0206da0eac44703aa08f411f83df1389086e11e823f047640020eac9a7020604fc11e8239047e06e40de8fd1058e562c3f08fec837b06e44d3823907723c620dcc9a7047a08e411f90251f920d3481341b78e6e38220a2cb3d027d04ae33c94a881f7183ca494029802e) (q (ReplayFast.packedGroup 6 0x212a338c3f30ff5197e66a8cd1069e32d22dbd0431cc6139c820457f83523792276c48f015d10e632a876e87ff040c1ff430b8616102ca8e44379b7e553477b43cb9b9236941af8dfa877313a41dc4341830a0f2c0b7834086b70d6c77f8ff906ba3f5a1adc4371e520d6c789443786b20d7c83d4355a14a3fbc1aa905c87d3156c2af8a3886a7156c2a7858906a50ef61de8c3d0aa628e21dec5670a9e28da1cdc3e9001a1b021a9c55b0a9e30ca121ccc9196a0d4c66841db85ce061401f8c550cf6224c1738401007e0d341e488cc833340ac83e82c91ce5021604283b708620ffc1fd88fd03b6103400691f3142e10e4abc890b022e18ac59788dd164d0216037808511e90606b8e8396810b10dc0068b3b033202143d3800d082610e445191ed21723acc59a8b1d0f12464a042c085001a2b92042c97f03321e9c1cd81a1100a060421b800d086210041d38b3b07e61f1412183bd114647b485c8b350b16191449494df09da33f40428e4a886f10c43e6884a83330664208439b873623f2208c00d16010e6e0d2841307350ef6b988400873710042f1818f075224920ccc401073610441ba81f5086201bc0cc822d2cfd06660068401073623f432f8ae50afe06642088185036e4954a2891c1086e2c142f08b3511460fcc58e83bd23da2cec96d8b270b6e57da32fc401073623f42bf819908220dd4006959b2e8e2c1444d88a307e6221c8f68b3b26661e0c937457f88020e6c47e819908220034218840528a2480c21b91c10bc217fc4518b35163a47b4ba1871b0cbd0e163cf86c5070910060c28401089a2f3222fc8af0a3110562f192b2880306148bb43f78802296c576839f15f1087ec2c8838839f10546084195839e23820b5c6b7129d052eaac83e50846539204ac5150a261adc26a87368117022c10f80950ada048c26992ef29161b8ca6e89630e8a1754bb94095811602544d4844d0116040c0a587ff0ff21fd411c821f012a07d40b58107088e15fc71885b1008a1d2c0ca921708ae1b043388b3a832b1dcc845414b8626022a04ac08b03ea01cc3fa8094811719fc3f981950cfe022c0268049002608e43ba814b030a1fa41f585150a7e2c4459c83eb07ee0fac22f414b902a2c44450867f01160134a6f81951292052c58e86e715c91dd62fc877482970134024864d0d822574129895f15de298c0a584a092bf1b04a0a845f91f2229422f84a114d1252633f808b009a537c450819516622c643738ae112ba094c5328499174e2bc2450c67f01160134024864d29be065445086c1002608e433f864729be1d7c38b8b391e161fc43b6878b0f661dd422f8a6923622cd2450c6c11672222e48b91ed282a2cd2360c6c11656152c58c46c18ac2153c58a46a58ebe534c33041958cfe022c02694df009219340228013001e191c11c85772f42236c4af8195098e1c5c35b86e10dd61bdc08a825f0d4a0ccc40a8af70d812056006879980e63122360cb1108722284451891323da1d7c59c90b902bb153c594408b8cfe022c2bb85f50d821e643c5815d25ee1ffa0aec5770f321e2c11c815d27061adc1304799915e205412e46c18aee191c11c86550e6603d44a484671e22186426a869501fe0b843df467f930a1fea045c9690472191c045873301ea057478582e10fe20c3cae443f782fe19820a5c17f2dfd022e4b486470472022c0ae888b0296135c07685188297052c323869507ee146428a862102aa1a540b3820e87ef0fec0f097ba8297191c0a5415d8c8e06143c5814b8fe2437407d8f0b0296057407683398d2a083a045c96904721adc27687270fc21f6c43b82610e7625ac045862109ae1a5419c802b012e047c33f87990526570c1fb4339847221dc35b82610e4e1cec4b5808b09ae188419c85ad0a421b044b88335111e55624b8c62110ee08e498f81530f33109c3cc408b8c8e1954045862503be0774015496b8b7a163c2ed408b8e4e191c32a811f01160dbc33f896b0c4a16fc1fb96e492d7078477c896a92db3e9c00689a892d7109c2bf467f8cfe122c54146c190ee17148e182390afe1884107811f00561b0498f842692d320e432186bd0b2e22bc187826292cf1a0c26a85a892cb1cec6b5496381da077cb7b49618dbe03324adcf5926211d1611c802b0e8a256a4afc61f0c1e01244adc04d0a25251e2f5894692af172c470478f835e1e3c1b64429943a0acc2e142c38bf20ddc8ec939a81f30b0c07c413f885204fa227c2c3089d2556161954092a70b0c9e7494f858645921f6c2c307d92536c22813e88070b0c20145518aa204fa4a4cd25027d149e293813e84cf099c09f43bd877a04fa0d8c1b1027d1ef63de813e89230b0c24843ef87de04fa081c103027d2516161938a87f30b0c1fc4941858625ea49ec2c32d1524ee161911a926f0b0c716493385863c7a498c2c3199d24be161910c925b0b0c8e6492b8586344a494c2c3145d248e161899092370b0cab1480d901a04fa318c631027d245653e813e84e309c409f46dd8dba04fa3aec75d027d1b1e363813e910b0b0c44241c185860702482c2c314e523ce1618d0291d30b0ca0b48e7858650d2471c2c31c6d23861618fca828f0b0c0a348ddad5e04fa46dc9f3027d234e161942089f70b0c27d48d185862782467c2c323e1233616195329187444c09f46cd8586) (ReplayFast.packedGroup 6 0x1fe415d809508a2113417482fb05fa0c1c17d82e905760254228844d0fc247dc217921106e62bd2183c2fb05d20aec081809508a2113418390ef29e20c5486b874a862b43bc32396d115ce3574676892e860f0aec17d82e9012a114422682fd820643bc384873711061ad48fb859c85f7040c04a8451089a43bc15d870902060bec3f388cf127a0ba432185090a06114422694f1111e137c38b8095123e1b8c17e8ae7060e086c7c88f411f0e3e9422a8040860f11442268f8e85fb10bc10d89a911161d6a17dc2bb29e2040c384888f05d21fd446788830d9a160c32982fb0c36319c9d585c124450bee15d87090206223c3fa86cd0b061cdc44181c101960ba442885bf248e172480342e98576040cc4a87db0fce0254228844d020643bc479888f038253c448f80cb0a1d0aee081809508a2113437e420b911e23444fb87c90415094e447823d106e031c18a82b92186003c2ea8535246d05de3ab87552141034e83482c91cd502562288095020611340bb80de817f126c41a8035314d025604a802705260a7c150831304fa05dc2238451089a040c3fa816b017e3dec7c882fd1b723d2426f825301a601547af8f61092213fc4378f63103a127494b425384a620d4454886b00aa1244a2442539eaa3da417a8f9c817f05ac35b85070092518c40b80bf19ca33a43aa8cec8437266c252855316550256013831302ee111c228844d012a577c3f087f70fce1f6c10d804d30fa167210dc1030c4e1adc39c87070fae21dc40b82fd128a4d9c10d898719c907b601f95e4812b009c189817708a211344c88102804f040c42880270fea1ffc0bb844708a2113412981ed05760ba45338a550e3e18b4b928a5d0aee025429285151f32131a174c44d088e05dc0f682bb08a23dec57281070fa9025642885770ffe27a40b58c3b0d6e0254b68845702d2098430882112a7507b6129810310a21fd40f6425382ee111c228844d04a50aee3fa8103085e03f4a51840307bd094e3fa8103312a214401f82e91ece626417d81491d4505de22384510206223c0bb825306261ffc3fa884f126625e420e82bb099a0f7418390c3041617144f54307820611441298313109e24cc20e844d088e009c3fa81771bbe450c7bd83072a0222c47cd4307860e265a15dc44d08a2111c12983130206213c499841d22860dbc35d892d08d5094e0818851053e05dcae68ddf2286111c22882530a364f7c15d95e5140e391215dc10304a6041c0bb87f9056f1c84631425382ee57346ef914308a211347c98e3b088e114422681030e4226c45148afa82ef040c8a1817706261ffc846884f126610742928313088e1144226846a82ef040c16d82530b16190c12a881702ee224212ac88f11c6117a0bbc10310a20a8412a82b7108605da15bc2b70f2217ac290417782060704228844d02ed0ae686189f70d29094e081844d08a2111c42882390576134415c9489218627dc0f091af0d2a094c1fc44d1853e071a1c8c817125d0aee0818451088e214414f88d1038e0ae6081844d08a2111c16d8851053e0a848a185b509a220dc15c8391133d0ae615c802105761a2c8a1834906ce26722dac5b102061134228844705b6223c2da88e3115e1464323923f1eb23e5a2dac447020621442da825504a616c44cc844d08a20b6c14f82a1111e450c11c87f5228a269443d8f5907ba269c27e8f96934f16fc3a787b690f7111c226810310f6267a4d2c103111e184428c84790ad204bc4cf49a399c232d42ca8cf0933f111c228844d1362400c4ca8a029333040c22682db10a20a844cc8647126e4514c034999911e05cc28b88af0e1245140e088170fb6032c47095130b7e171c302421b8a7e086c8698634932f3e147a98997133209fc4298f3e933b146c8ec499b894a284a2cecf970b610c1e2ce83a5060d265e4cb8f8493333e147a982851b81265e7a982871f612656778976080d717042e2806a93270a448344991b12662624c7ca572b720114179498993a23882287d5b5130e086c67340bfb1263f5428780bf018622163ed88849303624c64f8ea7140d22c638f8b8e9123223c44888b1057125f68bb8aec92f716c45e449798ff20c5a314c25d04be004c31440438086071a471c1c100225d8a2a1ca8d16dd134647188710df907f60328af0826313442a18413022e04c40fe94b90b725c324bbc62b2fed025e8e181a3012d25ce5989215166d1e162bd85ef014608943c284c48aab17842aa49678cf6259a4b8c2c518b9148614b852092d710c4588452d804e14b2248c28717a5100e248840292d3152c90d40bd847602f2210c23d084113be03784ee852f0a5c0db496393ba06da4afc23f0eca03323b0c6530ec115362a5854c8ce7171c339474f8b9e1d3a27dc59109f525263079568924b06ec58840ab89a618fc055434b869606ea485cb1b001a30ba473c0c311cd23d60008d57058e33fa476c0590051228644788432ef110c62188413131921ee063887b106d224e3998514909701cc56d4815854a053c18e40bd817a018c01548058b1a0f9a3cfcd33069e331a3bac1e107f5108636784208edf1e2c1b94759865e0daa38dc1a10f4e17e43ac45af8f4e0dda1e7cbef00e62be20cac3eb07ed06361e78194815705c40c680aa82e301640b84131826223b442c88cb2ba216bc98c467f87e6))) (q (ReplayFast.packedGroup 6 0x2c1c8cd8c2c85df11746a54275a2ee2f0c5e2893f179500f60c080e10b16009c41c858f0b2217242e5818505c200f450a82fb068a00041cc82c90526328464a88970b2a329a0c0c0e10b16009c41c858f0b2217242e5832d06ce201c1a28d5703020a4c7bb417d91d20b8a070c0e11a8605f43cf840082fb355c070c32b01c2450c000829302fa0bb430c860b0b16009c41c851905de09d464f42efa2860a4c013898f1fb20584ac242758206162c01388392fba09d46a58ea72cd109d62c5802710720034bee8d4b1d4e2b8a0bec40105c23ddc16482ee81c31864305858b004e20e4195851901c227c414f83130d7624b46a581030b92172c1cb8c9f09ce34dc6968d0d02fa0de413a417d95ba2c241d08afa81c31864305858b004e20e4195851901c20b8464f832b0c32182c2c580271072146407082e11d4e182c08197dd0c32162c01388390a32352c2738a5f001a2aaa070d7dd0b92172c1cb858b004e20e407081850802227c1a78d3d193a320c65e8d3f09ce126c0be8ab2869f100c1cf834f080a326a1a7c34f06f232e2202c58b004e20e46978c811a62139c24d8ab28807162c0138839080610140be834f170e34ba202c58b004e20e46608cc518ea139c24d8bf48807162c0138839194232540be8b8681c35f742e485cb072e34346968d3706f23a9c2c580271072296454e8b8701c23282195c2e30092162c013883908060cb445e832a88070cac01ec06f13e2076cbee844b00790cae7cc858b004e20e42e485cb1a6e31ec6a58d2d1aa61aecb0583312fba321475383971a1a126c1bc8a9a862b16c460743138c16162c01388390c32146418a43078b8e172418342ed9aae0b2464f4243830a22bc1704027804e162c9d486190b1e16442e5860b048601bc0c28401115e040c17684e50ef2145c25a831307e60d1c874822f0cbd0c4e013858b0486061445782ed09ca0cac35e858f0b9216f4bf9424386261ec412143ed8d7a22d2121c5c70b7a090c26580270d7a22d401383ed0487009c25a85cb21d2009c2c593a90aea15dc04a824287f32b9c47b947687db162c9d486190b8e182c2de860505c6145a1b0c04310e50c4e01385c906c2162c2e385c90b7a18141894361a3261ffa189c2e306561eda15dc00d164909d60068be8804f0c4c13a85cb057643a42de85c7098a0614013898102ce3362189c2750b960aec87485bd0b8e13140c2810319b2059c9bf42bb85761aec45a8275030a09340818cd902c20c7215dc2bb004e171c2de8f9905c613240ac9892860f1b7ca1242bb8626162c13a81850b6216f42e38307098a132415082ba867f2ccc0068c44860f30ec18343159aae162c18a8c7b18bd0c1e13a8027030a0c1c12681030b160c4c62f8315194a59ec11b4315887e327a189c275030a31ea183c61b0c161fc41838c7b0b16317c59987231aad0c1e2c58c7b18be038464f42fd8c3a186c2c7859107ca0f9c211834485f70f0427442ef992a329c1ab8c9a84eb171c2de82750992131444f82a102060b8415dccd902ce0c7213ac29f107a171c2de916d098605940fec1030639009e13a81fd0aee18642e3860b0b7a0aec28c80271876132216dc74b0dbd009e1508026857709d426081fd04ea15dc2e385bd099209ee14f8027804e0c7a13ac6190c160b8c1728518848708bc66c41fd8c32171c30585bd0a22144c26284c310a60bba0f7c5b1155e00345314107a2ee2a2207ec10701fa518c0c28cd8820f332466c840107f610141218cb507920d7c01f8cf10fda33aa07ec2db007e33aa079cf07058a3bf2076c55b0ace283a06cc16f06dd010e081844d08a2025406c8777089a114404a80430fea036408180ed21de040c49e9895062605641b080fd020e2b9413a87de81db1fd40818043312a24f41f6844d08a2111c04a80d906260f7c877815902be052407680f30a1a094c3a581ef23ba233cc3387050b9a13ec8b841ef9f2209ec7c740d9808602542238451089a040c06c948913ee23440f781c1108652440aa81491abe05dcad387b106e503663fa804306260254228844d0206036449e81c10e120064467888304ee3c8c1b9854281b30254228844d02061bf402187f9062602542238451089a040c0ac815f0182318462a867b0d06036437c87b105763c8c1b981fd085e2bd215dc8210a16040206cc103119a040c06c8675125609dc03381072366235c0fe40d981b226ca13dc7551f29094e26982fa841714dc29c84870e8d010e13d86530ff20aec04a844708a2113408198931262134c17e80c118c2233487d87c912765b44021820b2bfe22849d588d70a7e14142e085d50ba6171c4288625153e0f6c2d8836b072a2ae4b0982a70dc21fd40fe833f0e3e1a92105c8cd04165244282825285fb040c226845105760bf449895ff1282051c3fc899508650bf622684510206025415d827b31261ddc2698c5305f714dcb7686d9123909ee3fa82fb0ff20aec04a844708a2113413d8043020643ec3bb427b82061ddc08189313126214406088cd18aa43ec49d867b0d061a2c0258e3104f6160c7c78995140909ee37b928f291a0a9c3cd91b304f50bee3fc82bb088e1144226810305be575c1f6893d0a0e14343a582fb04363e3a17dc2fb020e10bc07e8f6d0b560a8c3c8984085f72b9c7ca42e99d7a3aec3aa8eb88577) (q (ReplayFast.packedGroup 6 0x86c46d83531671055e02181090f62090c12e8185080217ec274810b242a0fec3da80af00de02e48e581cb045a536c0ab84b102c633d4449865310520d6a12ec4010bf606146f2857f034202e2121c04300de5dbc3fd42378886156c220410982120b8211ac3eb1621076620081d9046a2d6485c90d9223908d620089e3188d04260c2889e8177493c1e240b9880201bc11a40af817202bc35686b10cfa06143da86f30de208dc05d81a10c960d1c1218108817710040c280ba8487072c0b091ca8173010c03780b9008602bc121842b00861bcc63f831c8487010c2138237808601bc05cc7fb0de65dba057c6ad0d6219f405c80af080206149bb80bb868617ea057c25d0172101c0c282370caa010c35686b10cfa19ec33c840100de108c3d381a907f6042c8ad83eb04861fac3ee87b50de61bc418e85fb068e13a400d801302de176431280af091a14a41e596ef06b6211c05d807b16322c1c8e08b16817701bc57080bb23822b7a12ec0b9030a08dc32a80430d5a1ac433e867b0cf2100403786f3073a108c3d381a90f6a1bc4085831d22b60fac3f587dd0bf60d1c274801b02de1764312848d0a525bbc1ad884707520eac56d40b9830a08dc021867d08020974379839d01721e9c0d49137072a432c9b0834684bb08dc02186ad0d561ac433e840104ba17ec1fd818500de0f242048e4b0292234c11791af0689097611b804300de19c435686b10cfa10040c285fb06860d1c3d395dd226e432a121c6af0486537c0854243808619fa11bc06f0086100435686b1046b08ac19e4233843600341de4229978e154c51140359df608a416580348453394c74582c71cc507be065910683db10047ed87e5057a420a0c6c3c307920632024c0db0091066681d82c51d0106060198d0f29e905e6231800d124505d61df854b1215042e1e683fe81fb1f1415f40f985fa13a2072c7d90f9503761448f2c81ab1ffc28a40bb90962e0a05cd261073901fe14382911b8d00d67e682c91ca500be7258199005e00d45b889f11cd60b248134035805e02ec7258035093602e406a82c900763ff445990270526207c0c2840104be3c1433c913d1d6a04dc02980e502f201fa06ace55052639ac0c2825f18a2097205cc02f017600d422986991c9608cc362805501722a441ba80d51cba1bfc17a82ad1cd639b420087d101ba39a206ac02f01760154144849b006a00ec459881f0102034e09a83608177392c05d82c92052090c81340bb9c9639bc72e824301a502e643688ab0e4220d2017ce4b205a39d411a80b920d210044f8824316e241cc24d802f08a61a7405d90831eee09f41498f152012015407c886d01aa22ac0ba846081f30154362823515220dd415784cd209e03761928327261902ee834824320e61a7420081850eda02ec12f825d1e2a0c6433c800f1eca18a4454837510d62a4413b90088177126c13e829320121b14374849b1202240c455881d106a037465840839b5e5852024c71d09e100162fc87a7045206848cc974b065e1d641ea8295008a24b402e86dc8007023c01540018b1600042d88027000a000c14f815920b64182001c0050006056c024806f2fba08ba024d7dd000a3e64000858b004e20e46a58c851d4e354c24d8ab680070014001858b004e20e430c85c70c1616f404185110cda0124a65882919c9020e002815f00930014171804900060004085858b03de43ec0f64005800600042c5802710721864305851918be001405d80832fba07bc33595e50e3a1fcc19f40838c16162c01388390002000c30c851918be001414f81650162020cac240e185260c7205dc0270b1620e400180010c32182c28c8c5f000a16140b38c37021607bcaf28ce109ce325a002c237194232942708ca28007000c1728005007a34fa002cc3b1906162c01388391a7a000424d8c2b001a2c5a001cc3b0002162c01388390006001414880bb0366330424d8461171230ac4548293074621ac5908c7c817730ecbee80010b1607ba002c00518763212001cc3b05ca000c647803d85420c5a001c0051aa630ecbee82e50002162c01388390c32182c1508f991fa60c7c47981ef0a2606cc0b38cb48003000c0008005830a0b942e485bd113e00143db4003812a000c01e80010d6e0cc4172861d0b92172c07087cf072e02ec07e97bb084a398466e40e1807a162c0138839134602ee00082e502b621ca01ec00105ca162c01388390c32182c01e85132d8631ea01ec09519b20004172816710e5000e66c800105ca08e430d80030092056c07c844510e5000e00082e50d6e00f43eb858b004e20e430c860b0a26059c001403d80020b9401e8011038200042c580271072187430d83e718f61f847ac403d80020b9435b861d0c36171c2e485bd10ee098415082930dbe09ac0da83e680070254439400181c2162c0138839007a00041b38c7a800300f42c58027107200040be8c7a800316442c780e1068a00f42c58027107217242e58c7b00060bb444b8001052620941cc40038302162c0138839007a186430585190c3a31ec3b6861b01c23d6435d858f0fea1fcc13a8d4b0d4213a42c883450f621f341db823905a600041f286ff070e0c1c17787250b36241c484913b115a5f1c00180bb017242fc64989ef19450bbe01382ef08ba0bee0068b1c85df162c013883905de) (ReplayFast.packedGroup 6 0xc4a034c035006e3b347f4803300860a7418f989304fa137c15f806904f2426c848869f0d86126c1588834857f00d4766873f0066425cb76813b0a3e28dc0068a10853b00d4146c2d705cd0256019887280d300d414d8312806f00d4766803700d2010c01a80332e6e0c4a034c03300d209f40fe4069806a01a4848909b1fd239f401980951c0604dc029849b06c25e9a04ac033012a0a640fe415d80660c7204ac035062501a601a8fe9213639f483480691c063c84146803906b206cc5da97b680d300d40198047096a56ec1894037806a1cfcc038035006e380c766829d062500de01a8ecd212e147c39f8755213600dc01a8ecd1cfa425c09c80332122145497d84e321a6291201bc6af006a3b346ab8d59060a0aac8094033806a01a41638167300e00d415f8e03058e0254034909b006e3fa417e8ecd00a604d40b3909700660c6449b82f2812b00d4034909b006e3fa4147832c80d300d401b8fe9012a380c034828b20d101a601a806905fa0c6401b80951c061abc84886971cfa3fa401c8ecd064a039e24b84e329d65e4a04ac03505fa3b3414e901305c24ecc034c035063200dc1798d571ab20aac809806922ba4282034c03505fa0c147664037806a3c8401a815d05260cac01b81652a36601a01bc03502ba0a4c8a1832b213640dc18c8e7d006e0c9c17e8ecd016e04d46ac8e03058e02540b38317212e0bfc24e90a12f26546440d806700d2208c45580e73142137c176909082bb00d4809815d061e0cfa0aec03520260afc70182fd064e3b3409a90690366057417b8305060240dc850908907a2213215fc035057d0cfe01a804305fa3b3418b82d31c290c9e01a8327065b0afc7014327806a0c9c81b914320260a148344327806a0c9c84d82fd1d9a09f419582f720250cae01a86b11aae35641fe4327806a264a192d011212d0c6601a900c86270c1480943078d5a257a17ec035205d0bbe0068b1285db2e8c9d4898322d10b9e17f903685c30c1485042c7806a3e4a15fc1611f250af6bc78f0921e905e60bc9893312a3912157c0350b9a194c6a89855105102162e48084855b00d46568d5b060a3432148c14902b201aa0fec85103f90a0601a8f9081bf00d406f4275806a1bf2135c0353131097e021831684bb13542a4407f80fe374412e8dd71b9109761478b4c84871a549f4423582b20c7a045c22b011608ba10dc5cd0db2106210ac22b11ad07b6342867d097e1efa019c033223d00f601e82e483d30ccc06641db9db203247d641d98de61afa059c0b30259073e3b295dd2f2906563848736831b1d2c4b681f0830b11240b08fa88307398457b800d00e6073c1e7417f866a00aa0b1c7e30c9105768348f2120b2404c701880f006201541b141578fce24ba0a8d3a9258e20e201ac0430069051e15186d9225102ce32981e8815f39c4271955d20e502162e3858f12c101fe6e8828d00fd01be2fa9831016500fe7508ea50ea23a8a01ac06f0ff606143fa8085046a00fc0a387f50fca00d405788fd0b5e058a01fc085028e0674006803f05ce0b841f987f50fd21f9401a8401043223f45d885af084e14b410a834102aa048c1aa8f0906a5051e47e87e50fea00fc0a39517001a0b8420083a9074e097c1878a54828f003404286550fea1f9401a8401030a051c1fb83a903521e9c8ec8a630b8235aa0a3c00d007e0b9c3fa87e90fd61f94037843d028e228c2f183f102fe47b4ba1897714bd051e006843d114647b432e86610c5614fc0a38c5f25b205720a3c53f0ac2051c1a991f70d81051e7fa8b130bd247e2042c147010a05440a3c00d007e0fcc3fa8401030a051c0c68064828f00343f280350b5e00fc1f987f50fca10040ab81830b4e051a0c6cab1182632ac5884163801a1fd401f83f315ee003420088090bfe17f458283bb1601055e0c2806507d639841c98b5c82a31fd45884147830a01bc4da8c0f18860fac0ec4085810a2b6201fc03f0fea1fa43ee87eb0fca00d40c283fb03b6055c0a3802f02c6054c10c924f0329051e3ba865507f61004037815b312608bc18f818d26ee05440a382a72fba491c6fe418d8002239a0abc7f503b619541fd87dd0fd61f940ab80010319055e1e4815683b71fd4037803f045a058411587e5006a46441bb41638fea21ca01fc7f507f6058c01f8001199100fe01f83c90fba1fac3f28401031a334c65b835719e5042600d9499034500fe01f810882c7042416387f50fd20fec0b187e5048210dc200416387923d9a085c0a1274e0dda084c7e90fca3e147dc840106ba3bca05cc2811bf102be50b800d147500d63d8810900860614057816302160e043f4825d07e60f2401a819d03520fac1fb825f03da392c0ad81da806b09741e083c907e61bdc03780b9054a071c116815b02ce00d4727410b808601bc3fd8163015e1ebc3da87b10212010c3f587dd0486086c1f9810b0caa176437b86ed030a06dc13593d503962574246809b04ea05bc0ef802a84eb100403786251dc614a431a835a84d70c3c12fc40100de08bc19e424380de0fec1e0821b21864d8415281cb24c5086e03787c1017100d640883510ac200d20b1c7b10212055e2fd8400821710040c283b8815f02bc02181090f621ed43d7824302160fec200818500de17ec274825d02ae19541f594670df260c425b84bd06b6))))) (q (q (q (ReplayFast.packedGroup 6 0x41521bac0351aa10d8e01a8d4e86bb00d47c54359806a3c721abc03519b10d5601a8c8486a300d46a3434f806a336a1a0c035190d0cfe01a83e4865b00d41f1432b806a4252194c0351c010c9e01a909e864b00d4833431f806a403a18ec0351cf10c6601a8d82862f00d471d4313806a3f92181c0351bfd0c0601a8eae85fb00d47a442f5806a36e2176c03520c90b9e01a8f7a85c300d476542d5806a3aa2164c0351c410b1e01a83e6857f00d41ef42b1806a40e214ec03520650a3601a8eb6850700d47ae4279806a3ffa12ac0351cbd091e01a903a848b00d46cb4235806a3b02119c0351d3908a601a8e6a839f00d46f741818e3e001a0aec76f003d04a61158094820700d44c440578bea1bac8bf404189a65c2a00fc7f3006a010417987e11e46007a020c035003e01043ec8f22808300d4081804100ae057c6a087f50c8e49b40748d908207007c01a87e11e4503fe01a8f8e80af1fd402b401f8fea010400f8872817700d487c401f806a010405d814902b61ddc01a87f50a0e007c7c740bb806a1fd402090ef02a6059ca60801f803e45dc2b0854f2e0e2f0a04ac03521dd015e4398041806a015c0208103122a0574034c0351e45010601a80ff012a1ccc1798069008202ec07780f502061fcc3c587ad0f664f540db932b0f7a04a44c581cf262102ee3c580350082041439982f301ea034408187f3006a08bc46b91771446041c4328bca808300d408180410f16020c0ae4041806a010439987d901fe025417980f50206191c3c5876509d25e5440380bb02de089c92395310e9613d418589b2808300d439987d901fe025417980f701ea040c3238041047e1d94349878b2f2a02ec0c0404186d61f6407b80f50206191c0db8693008206063f9877c808300d408188010106010207fc76f006a1ccc17980ff01ea040c3f9822d029605768bb8bcc81ff00d40db80950e660bcc07b80ef01ea040c32386550d2a1fcc02083eb02ba081411785f92656020c791979509d20e2c3ec896707123fc492384f5135203fc504823301c23c9a0aec1030fe601040a5c03511ad042683c907f0eae420204ac94d0129019e24585d900ce1b7a04ac0350f8a1ccc17980f501a2040c32380950b22078c1f29247080e042401a873305e602540f187c502060f940db80f70036201419d842d006a052c323873305e602540f187c50b2203d408195290c4a13e42d284f5248e05143b697e700821d2c11980e107f23c9a0a5c0350f8a02540f183e5080e1ccc17986470b22491c07a810302961fcc117414b806a0344084c10911ae25f48bb8a23168e2f1c11481d30ff9025601a81450eda1ccc17980f50206025490a814b044e235c4be810722ee288c5a391b71791052e01a81450e660bcc0db87bd01ea040c0a587b32de20c720a5c035028a02543e29841020610b2074c757000d038601a91fa812b00d43e281e1029501a601a80578e660bcc028c10301ea0c72020c97d22ee01cc5e540398d3e0a0c8bc4037a9b661646fa400180021adc0ca839104a9000eac38002806700d472b82c91ffd001e0218007006628ec003803322f9002601c9314800f010c01a80571d9a00247018815000e426a004c035006e428402b8ecd01c239f409e982b212d001e01a80571d9a00dc850982b006a015c766805900a2404c0348037214202540708e7d212e3e4c064908902ba3fa41798039262a542c42f8867076e21ac422882720d20df413c84910082001c00490910652011c82c8029066a0cec5dd855f001a03a20aec0330301015e01a809501c239f402890130066015c09b8e0302ba060614f831c82bb00d473e80331fd20bcc01c8069063a0a9484d9069048a217c435849125da42241ba837920b20f4421340e1806a0b1c01b90a118c240dc028901305ea422406482f71d9901062af804080d300cca0f4051806a00dc85080332a36380c02182bf00a203840348ecd026e39f47c98035006e4284a8d8e03006603840348ecd00a63fa4b9b909b0d3e0c7413e815d045e06b40c0848f093642f42c2415d8a7e2b52034c0350db646f429782f280a300d402180372142546c70186db0066355c6ac9097027a04ec73e8ecd1f2637f4031913d226e532484d849d00a21994b844051806a425c019822f26a2159cbaf800d163100de01b8051057e0b4a028c035006e40dc0ae8293051900de01b827d02b900de01b8069057e0142034c0350d921b0c14e4051806a00dc02882472135014601a8103006e01a417980c70562380c11a8fe90066355c6ac869f13da217c434886b11321ba4247849b21220b542c284fd09e601441708d7706190b8601a82031f25014601a80c70066355c6ac906d2cc6014480992ed06060dd484483d708490b56170823480d300d41588e03046a00dc7f482bf00d20b5c434903711320be4809913721361a7c36182d50dd10b8629f8ad685ab00d4019849b295e424215fc04301290ac601a8037008600cc18e829920260be418189df206d0576021815c853b426c89b9012851b0be48094279806a09e47f44245806a41a47f4824504f30d647904247a26e404c01a8247006d08d601b8235006a44dc80982479f2603241819088846b00d485d4069806a27b4123909b05aa424201bc03500d23b34146803680d300d40348e03006e3b3402182350532) (q (ReplayFast.packedGroup 6 0x1ad420084f70b7e11ec39b8851094a1fb405d887f047a1c2427541338266185c30e86b5097e142420081e30e4e23840ae41e388f61ad40998195129e10cc0f887550a5a075637b825e82d753c40a9815d1c16253cb68859d04bd04ce35a84bf08d213dc23d823904c20a840ea850d02d60654b6881e3018a19248c981f31c82256c09941e383c60d82258c13b026e0c720f1c293047205a40f190e1040207743d441e38542075414982390b1e1c1c0f1842b09611c1e015806b1c81163e14982a103ca464cc1685d50f9e1094258450d854207543f091928803186c30a84008177196c05d887e89d7171c2c784eb099512fe23d86b50fae625439c94f727521c1c21993dd0fe61b3223dc6b50a1a27e423d85e9312a23cc42e885b0fce12fc3d18c531236211432882ae8993132417d46cd86a6166c2a2849b8d9a00345954463897e100e32383e685770aec23144018c4622121ffc40307fe126c1a043f186aa0fc424d8400908f15e43f9989481fb191c07e83e687f71f1433f43f785ea0a0424d83f685070b8424d83fa846708cc17f8282908b056c0ac82f50b6a211c003815f01fe1d5c1408f991089211e4f48845873e0a2c173483d9f3212f224ac0ff07ee125414047cf8f9e0e5a387c1a30e1d20de0ac814f02ca0584187812901fe223c371839a906b1cf40a848298c360c32413d12b05f5024e04982fa904b0b9428a48238b221e72410d1bf264d200624082fa8e6f45f440047258bde0bea1f4c3e90e6e159c3924603856a0acc301481b84fa205609a81fc8d8f1c9403b86c68de31bc40068ad0902304f4164480994be00343634585965e003437d40af815e1612402c15905e51eee2f78481295a1eea0bcc21d2ca1010e02181788617010c1854129808604a20c1c0430305022e021808a846f010c11b403d808600f20c6c043031905d60218174820f010c0834801808628ea3fec04316051fee021897c87eb010c1fa47f980862492220c0430881110e021844287d3010c1f4435380860d4a3fbc04312a506e602181b88feb010ca8e47f1808623922cdc0430b351fb602195288fd7010c4b547e9808626823f2c04313191f7e0218fa68927010c24947dd808628623eac0431761118e02184628fa3010c73047cb8086548a005c0430015115602184548f93010c46047c18086586a3dfc0431a151e7e021951e845b010c116422b808608aa113c043044d1e6602189508efb010c5f94779808630e23bbc04318651dd60218bc48e6f010c61a4725808628d2391c04316151bf60218bc68df7010c62046f980862ab2378c04316ad1b760218bea8d9b010c61e46c98086311a363c04315551b160218a988d87010c55846c180863032352c04315451a760218b0e8d2f010c588467f80861fea33ac04313ad10ae021842a8ce3010c537442d808610b2330c0431799197e0218c488cbb010c60940dda0a60a3c06e465b915e18a440b887e8c9317d4c044635847657ec2e187408c53162c01388388c4f010c3cc8b108c0b010c99745ff81460bea2fec7630ed20dba2f1c57f0b93131c17d45b9814e0bea2d9d2c705f507de0e9862f280e07dc2d985b9288a196a2e2c4d30b7b4f7417d45298c7e60ca235d2c3260902ae2b580ab060510a626f871d29c2001a20ac74307bd103638e800687b3103420a42fb85f614a2138c429065e0f64199846b04e110a621491b2875f171c30c8ce5075e3582294c043186108be021822e8183030c06080270a5116d60218ae5001a2e122d8c0430aa62c2a10ac04304290d160d0819b068916ae0af85a582b603fa04ac1670129167621981f107361d5437b852c8b2b066c0e542ef8086309c2ad856105dd0e6e021839a884b010c2124585a0e241dc2738e70875f032429b4115875e21fa06bc23902d61d2c8b080d7022907b62d6873b06ed00d601a81ec8aff00d4626418d806a063210ac035042903e601a80f88aa300d437d4549806a3b0a0f8c03503e103ce01a80f28a8700d4475452f806a421a0ccc0350331001601a80048a5b00d47f34529806a23d228fc0351b3505de01a81768a3700d44b7450f806a3642285c0351a81141e01a89488a0b00d440244fb806a3ed2278c035114d139601a87be889f00d422744e3806a35ca270c0351abd022601a8088899b00d485444c1806a154225ec0350fbd06c601a81b087df00d41f744b7806a3732258c0351b4d129601a8f56892300d4801448d806a4372235c0350d8d118601a969e88bf00d4ad3445d806a37da22bc0351185115601a926c88a700d46944451806a2af2226c0353045112e01a97d6888f00d4c034445806a433a21fc0352d3910de01a9504810700d40414433806a5302217c0352945109e01a923e884700d488441eb806a07aa20ec0351cad106601a8fbc881300d46804405806a39ea201c0351aa9100601a8d5287ff00d46a643fd806a39da1fdc0351d8d0fe601a903087ef00d47c643f3806a423a1f8c0351a950f9e01a87f087cb00d476443e3806a424a1efc03521310f3e01a8e04879b00d484e43cb806a39fa1e4c0351d9d0f1601a908a878700d483543c1806a3e521dfc03519fd0ef601a8fea877700d47e443b9806a3f8a179c03505e50e7e01a8f34873b00d46e54393806a38ba1c8c0351e0d0e2e01a8eea870300d482b437d806a) (ReplayFast.packedGroup 6 0x158c2ac859a81db1cdc1f4855f001a03b42cd41498fce030432086470c1a0d8429f86cd03aa4f74abf95bd0292113a0eac2fb05de155c2cd40c183aa03440f987e7018207cc000816504f507ce3f381d501a21384000829f04bd06f60ad81bc83e3056400041d586c216ac18b8167063906c6216832f0855069e104820724bd06662b782fa82eb195c33f416b844a1cda0abc5e5034e4a7a099c66b0605040e2fb82fa81cf10fc0d840df8a72136421a8372812b1b4c367853a80ab0034529403b87ca0f7c182831e80670a8c3e4402d8c120bea001c09b00050006016800100763e64019403b80020154630803b012a037c0ad8360812b1aac040405586c2015400082df012a001c0ad815f0ea603fa04ac09500010156000805506c202560ad83c080ab0d84000814902b608ca01dc02d000200ce3fb85e28003000404a80e705aa040c1dd803305ee1062019c001005a039c019803b0bc61aac1df8409055500ce073800102060154019809505aa04dc09987368207015401980950002039c16a81370e6e0efc204803b0e2e0aa41668875121e05ac29f88470ebe1b840818157312905ae01d87090002039c1df8409005a178c0ab88ce81cf097c1b080e7007600b40b585e302ce1efc4238103312a1f9c1ab892e82d7039c01d83610382223c4388709012a00b4467870105361f9c4aa864d1f5e49ec0b382ad069e4a12081c02d0a0615dc17d83ff07e224bc33f40e782ea015401980950002040c09b8737058a00b41fc86a91b0e039c219813382ce114204ac03b29e20154000836102a6114202ac0d300a902063eb815d129d015639b8095006600b41fe85e3063a125c0ea82fa807700cc01680011b0e001c01d81330bc613844db84971166207c0b580550062147c02981750101015689b825f06c2107413e813500aa02020b5c007136e22cc40f8497059604f40b5851f226e097c20c827d196105ae350817501cd04ce00080c183320d8204ac167062d00ee1fe82cb07710006060802d00020d8401d85e309f60a842da403b8a7e090401d871700020b4443a890f018210740aa82c9060a1d6a000c033018200ec000803d005a178c04a836102aa0a0a04ac6b705f60d840aa8577060253dc3eb828d05f20f22000c03300761adc060802d026e1cdc00080950bc6059c09982fb0aee1f5c17e830505ee0ac2099c737005a04cc2f14095807a00ea000c03b0d6e4514a7b87e7000100ee01980c1005a025400385e3007604cc1b0403b80760fcc1b082fb0ae21d443a583e280770bec1b0813502aa15c40b5803b1166207c0f882e106020a2465841f1807622cc40f979302eb09f412f416b880a1d443a583ca8267059c1fb410182ce037a060c29304bd00ce1b080c10a3615240168033007a178a060c0c10e1204cc08088ce8267030401685e306c2211c33f810186820d540ab40c186c20c64003802d018200cc2f140c185960e7404ac2a104bd00ce0b382f4806304ec408402f860612c41f2402d86c200b4017804b02be056c018873d106a00cc3578a4b09f22562018c02f02b6057c01680311f32111c63080de806300c433f4033800e111c630850b0eae143a018c02f108a05240af802d000e00cc01887e3012a119c0ae88430f62111a04ac04b005a040498e82af018100ce30f87c312aa082c0ae850b06a60ada018c04b08060f9c080864529a2292c23a86790cf6111cade8748805f00b40178031006601f4003809508060f9c15b860d0c8a05ac22f87510266113c00893b329a105ae52583b1240a004427084ab089e14d41a9407d8ffe013435e82a129a20f9c3e186490a4100ce3f980318cfe00b4003871f0e420aec328863f2f1e15e428b8f090c32223c179852f0ffe0a8441a8175088e19a48bf90f4805f00b401782f3000e00c40998199126d00c63a887b108bd00be01680070e3e1c840b582bb115e1ffc150802f006600c42234033915e24dc018c577043d00be3ff827d115e0d9c1508293009a00b4003871f0e4205ac15d8135005e152422e8033036600c402a807d30b220649e4880f0aee0df43ab838082d71ae4016816b115e1ffc02682a10f2e53449e4914d0aee59b40f1c74b088d05ae3ec816a8333059c13a416b805a1fcc17980070fc6115422f84e30ea216d415395e902670f2c16583bc812b25541794089812a10ca016c089242a00b2079c23902d220d437a839a817726a400687de811300b4c4a847109fe1ad44a780f308f602ec28d83cf04c20a8404440bb805a625423282fb08e213fc35a893d01e611ec0998fd3017504ce099985904c904ce219849d0a5903ce01686b529ee119427b84ff032a1f9ca78858b125e194449786e307360dd2016c47b0d6a00b441c847908e6004427f81c101770bec219815d0a3612744a7852d03e22a4c2a180bb01e609e4162841c81e70be412a8391027a128c35387b1048d02ee1dd82f9083100b623d86b5017613fc25996bf275200b4079836102ce0e7a079d89529ee146c296848f0d3e0a3c079839306c204d40aa81030fc2014c0cc835f049103ce296851b312a123c07982c502661f841234133858a0a3cbdc8867103a5e4c146815506c102ee25f813304be02ec23d86b50a12100432d816b21ae13dc2df818d080208f43848195216a21c427587e1250a173c8c940bb8a12))) (q (ReplayFast.packedGroup 6 0x5cc08380290216051c21685f100ca19440a0873725221e1411280a32772182c0a885b52bf609a44154141820e042c01481730fca051c006880b25761de442c863f0aea232c418891302821becbb5881482e700a43f281070052051c032800d030a055e1d986c880cb00a40858107001a05cc17d80650d8600342f28157107e50a40e040658216195c1e3806482e7042c31e8107005205dc32b834b001a10b40a38173037e054c0858177001a00a431e81070cae0d2c216814702e606fc33581d50e964b6c240870d02c260b20eac00d021600a42168107028e43543ef83c4837f089c1e381f082e755f40b941778fe6042a0b9ce0b0fbe1d2c09787dd1da5055e42b92bb0fc9051e20d87e48053042c01481378fe60fd2014c1370e6e042c083863b02ee064c0ea802905f615940fc8077001a1b242c2817b105a0d940ab87791082116c31f856b09a620c497185128053075409b873702ee18ec0858107001a17bc01486c90ef207cc38e8f010abe16142b78481037e58b44889395289900a60ea81370e6e05dc08581070aea00a431d800d0d9219740bd81bf10c500a63e68657069617bc2ba81f1258e18fc31d800d03c219d436481bf119220bc48881410b0a435c26996d1040e082409393b30e32051c19f831b02e611a401441bf82f6177c0c9883f11aa06fc1b2929f0b6a01b4bb441d583aa042a0f9c737001a1de438e8f010abe036c2c281fd0ade1bdc8d587bb1d1507563e68657069607520f8c00d0cc1075600681c19b1219820dec56512e9061e006865c830b00343614177801a1b0cbf3810a826f042c09b82210af62614a2f800d0fbe1d2c2c2800d180a1de209bc10b130a517c32b800d05f61f7c3f985f107ea124c2c2847f0a961fe43bc871d174222ec364845b0c7a4482085c10b02530034313411580020c3a085c7e5020e042c26f841b03a6003432f9413199a21f45cf82fa8217003432f8779257647244bb4107801a1df2080c57505f503f62a78743022e07da079c0f31b0a04e46cc40f3827604f471140e19da23a0c09b8e068073525401c40d5a42a4ea2058c0e106b1029e02380a70d7248548a640a78162035405180a681ab035405840ed80d203668bb866081ab169c9a540a7814e07f2058cdf5008e01b422d806b01aa03640589215229a11d41b486790cf619f435c80ed01e61cdc03487fb020e45dc4bd8775137a157c55240f3900a56f415987ef0bf61fec8bb8d2112f61dd437e85990a8a1d0c79340ed81da058495780a50b6a20140a782c11a92111430681f3030903b639b947f05e603f4117833d0ff645dc07680f281fb1234328864109de111441440f3a5461dd2058c0d901aa011c035881701e611dc98e934b098212342c586450f8a02c418798570a560c3417940b1808e11dc33d8d1901620b0440240f381aa011c079914d0f2a0dca079c4b901b237d42d18a1f0f86035a06cd3fb030e37d42f4806b0e5e036206acdf500d61af49d48ba30bd2035406cc72901af1e2429040d59746011c35e94d1275237d43c485e907ce1f0c29040cb8fb63c42061c2010185025e27f96be810314048a6406b86c2020404b806b019606f429740cb8102025c08040898c921eda040c097010202240ae40c38406081411140818102022661d80008103025c040806b0fe6030c0448c530b4902260358081012e1fcc04480c3b126160421940c18b961a4204bc06b06c216ac06089550186000444781c1019616fc38494f104be0d8411e816502c20a7c05280a10cda20dc32a8957012d030e12f836100d600040b2829f09c102061b0808102ca0002040c3610102030c0a780008187223c371408181020d840af815b00d603fa040c36104be01ac04082a1011102061b0825f010215b42b8815502ca059c2b980c305e6216c3f0810b0252136c06a804f242a58fa06ac1a30d2a196430240c386c202040b381550ada09ac11c885d11e61adc3eb80cd2f5a17042e98d048103097c0358433053e0002035c23305f601ac2b2873680d701ac11987f303a901f62c4877680d714fc0358467010201f442180c303e205dc22f40c38a7e01ac233807d01fa08cc06080d70a2a097462a407d810214fc035823305f60574061829f01aa056c1bd823301ae01f206ac15d05f603042bf8f1101ae0f9a061c15d0ffe14942f140818a7e01ac233808102ba0a847cc80d481031ec407e406b8fe601ac39682330a7e030406c839b0ca603cc06180412dda18747e98c67010103cea78803d02b901ae39680c1080201aa06cc0c10e5a1002035c7e100d5035e41c8797115d030e77184d32e2101ae0358001046614fc0ac80c30fe60e6a061c653022a1932035c0c10c3a185c0358c3b125e0572035c0c300d607040ae406b8186188439682330a7e0304035815b28c60cc406c8745120a0a44907839a80d71c9c06186210c2e1874396821f046614fc0608faf107222bc02687ff052603643a280f32d82054c1cd806b2166035c191876b00ce0332061c6210c2e187406082330a7e031406180cb21c22c340b4815d12521fcc115423386c2097c0528000843f08e411e815c82931c8c2a7869c818318343238641018214fc0a486cd03aa55fc240814f30aa097a0f9d57f0d990526322864702924ea4060853f0c821cdc0f982fb10a20a7c15084c683e7) (q (ReplayFast.packedGroup 6 0x54c39b416182c21cda0b2c1650e6d05660ac87368403088439b41ff861e1cda08fc11f0e6d048609087368247048c39b411b82361cda075c0eb0e6d03c6078873683fb086439b411d823a1cda0a6c14d0e6d053e0a7873683f70f4430141f98b9a1e820fbc21f0b51035e2f580d681bb01b406e41ed852e07b20f9c599093107c60d7846281cb1d8c07241eb847a0ae2040c04b010100d60358034832b01ac0ca41e980d6224a0edc06b09e10756035894e83a706bc8a7414580d605120e0c06b312906fe03584e4837b01ac49e41bb80d61ca20d7c06b0e6502b624780ac8357123c2c141a5891e11ca0cbc48f08f1064626582fa830f130c17d4185898a0bea0bdc46d05f505de2b482fa82eb12cc17d4173896a0bea0abc46505f5054623482fa828f15dc17d41418ae20bea04cc09905f504ce25682fa825f12a417d40a5814a0bea04fc09f05f504a637782fa824f1bac17d4125895e0bea08ac4bb05f5023604682fa8123024417d409d813a0bea089c5e905f5043624282fa820b120c17d40fd8bea0bea06fc1b701990036362800d14b1015602a867081b71be40068a6081671b740068afc815745643bc40a1834a1b0a039c4110ef9015e4bf865c80871e64006894a8053087c3b04027800e0bcc3a882a1065100160398043001a197c0ba862f0142074c02180270052001439b822d021a159c972877b286d0016035805711ba48540068779005202840d086c9000a33d417d4005804e00a400687d3127e19843b68005085619ba050c043001a197c00680ab014206148d688ef0cc221241c140ab804e003418592890d850286014832f01421e2c1b740a18cfe010e3f980a10086009c00687f507ea01cc36183b31b021b22050c1370052010c1db80270856192c190800d0fea19441f08351112a1c6c88b980b0fca406439b40438fe6009c3f28043032e015c0c38029065e15cc050846125f2492c50e95e90a6902860558029004e028400684070d8619942cb8156815700a4197802703a615cc328983312c6182c306860f0c2258842f887a7065a0b1c3c780ab071e57a4446868d0e125fc422340ab8c1a1b8c08287a7072e062c2ea85350e7e182c2038389085607fc1848506814315cc32881a10be60894c0581132ca2182ca25925f03620f52021c197008601ce01387e48087015c39b83f5004e00a400681d3021a010c2f98187065e561c33a8073080e202c0fd877910aa15ac42488610f4e0f54406878f1c221dc4138858d04de07aa039c32f143a492c97c84612e7657a429e404380ae1cdc013800d044e010c352910b2b5216cc3604043804e089c39b802900e6028406d81fd008618c2039c63f0ad660ca02bc0570b09009e02b800d004e1bea024c1a90e7a4c24153830f070e09b44094027804e04a46c483ea804f00a409483eb00e6075ca2f87370352195400685f10f4e1fcc8da83f5004e0bec2b280b30156182c31f85d901fa11f42ee80490eda476433286e1041e041406f86c72531037e06d8592816704a4a2f873700520fac01382fb0fe60fd48da81a90f4e56042f8807303ae15ac07e866b27f2083c09380b30b221ee4024876d0356000412b83728093003402486c1101205ec23540ab8252517c39b802907d6009c17d856503521e9cac085f100e61954055821701be101c0d783af06e2042cb8485388217187c26c81e8815704a401483eb306646d4039812501561c4c388874d273d037e17d856503521e9cac08655042e101c1d783712e12037a055c12928be1cdc01483eb004e0bec2b287a70be206a432a8209096e14cc1b185d8804f06a43d395810be215bc969860b0b221864013983327ba434409281a706e653ec3d885d080e704a401481d702520784308945f0e6e0fac03983f5015660cc2b5810b1b1203f2085c8bf101205ec1c540fd801a317c7198314815704a407e800d03c201cc1fa87c105f6517c39b856503a20fac45f967303fa1b0c48a80770eda02ac09981912312317a07ec6210c2222e4abe40738fe604a202bc05700e603f43f241078dee0bea02bc00d00ae197a05cc7cd0cfd01be17d857b0e6d015e014806f00ae1514083857b05f61d0c2a088c5121a5c842da980b0cae00343f983f50ff20bc405c41078a3a1d2c02b8545082902e6014800d0d86197492991b50fc901be39b854700af147400687df0e9601bc02b81350aa60444097963080af1fcc050851d001a1f7c3a587370af218fc32b80293066041c0dd8963021603d405c816105ca015c788833304cd042e0b0800081730c3c2da83c3077a058414583ce804b009405c8dd3050a3f7205cc27f0171041e05087370af2147400687df0e960bec2a583de8147152c856406f814201bc4c2873680df003401480a100de0bec2a581a90a3a1d2c3ef81112d96250c46386e10be21e9c8d487f323b20fd43b69305014619ac8d7865c814719446b881db0b0d01be0d4851d0e961f7c31f86510aea5e842f792c70e6e154c0888d711db20d840ed8439040660543d3806f0bb20e5413387690a610286006877880cb028439b40298052042c083842d028e019417d80a3037a1cda051c1730146028408a40a382e6042c1128107005210b40a3800d014659442b987df0e963e72051c1070052042c0a3842d0be216d41348173044a1944305852280cb) (ReplayFast.packedGroup 6 0x20c3fd4045800a1fec117834c80534ec41164021820617b40cb40138c8e06bc035815d00260114014813b19760084128819705c6076a010c647035e0574014813b004100a6009815d0c8e06bc014961711fe14642da84d30dce1ec405d874b079900a60ae86bb008a004c035824f032e00a432381af0fe606ac269817d0a3101162f5815d0f1206fc7ba87c30d7a23fc1508520805301ac0ff401381fa05740d7806b036e004c01a81bf02761f0c01482510bb500a632381af02ba008665d806b04c623fc17189fc80271f640bb81af036e004c20f874b2e89004e3d8815d020a004c02680450991004e08287b10f5a05dc0ae95c905260b6a005c00b01fa00843ec800b028e1fcc0358067003e02a404f8013005213d4b8984e901ee1d943f781b706761ef408683d1059e07ec02e86ad0991027e054806b00421d94033801f0fde002c0a38647035e146426a80e502da0304a72838d102a027c1538129060d03960d786470152146426a86130c32008400581b701ca041420f40e58f5a1762060c1b702da170ca7240a98fe6019c00f80210fb2002c0bb806b02a21ae4279812f02e61eb4054971303f613a2054c00500d61d9400f87ef0c8e06dc3ce80a901820f44a7e87eb0176359a060c0052f2a09c410a87fa815318949b181e680cf002c0108647035e06dc06080e500ce32ec28c80f92b9204bc0b9861702de201ca72828f0b19019e06080e500421aec0058177028e1d940db861309e6135406681050f5a1ec43a585d909921b7c0338345008a0a5405440f981ca008435d87d900161d9432381af00d606dc65d85190c4a572409781750b9e0a4c16994fd2e8a2582072c647035e18643148518818305f401040298caa08b41a7401381ee03bc0db861d0c2e05bca7287bd0f4e0982005c0210c8e06bc0db800b0c4205bc40394e503ca0f6c1e9801f197657242c6826d059d002e010800b0f8a1f0c072400b804200a43c480050ff6008427986b90eca1fcc035819700260134023880729ca007c138821507a2149cab880c103521eac005402980421fcc32381af00d61e1c01486192e2613a428c80f501ee07ec07c822d06ad00a601087b10fe63b8c0d5806b02ce07fc3a580bb0b6a1b9c7d94021800a01ac0db8035028a0d1c00987fb005203f4010864903b60b8c0344029836e00d40a2834702da06bc0df8615068613a403580290f4e1764092812f020a076c0f882e30d7d00a632381af23f206dc01a8145068e05b4009834309d212343f9806b004200a40cb81db035603d2010c0050ff6004c010801b06121ac4034430980d60c2412886bd0b6a076c07a80ad00f21b9c1944309837e1f0c0a282c1003d0ba62118326813b027417441c38baa070c0c8430585ae0b8c0ae410f821e04d2180c1990abe03fa17ec4d325b21cc42898047032d0bee392818485f30804336860d024614dc2ea883a85e302a40c842e9812200aa12cc66d01fe1594392413d8f1601ac0df83730f86096425385208277183430f83e681e7159440a80f3020e0bc2079c0f301a60b5c1748815027604f417c82fb0ea61d5417f904685f738643ab8e1685f30a6c6ea8deb05ee3782178c0f305e21d4c3aa82e91db50bc60798edd0eae0ba476f413d81e604f4165881501a60a6417482d705e21d5c81082f720910bc681182f7209504f607987530eaa04f4174c0d305d504f640a80d305320a9416b901f05ee411a079c13d01e60ba409c82f10ea61d5417c82cb1d1d0be640a80d305320b641528e5905ee3992178c139102a034c14c82a51cb63a443ab82f71d260b6473342e98a7e001409e80f30abe0bc4715881501a60a7c13e82a51d5a3b743ab869f1dbe25c416c82e885e304f407987530eaa0bc41658eda85e31d5429f813d01e62054069829905b20a9417482f91d6104f629f813d0276450440a80d30ea61d547148e2705b20a6c70f82f91c3903ce17887530eaa0bec09c8d8d1b16205406982d9053603cc17b8d7c85f71d543a98d9f1b3a205406982d9053603cc17c8d9285e3363c09c8da0848b0c6409c824481e735fc09c8d9481c303cc07042ef8aca041a170c22d044e1c949d7819085bf3b4481e82f7202d0b76082819085ab1adc0ca82dc85a313fc63742cd8d9e08c2165c2a510290b2611886d30d9e4c6a162c5290cfd0aee0868ff103210ae635c81970f22036215bc00512e107260cd81c885633fc427642af800a1faa156c45305530afc02b4291800a1dca0c2c80102820612147c7a7230a2a0a146c3a915a50a1635a81d4814f061c053819084c3170c130428389a6091a13fc06f0e7909ee061983884f33fc42ec80ad026509d640081410a7509c62fc92c084df05ac10f8b7484d701ac07a81d284d3046c3874267823600aa132c6b9032d098608685d884bb0eb42078e9704d223ec12a42579002064212ac3a3032601d495542498322292c0c24247900214da09ac135312102b609a80ac848304d482641ab826a06aa054c135015108ce09a8580825b04d4096422d826a08b2117c135045d089e09a8226844b04d4428416982d21cda0a3c1470e6d05060a087368133026439b40a5814a1cda046c08d0e6d08862ff873681eb03d439b421f8af21cda10cc56d0e6d081e2b9873682cf059c39b415b82b61cda0aac1550e6d057e0af873682a7)))) (q (q (ReplayFast.packedGroup 6 0x16c03987e52cee07444a381292bf6402202dc801102e1e9c3278d6b024e170c085811d0a6d0156002824d0b6a0034569801980aa0392006c55f0155001600286bd011a093440b8629035200342da80e5003201561d680a08033006456982e501d1006607a81010b6618fc192812705ca054c15582bd0aa100360468005035216cc02680e5049a16d40508075075a2b4c0e782e3031208a409c8234800b0234045805b01ea0234006824d102e013435e862904720b941698019000a192402a8089019606d421582ac811310ac3d2873b055a135433f81e703ed015602686bd0122135c135867e800b015c0268239031602242e184d7013a033c0a78155023a03fc002838b05ce0bd49f181b300a9027602686bd1e1202460c3814681131094148835c80330b4c02d80f5009a08e400c869503be046cb7b4019849a016c00680f505ca027411c804d00321af404480910056047c19c81870209022640b80890197013431484ce8113013435e8088813b175c04e81551e1206e4108409d847201340dc855c80330064134409186ce4c42046c2e30472013404e80cb0352024411081730d7a008412688170c5202340ce827923961cec061872b09aa3c44312408d819606a411080cd045a032c0d48173011a135c0e982c4819b1af402681870196027435e800d102e18a411c81730b6604cc0bc8d270f4a03342fe875d05c63c42066c81704721eb41b787670eba033426a86250a2e03bc0f340cb813a0034065813d009a1af40c386bd009a0084137862904720404aca92c1102e466414884250b2a067c34980e1220a00aa09ec2e301961af40268187020205f2065c14d03521af402680210472032c3b18595038e072c0cf819d0f7a08b40a38f110386049c3ae40cb829a06a411c813d0bae067c0cd87bd0cfe032c0ba8376827b19fc35e804d004208e409e414d85c606a404e86bd009a0084314805f102e08e42ca802b09ae189406281df020a08b42484105828e041204ec6470c7e19fa046c6bd009a00840e4808c801b093440a800c811b1af40268021047200ac0cf81cd013a49040cb405b849a2052006c08d001a093440b804d0d7a18a411c85b500b613fc0a384fd09e6086410f8165032e189450f81e10b1a0fd40a6822b05ea01ec07c80fb0c5a1e020a6c04d0d7a008402fc19f0395016e07a800d049a205c02686bd04720b94169805b1e120b1c02f8169065e053431f8643032e0434045804d0d7a18a40bf414d9e120b1c19783370472013402f88170d7a18a43c9848b029a05fe0109582829b3c240b4808b04021f22046c15501ea0234082c2e51e110236006804d04720234169833f0a0a0cd413381b0811b047c16987c880bf1414b7b817e80b705940468817009a1af411c81050b1a016c02f814c820b01340068104829b03d411c8f090e562592046c00d009a1af411c8197011a1634082c0f5047205840a782d30f925bdc121400d849a205c02686bd0c5208e43078623054606a40ab8105037e03d40a38f1105aa0fec2d9872504de16d43a781270bb2064415d818b00da0534b7b802b0b860cd415f840701ca07b41d683a1001907b605092ab0bbe03b20dfc1bf0d7a08e415181a9020a188c307824d102e013431483fb0b661c943a78127057617640e182f083d3159c2a9849a837f06a43e281010cfd06a635e804d030f61640cb417d85ca3c420bbc241020d0526011812c800b00140a4416f800a16c20b6c0052a89057600287fc828b00143194129800a1e0a092c0050da1038e00280e2821300143ea40fb800a45aa07cc00514c903b60028b3481cb001434b40c1800a2ce2028c6850cf2002c060879b0c8617ac3d280510dda5db40db80a903fe03b4a4d80ef01f21e7407d80e502ae061a072c56501c903ee34186790ca601044b2806180c231b207cc6d9088d03b6028800b015207fc342867901821e6c32186ed2eda06dc78485150a2e3fd4238815709ae1594072821b088d039600285eb0f4a06dc3ce95110c660f92060c0c10a2a19e485380ec818301443428683036e16b4341867901da3c6c29040ad904600aa041c7250bce065a028c00500a2145447f87fb0b6a020c05682e90dce041407e8191102a058419e40ad81061e942da800b00a2145447f86850cf206dcbb6879b0b3e190c23881570a2e184c26b863500fe3fc405682b100560584c0e4083800a1b4c3d287fb00a2145447f86850cf2002c07285170c26135c034879b08e235ac060808281cb1a1433c800b0c861e6c034405180160144054c18107e9027e2b280b0803f01ac18240139db23b543a88ed68017002c3f9806b0f9a004c00f81ff000a1fec11780ff0ace1a744b98a6503e62482033c56500bb08bc07f401f800a004c00f8787242a1fec00587f30c8e06bc03581b727aa17e402e861f09aa115420f8067013e02c42b281fe813f01ac127819705c607a2033c5b905b9017690a8647035e01ac0e9851101ee1ef40cb819b006b16e48cc401f800a1fec00587f3035e01ac0db8035028a06fc09d87c304d616b402e82c3003d0176002822f01fe159c59c401f83da09442fd4013800a16d43fd800b0fe6191c0d7801303d2032c96c88ff08aa1d2c0588149074e02ec0844013801606bc009961711fe03ec0df401380d60b5c00f400b80d6004c169800b000a) (q (ReplayFast.packedGroup 6 0xa403e82310daa020412f8105097a16d2008c07d0102004402682a505921aac3578514809b004403e8081011614547fa86af032e0134074408b802201f4355810f0591004600885e3002201f40b084948023134c03e80810022053c02385370b82174c0458ff504ca1eda045c07d0022022c0ff85b50dce053cb76951b05b21132045c08b029e5bb4023807d0102033c1428ff4819f0994061408b87da0012008c01101be1ad406784d30096042c0ea81ff0b6a5464045410b810205a4329931b0b8217542e3810b021f00040ff410b8b6a5e2c04540df810200440b4811d00fa3fd406f8197009a111c04084d30096043a06fc08102d219e433d86bd05e6200c0ff85b5227a022a008c15300221af400096ed09a6012c06f40118102042c7fa81532dda134c025807d032e0044026810f889e037a085c1532dda134c02586b503aa001406fc1ff0b6a546403f40cf8002001204bc2010a5101f603e81610b66033a03ec0970b8a02ec0678097010201f408281ff01bd0416002882481bf1c942da80df01d31ec406140df83220b747fd80dd821a09da067c67f04d6002c0d780cb8f1604ea052c2b500ad025e04b874a80b304acb7386cf0842440402c8514812f01f40ff85b5050653ec07e8185000a12f203ec07d04bd020607a8159000101f6052800080df182c30c851280b3001417940518566015a025c489024214da022cff1026900de343842a80531abc01b81151bea01441184027804e00a40cc874b004e00a40ba80450cd6012614080cb000d0116014866b00521fcc35a8045004e00a408086512be21cd438280490cc61892024c02700520404aea82d905d601bc40a819902e60014025817b0922544400d820d03c20ab402483488097009c01482eb00de06640b98097001e00440968490808b00a401381990cd602ec3a58cec8053009c0b98059008a00a40b981c6808b03940678059045e0d7402280cf004e05cc0ba807d000a0164025853f0102035e05083a300e5020611781cf1f063ccc7c2843b01021a644f6889b01f21fa44348887032622641c286e8808b009c0b9817500fa16d400282a700b20e1c09f8044819f009c002805900960394117834f0862101c0678183218652442e590e705e607ac0bd81510186052c26e80d906d6058c9b140cfa35e0422048d1af00ad020641080a080c31a54030404b8102009c02c817300964ec4117404b80961f8433f404b80fa16d4002804a8103009c04084ff0d6a01f402c812f000a16d411680cf012e003c0088c6d012244cc02540cf82ea19fc35a81bb01ad024638197ac8037031400d81dd18d9020627f823300b101f640d805980b2009c0b9817502ce00140ff808b0b69016602c805b800a030a02cc1ff02ce009c0a38173000a1ae406e914d0102003c0088059038e1f8413b827305e61a0c16091af042a1e2c06c405984ee09cc34186852bde1e6c17987590581009e067816700b2009c0678029045d01660678027045a1954002804700fa258c06186b904ca16848938c6f0b160bcc279805b018e23b402c8203061a4c441ee809080b7011c0028027019e08bc06186b918de13cc03e912705e609942d0822d00b606aa061c06906e6036202dc58b12c60714023819d0caa2054047822301860f5c8fe860100b61d8c31c404b922a012a067c027000a052c06780d881bb485433f40cf8ede19fa045c0dd05e901f635a82d080b71ae41328c6f0f2e002a013c7f3004d015602c812c804f03941fa853f08b6009c10f820700aa31bc02381ff0b6a1b9c02d871d22aa587a02dc6e700fa5a5c3a184410a9a565440440558d6a1abc003871d00fa07fc2da812b0dce1d0c1e640278cd60084013804706d231bc31e85e70d7247e2025c33d01b1009e1fa8021004e001c38e80aa804f13341fa86510d6a57c439a8c6f034a1c1400780110096162c31e86250922484ca38876d2b2a078440480570c6e2b1a010c56b0e9602ec33583c0800b1af4026800511fe008402d808b00aa31bc27f8501043e0b4c14f8027019b01dc0504027804e19dc1e74055811614fc02d800500aa0364010810107ea039417280070e3a0a34404408b80b6022c909808b019a016c010804d0f621eb40678565014201dc087825a819f022c02d88350042033411386650d7a01340418651000a015447f86290472055c15d80c3225a033c14f8190819f20040fc84468117016c41a8021019a089c33286bd009a020c328800500aa23fc31482392752065c083808b0f5a3d64b9382bb26221d8c06192830055022e026800511fe1af40cb810700b64ea441a866501061484345872b0115033600281ff11fd032e3a883c0813b08ac07f4091845a195406186248043008402d408d81e600ba010c021000a23fc137808d0b7216cc08081072b2a0b82046c0210d7a01340cb923d004218fc35e804d011a065c002877f05ca022e17180510116145a046c00511fe19ac268408b89aa037a010c00511fe01349b9805b000a23fc35e804d18de00842dc81c7039619ac0e1405b800a19fc02ac00b01a9001602a800500b5015600293a9078e0152044c15301fd016e06a867e80ab001406a867f000a02ac12685b500322b4c2a28585000a4ea4126863d0b6a015411c86bd009a31bc06a83f50032039438e827f040201bc08988170c52) (ReplayFast.packedGroup 6 0x5e3c00f80210c7e134c289800500921b6c03080110aca018c16c983308920aa402e80b5055e01dc10e80a080c718fc0108049306600a400d84d30a26001400880610aca007c36d844900825e3c1da80c902120172030c01f00421c9412b405d8052008400d863f09a6144c002801f0022038402a85330e4a064202ac01b003e008400884df0aca428c741903d00763fba024c02900365e3c3958746808b0084008806700ba17140f4401b8036018a021c01f00420044a88814501e6004a012c0112fd21224636401b804200c431f801b16ea05e401480f7004a1d2c06484d321fa0104105870b00921a3c08740258e9600c4010801b0c7e05e401482e301de007c00884d3004a205463690e529e60a9a012c0290062008407780f721fa010424480252766039a012c03100220084141856521fa174c2ea801b0c7e05e401482d7004a546c1cc810105bd009601890fd0baa006c2f981ca803700c4328802901ee0084008801b003a14a401290fd2fd20a0c02085c10ba6171c2b2804500aa2b14181807700850156102870b2ae90096014802105d6007c0f1401d8c7e00840128010803700a400d806105c603bc00f8011102a0154153401b806218fc01482eb01de03dc01080112572006c33c8689090e020c05e931b0cda164436b879d044d006e018801b0b22258c05e401b80520bac01892b90ca203bc00f80210022006c05e801d18da14a410180cb1e0502f631f802901ee008400887b90049006e018801100520bac95c865100363c0c385806380520084175801f088d0186018865100520bac07780f7003e0084008823b1bfa018c05e8061257231b42c881dd1e0602fc065c70b088d02fe32886790106223202bc01f004216e44134025844e096200fc057003e008401280310c7e05e401fc109009225d2018c00b0cfd009601f8021002202fc06580250b6a034425e91370061032e01080110aca154c01f80bf0b6a161414185c529f620f427d40bf85de004202bc03f0042004402b85b5017e1b0c03a81cf07560e9406c87b10efa2ad42b3856502de197c2d982830b8a089ca7d81a6817f015c01f80110b6a02841d68075039d015e01f81070022159401080cd060500fe1658010806300bc0188244804b00840088f9905420894082401f8022007c2b281071029007e014801f05c6009406c881705ae0bac010829d05da0c4c1b180070dfe1a8c01f836d06fa1ab4125837905560c7a01fc01f047e0b8c01280d9007e1ef4010836306260bb416b829d102e1ec43da87af1fe2461455a83e505160bdc2da829b063d00960108024803f0084082801f004b1ec41ad401f803e03643d787b1052e042c39580110b5a205200fc0210022145400282f3102a02943578f111e1202fc08386ed01a6027c06c400b8042002c32381af003e032c28b4021804219fc00f8024806700cc02b411d876e0c2a001c00300ad046e3188056802f005c02b41158a4e015a073c0e700ad044e1f7805682130edc08441118d96015a087c67300ad042e3e3805682030edc3e840fb876e1f2a07ac3b72f21037e8da805681a71a3402b40cf887e015a05fc43700ad02ce2c68056815310bc02b40a3a49e015a04bc42700ad022e1db888081030a8c02b407d83ca015a03dc1e100ad01e619f805680e30cdc02b4059865e015a024c3b7085500fe19a8056804b00a4024873100222054012825105e500960148049004e1cc401f8011102a031c16981d90052012400880270e6200fc03d879f0d361ecc3d69185025a15ac012403f807e19ac038403f809200a401380790e62016435f803f00f71e54005403f807e19fa02cc0110de6205201fc011007e2054165805905e900fe2b5802900921cc4008807b0256057401f407b8052009c02487310c7e4fac2b5810100f20bcc34d841700221944095830d007e0514c008213235e02842038e49022202ca03cc0490052094440a801080930124038c029004e0096012867e809b00740a440498cd60134024805982020044038807704fa15ac014802709be02ec3a58059017e3e9202cc9430b090126024856b017622da026c011020201242b5804d0cd616d403c8059059a0f3c26680fa80b316d437388de809b012433581c68093004440a82a50ad601240d780290e56199c1fa87170a7e148405d876d0eb658cc487404980222054152866b0cee012201ed467046100ee37282b68053034c008c011007601ac014403b8022087c33f4029804e03d4012c1db0f16002a008c08100fa0044014803b007a1aac02685610a96126c01281950319013601481af07ea00ec355803d0dc21c5c008807d01021d7c4868917118a47b4a53804d03fe016416c82310daa009424d8743304225a2012c03b00521aac03e81ff04621b542da80810022016401e863f306602ec0b08024809b0654219403b8052004403e803b0fbe1bec045854b03fe06f488083de807700a40d783f5002201f401d85610a96126c137809701b61bc42f28413031e11bc0ff85b5075a01ec955403b8052004403e804d03fe06f40009101029e0a6401d404d8b6a1b9c195402980fa0044014804d011616d4373832b0ac2152c24d826f012e036c37885e5075a01ec209818f2555022e2da86e70fbe1bec3a580a2809b07fc03580a8805300a40ff82a5000100a604085150d5e))) (q (ReplayFast.packedGroup 6 0x360728001001a007400281ff02c216d400d87b109c5006e00e805a801b039400080b9003a009c39e8005001a013435c80c2801b02e400e80270e7a0014006802f02d2006c061402f800a00bc061400d801a00740ff80b90b6a1c94013873d000a00a40a7953b008a012403f82dd01b90036028801d004e1c743e6800d000d00ce35582308053014438e800701ca1f3405c800104020024018910101760f02012c00101c9008e11093a2804325dc028401f80a2045c792401780a200562ad80fe8027155c07f400f833219b430682468013048c0048621040e5ac417c4009840e048c43c82f88007017407f4001800204dc028855f102a0024000802d0f9a004c1268017002a007c33d86830d165f9c218803f01020454019862100fa1c5400182eb0042003c406804f18da06c401380e08043002440a80130f9a00b41268015000201442af97e7003e00fc341867b0d160454019807d000617cc02f80b30065007e40a802d0026007c01086b3122900862068050803f01443e6801f081900563408023002a08f43478055003e0bca00bc0510f9a4ecc214401380a21c743e68001001217cc3288007004a004c3b6971b0f1a564c2c5863d00c600e449a89391226229499487ad0c7a162c06c81b70be6194405d801700e606840eb83110bb21224059808b01f5005e207974680270364014806880130024050400d8d6a57c401085bc80130034016806107ea004c0048035002e046c039401780020fd401a802d049a014401d89630be20e8cac7803105d6115c6f4840f1e021f947248585060206648378209002d00d65b280508013014403083f50b6a0eb4004888928e900262da801300121e4407685df006e00d406f8430806f01d41d68255255601cc0c780df0fc9002600085b500121b842f891d9006b0974039401380c20fd400080d9075210f444e90e323524e141fa803b11b203b2004c061001a002401d875e8013028448c88a50012128406c40098012003401a802d02362052004c00100c202840068035005a019c01d875f1232229406b843b080e033c0098097015201c405288150b5a0022009c00100c2003401d875f1232229406b843b006a2054203958f006e0abc009807b0ca2563c01c86f30011019e14680d880c31fcc0004035800201442dd8136801351f47c14001902a000411785f9000208bc116819d03960304000822f045a067401a8eb311f220cc452856700da023c04d814312c609ea000c8150182159c07f80090cfe000414f80c30f16052c06c4057874e0362016c06b003a0fd2000c0610002015c013880100590026004817680c7002468b40618012090202ec0090af9015e004823280ab0024a874051801202aa026c0090349012e00480a680930024124404780120352022c0091495010e00486cc8083002411b403b8012049201cc009225900de004960880630024af7402f8012576a014c0092bbd009600495d480430024a70401f80121cd200ec00903820602006c0090019006e0048bd68027186c30e807880171164005820f00231884025400b88b21c3a004c011102a09f40058013001219fc01080412636121c2e296ed09a6194c00d80290c7e5e3c0bc85130e621cac0128005004603140638111006e047402a4009802600240108011003a5444018863f02f10076008804101e600ba009c00904fa010400d801f0042004402180450ca218fc2948669007217140c885c7021a00741798f1103de04b4079801301764444709401d80120104022801d004214a413e804300721714023801f0cd206442e385d30baa172416e863f0ca2006c00884f70c4a00ec10480bb01e6450470940478082006c01080110406023201dc029004200742948669003e00443118217009a1d743b187b6807300840208045003a14a400d80290022159401c978f2dda4c6c398872b040608242e384872aea00ec18180f500ee015420586c28077033c0404039802215940208021017603347094009808200ec022803b008218fc00481710091002602180090f5a030a004c6510076010c14c827d0036007c01085f10f6e002400780931fe2011c03740098082004405d80510012154c2c24009803600a400f8021215a3fdc746901d00720022028c01b0052007c010801109be159409a90ad1fee3a349b686e5056e0b648224049803600a4010801109a6171417e851308e204d2021c01b00520084082403b803600a4010810504fa16e401880210c7e05e40218b75053200ea021c04100365e3c021403b818600840088565016203641b5876512c6002c020879f003600a400f84df0e621cac3ae82d9010a1cec69384872a22051476a8eab1d7200ec7124047805200840088005013e0ae2020c041006100be00d8021005e0042020c74b0c7e006c014802109a65e3c28987310082011c041866d00a2032402440518042006c129978e8093012431f80210036134c28980292f1e1cc40208047010605c4002872b002214cc1da881504fa1d1c08486890dae015402e805709b60072024c63f00365e3c020802109a6144c02380290e62020c02485330cda53f4064863f0042006c269851300525e3c3988047010619b40b8872b0022033c39d805d00a2044c26d861b1a4e007202ec0ad18d9012601082528083008431f8049008260cc06480290036) (q (ReplayFast.packedGroup 5 0x229401b80d90f1624542da8109000900060008091014600940a94001805a0094000800b0036000c0c780088017110c0018001001a00d43f24005800600340098038800300141158001000e1e2c02c836e8003009400080ff0006001c06c800b00221f842254011805a009c7c28f7f002e057c71c40018a7e0004021400980260062002c1ad00070284002800f00460024060802d000e00940fe80030002005401394df01d9000e008802503fa000a004c02300220024001802d000e002401184430002009c00a94df06fd005600380011d6623c44938015004a00743b6801f0b6a1b9c3c0972500621cfc38b847d0276055429e401f804a01940e340098046110c012800906fe007c37881670001008e01287e5020607f401140058056003c00280f90066036a002c02d004a001400dc1ff0b69001600281f5003600cc2c2401b804a05b424d802f0e86006c14382890dce08840e7402b804a003c0008141000a030400a85e1005500e641080e4806f1284072403587b20392003c00707e900ce028813101c900c62aa8050805f181c028402ba7ca0392014c0e51d32014200fc49f00a1007649f80508037021c0284019ab36039200bc4e700a10056315805080270eb407240118aae0142006c55b00a1002e1d480e4800b104c072400181ca00040024009800e48541fa4005800a048c0a9800f003a010407f4005805a07fc00d80510012056c0b0802d03fe16d400e851d0aae1b9c002870d1d12383c76a805301c602dc08c4005800e014401681ff0b6a1b9c2ab800902b605841fa8653001a14ec2e085d50ba61d0400580052159002e29c853b001a194c00c801f0d5a04ea002c0510dce155c76a844905ca0b4c00282ff0b6d0026028800f002a01440048169003a110c3f8800b00260262004c00707ea007400b80090fe6110a004c02d01e203ac00481a30fe200ac0088338803f17542e086ab00790076028802503ea00b40ff85b5003a155c373801f000e03941fa87f3013a10c4851842d0b5e41d43c58056803f001c00e8025005a07fc1fa801f003219ec35586ad0276082a00fc051003a00942ab8088803b001c012802d03fe0fd440080fd0096006c0a78185008e03a200dc00707ea200407e804b0e1a09d200cc0950461003e0038136801b171c892400780a2007438e800d05d6001a006c051004a003405c80290e3a006439287e5003e161417d8161029e003a00cc0510aae007401281ff001a02e4014871d0f9a16d43f2801f0b0a081c00d802f015e00640b58faa805f00c4019401b80a2009405c801d0aae07fc00d871d00521f9400f8585040e0caa00dc6e70b69) (ReplayFast.packedGroup 0 0xf00060004060802900e500060018007005a0004060802111f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39315 : (runProg 6 (evenMask 217) (s39315,get4 s39315 0) p39315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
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
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h63 h64 h74 h78 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7513 u30 30),(R u1 Z3 1)⟩,⟨Z751,(R Z4733 u78 78),Z751,Z751⟩,⟨(R Z1569 u78 78),Z5687,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2309 45),(R Z6851 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z164,Z3555,(R Z7763 u92 92),Z164⟩,⟨Z992,Z4950,Z992,Z992⟩,⟨(R u107 Z1815 107),Z5986,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R Z7007 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3794,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1165 23),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1982,(R Z6316 u30 30),Z1982,Z1982⟩,⟨(R u49 Z2694 49),(R Z7200 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z477,Z4216,Z477,Z477⟩,⟨Z1371,Z5373,Z1371,Z1371⟩,⟨(R Z2099 u120 120),(R Z6721 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z2976 124),(R (R Z7356 u16 16) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7558,(R u65 Z28 65)⟩,⟨Z812,(R (R Z4812 u63 63) u127 127),Z812,Z812⟩,⟨Z1604,(R (R Z5742 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 Z2326 109),(R Z6892 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z184,Z3617,(R Z7791 u30 30),Z184⟩,⟨(R u88 Z1028 88),(R (R Z5001 u63 63) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1859,Z6074,Z1859,Z1859⟩,⟨(R u49 Z2528 49),(R Z7063 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z333,Z3848,Z333,Z333⟩,⟨Z1254,(R Z5166 u78 78),Z1254,Z1254⟩,⟨Z2017,Z6428,Z2017,Z2017⟩,⟨(R u56 Z2750 56),(R (R Z7261 u30 30) u74 74),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4368 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1418,Z5435,Z1418,Z1418⟩,⟨Z2198,Z6745,Z2198,Z2198⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7378 u16 16),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,Z7612,(R u1 Z45 1)⟩,⟨Z883,Z4871,Z883,Z883⟩,⟨Z1654,(R (R Z5773 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u109 Z2358 109),(R Z6926 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u87 87),(R (R Z5035 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1883,(R Z6206 u74 74),Z1883,Z1883⟩,⟨Z2575,(R (R Z7128 u30 30) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4012,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1301,(R (R Z5207 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2050,(R Z6552 u92 92),Z2050,Z2050⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7304 u16 16),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4512 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1493,(R (R Z5607 u63 63) u127 127),Z1493,Z1493⟩,⟨(R u107 Z2228 107),(R Z6775 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3137 109),Z7405,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R (R Z7733 u30 30) u92 92),(R u65 Z125 65)⟩,⟨Z932,(R Z4914 u78 78),Z932,Z932⟩,⟨Z1755,Z5830,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),Z6963,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3721,Z267,Z267⟩,⟨(R u88 Z1132 88),(R Z5083 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1955,(R Z6266 u16 16),Z1955,Z1955⟩,⟨Z2628,(R (R Z7173 u16 16) u74 74),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z396 88),(R Z4142 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1333 u30 30),(R (R Z5291 u63 63) u127 127),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u56 Z2066 56),Z6606,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),(R Z7325 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4620 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1514,Z5653,Z1514,Z1514⟩,⟨(R u43 Z2247 43),Z6803,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3195 128),(R Z7453 u30 30),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R Z7527 u92 92),(R u1 Z9 1)⟩,⟨Z758,Z4744,Z758,Z758⟩,⟨Z1573,(R (R Z5701 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z6863,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z172,Z3575,(R Z7772 u30 30),Z172⟩,⟨Z999,Z4981,Z999,Z999⟩,⟨(R u107 Z1828 107),Z6000,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),Z7022,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z305,Z3813,Z305,Z305⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5149 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1986,Z6350,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R (R Z7238 u74 74) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z4246,Z485,Z485⟩,⟨Z1398,Z5384,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6725,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2984 124),(R (R Z7360 u16 16) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R Z7590 u92 92),(R u65 Z32 65)⟩,⟨(R Z825 u78 78),Z4841,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1621 u127 127),Z5754,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2330 45),Z6897,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z188,Z3632,Z7819,Z188⟩,⟨Z1042,(R (R Z5011 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1864,(R Z6108 u16 16),Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R Z7073 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3866,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1275,(R Z5172 u78 78),Z1275,Z1275⟩,⟨Z2023,Z6442,Z2023,Z2023⟩,⟨Z2769,(R Z7281 u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4467 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,(R (R Z5453 u63 63) u127 127),Z1425,Z1425⟩,⟨(R Z2205 u74 74),(R Z6757 u74 74),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u107 Z3041 107),(R Z7383 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z7624,(R u65 Z67 65)⟩,⟨Z907,(R (R Z4882 u63 63) u127 127),Z907,Z907⟩,⟨(R u128 Z1661 128),(R (R Z5782 u63 63) u127 127),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2381 u78 78),(R Z6930 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,(R (R Z5046 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1887,(R Z6234 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R Z7139 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4048 u63 63) u127 127),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1306,(R (R Z5246 u63 63) u127 127),Z1306,Z1306⟩,⟨Z2054,(R Z6572 u30 30),Z2054,Z2054⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7311 u16 16) u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z4552 u63 63) u127 127),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1497,Z5611,Z1497,Z1497⟩,⟨(R u107 Z2233 107),(R Z6783 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),(R Z7414 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R (R Z7737 u30 30) u92 92),(R u65 Z130 65)⟩,⟨(R u23 Z941 23),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1770,(R (R Z5846 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u128 Z2480 128),(R Z6982 u92 92),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z272,Z3741,Z272,Z272⟩,⟨(R u88 Z1136 88),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1964,(R Z6274 u16 16),Z1964,Z1964⟩,⟨(R Z2652 u60 60),(R (R (R Z7178 u16 16) u74 74) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z401,(R Z4160 u78 78),Z401,Z401⟩,⟨Z1351,(R (R Z5306 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2076,Z6630,Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7329 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4656,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1518,Z5664,Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z6812,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3199 128),(R Z7457 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R Z7534 u30 30),(R u65 Z20 65)⟩,⟨Z773,(R Z4761 u78 78),Z773,Z773⟩,⟨Z1578,Z5712,Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6870,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3589,(R Z7778 u30 30),Z176⟩,⟨Z1009,Z4986,Z1009,Z1009⟩,⟨Z1840,Z6012,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z7028,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3828,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u88 Z1241 88),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1990,Z6372,Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4251 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1407 u92 92),(R (R Z5396 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),(R (R Z7365 u16 16) u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R Z7598 u30 30),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4858 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R (R Z5760 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R Z6917 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z192,Z3639,Z192,Z192⟩,⟨Z1067,(R (R Z5020 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1873,Z6148,Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z7090,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3875,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1283,(R Z5178 u78 78),Z1283,Z1283⟩,⟨Z2035,Z6514,Z2035,Z2035⟩,⟨Z2779,(R Z7296 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z573,Z4480,Z573,Z573⟩,⟨(R Z1435 u60 60),Z5483,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2213 43),(R Z6765 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7388 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R Z7695 u92 92),Z88⟩,⟨Z922,(R (R Z4903 u63 63) u127 127),Z922,Z922⟩,⟨(R u128 (R u88 Z1671 88) 128),(R (R Z5795 u63 63) u127 127),(R u128 (R u88 Z1671 88) 128),(R u128 (R u88 Z1671 88) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6939,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5066 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u45 Z1892 45),(R Z6250 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z7146,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z4082,Z386,Z386⟩,⟨Z1311,Z5258,Z1311,Z1311⟩,⟨Z2058,(R Z6580 u30 30),Z2058,Z2058⟩,⟨(R u56 Z2841 56),(R Z7315 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨Z1503,(R (R Z5631 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6788,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7435 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z148,Z3517,(R Z7748 u92 92),Z148⟩,⟨Z982,Z4929,Z982,Z982⟩,⟨Z1775,(R (R Z5868 u63 63) u127 127),Z1775,Z1775⟩,⟨(R u49 Z2492 49),(R Z6995 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨Z1141,(R Z5122 u78 78),Z1141,Z1141⟩,⟨Z1969,(R Z6286 u16 16),Z1969,Z1969⟩,⟨(R u124 Z2668 124),(R (R Z7183 u16 16) u74 74),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4172 u78 78),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5353,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨Z2082,Z6662,Z2082,Z2082⟩,⟨Z2963,(R Z7346 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4690 u63 63) u127 127),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1552,Z5670,Z1552,Z1552⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6840 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3209,Z7464,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7552,(R u65 Z24 65)⟩,⟨Z808,Z4774,Z808,Z808⟩,⟨(R u23 Z1586 23),(R (R Z5724 u63 63) u127 127),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),Z6878,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z180,Z3613,(R Z7784 u30 30),Z180⟩,⟨(R u88 Z1021 88),Z4992,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R Z7054 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z322,Z3832,Z322,Z322⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),(R Z5160 u78 78),(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨Z1994,(R Z6414 u30 30),Z1994,Z1994⟩,⟨(R u56 Z2736 56),(R (R Z7257 u30 30) u74 74),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4312 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1411 u92 92),(R (R Z5411 u63 63) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2177,Z6740,Z2177,Z2177⟩,⟨Z2992,(R Z7371 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R Z7602 u30 30),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4863,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5767 u63 63) u127 127),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3656,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1089 u87 87),Z5024,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1878,(R Z6178 u74 74),Z1878,Z1878⟩,⟨(R u113 Z2556 113),Z7101,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3879,Z357,Z357⟩,⟨Z1290,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1290,Z1290⟩,⟨Z2046,(R (R Z6536 u30 30) u92 92),Z2046,Z2046⟩,⟨(R Z2783 u120 120),(R Z7300 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4496,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,(R (R Z5508 u63 63) u127 127),Z1477,Z1477⟩,⟨(R u43 Z2223 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R Z7393 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R Z7701 u30 30),(R u65 Z115 65)⟩,⟨Z927,(R Z4909 u78 78),Z927,Z927⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5816 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),Z6954,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z261,Z3713,Z261,Z261⟩,⟨(R u88 Z1125 88),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1930 109),(R (R Z6258 u16 16) u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),Z7160,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4119 u63 63) u127 127),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1321,Z5271,Z1321,Z1321⟩,⟨Z2062,(R Z6588 u30 30),Z2062,Z2062⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7321 u16 16),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4588 u63 63) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1507,(R (R Z5642 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R Z6797 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3185 128),(R Z7448 u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨Z160,Z3536,(R Z7756 u92 92),Z160⟩,⟨Z986,Z4940,Z986,Z986⟩,⟨Z1781,(R Z5966 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z7003 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3764,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1161 23),(R Z5128 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1976,Z6306,Z1976,Z1976⟩,⟨(R Z2677 u120 120),(R Z7191 u74 74),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z471,(R (R (R Z4188 u63 63) u78 78) u127 127),Z471,Z471⟩,⟨Z1362,Z5358,Z1362,Z1362⟩,⟨Z2090,Z6694,Z2090,Z2090⟩,⟨Z2971,(R Z7351 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4706 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1563,(R (R Z5679 u63 63) u127 127),Z1563,Z1563⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6845 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7477,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R (R Z7522 u30 30) u92 92),(R u1 Z4 1)⟩,⟨Z752,Z4739,Z752,Z752⟩,⟨(R Z1570 u78 78),(R (R Z5692 u63 63) u127 127),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2310 45),(R Z6852 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z165,Z3557,(R Z7764 u92 92),Z165⟩,⟨Z993,(R (R Z4951 u63 63) u127 127),Z993,Z993⟩,⟨(R u107 Z1818 107),(R Z5990 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z7010,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3799,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1166 23),(R Z5138 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1983,Z6320,Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R (R Z7206 u30 30) u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨Z1383,Z5377,Z1383,Z1383⟩,⟨(R Z2100 u120 120),(R Z6722 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2979,(R (R Z7357 u16 16) u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7561,(R u65 Z29 65)⟩,⟨Z820,Z4828,Z820,Z820⟩,⟨Z1610,(R (R Z5746 u63 63) u127 127),Z1610,Z1610⟩,⟨(R u109 Z2327 109),Z6893,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z185,Z3618,Z7803,Z185⟩,⟨Z1031,Z5002,Z1031,Z1031⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨(R u49 Z2529 49),(R Z7064 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,⟨Z1255,(R Z5167 u78 78),Z1255,Z1255⟩,⟨Z2018,Z6430,Z2018,Z2018⟩,⟨Z2754,(R (R Z7263 u30 30) u74 74),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z551 107),Z4432,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,Z5437,Z1419,Z1419⟩,⟨Z2202,(R (R Z6748 u16 16) u74 74),Z2202,Z2202⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7379 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z7619,(R u65 Z62 65)⟩,⟨Z894,(R (R Z4875 u63 63) u127 127),Z894,Z894⟩,⟨(R u128 Z1655 128),Z5774,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u109 Z2360 109),(R Z6927 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z5036,Z1095,Z1095⟩,⟨Z1884,(R Z6210 u74 74),Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R Z7134 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4045 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1302,Z5209,Z1302,Z1302⟩,⟨Z2051,(R Z6554 u92 92),Z2051,Z2051⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7305 u16 16),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z596,(R (R Z4549 u63 63) u127 127),Z596,Z596⟩,⟨Z1494,Z5608,Z1494,Z1494⟩,⟨(R u107 Z2229 107),(R Z6776 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3139 109),Z7406,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R (R Z7734 u30 30) u92 92),(R u65 Z126 65)⟩,⟨Z933,(R Z4915 u78 78),Z933,Z933⟩,⟨Z1756,(R (R Z5831 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u128 Z2475 128),Z6965,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z268,Z3733,Z268,Z268⟩,⟨(R u88 Z1133 88),(R Z5086 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1956,(R Z6268 u16 16),Z1956,Z1956⟩,⟨(R u56 Z2634 56),(R (R Z7174 u16 16) u74 74),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z397,(R Z4144 u78 78),Z397,Z397⟩,⟨Z1338,(R (R Z5297 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2067,Z6608,Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R Z7326 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4644,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1515,Z5657,Z1515,Z1515⟩,⟨(R u43 Z2249 43),(R Z6808 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3196 128),(R Z7454 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R Z7528 u92 92),(R u1 Z12 1)⟩,⟨Z761,(R (R Z4750 u63 63) u127 127),Z761,Z761⟩,⟨(R u23 Z1574 23),(R (R Z5707 u63 63) u127 127),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2314 109),Z6866,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z173,Z3581,(R Z7773 u30 30),Z173⟩,⟨Z1003,Z4982,Z1003,Z1003⟩,⟨(R u107 Z1830 107),Z6006,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),Z7023,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z307,Z3823,Z307,Z307⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5150 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1987,(R Z6364 u92 92),Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R (R Z7239 u30 30) u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1399,(R (R Z5389 u63 63) u127 127),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),(R (R Z7362 u16 16) u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R Z7592 u92 92),(R u65 Z34 65)⟩,⟨(R Z826 u78 78),Z4843,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5755,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),Z6898,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3633,Z7833,Z189⟩,⟨(R u23 Z1044 23),Z5013,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1866,Z6118,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z7076,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨Z1276,(R Z5173 u78 78),Z1276,Z1276⟩,⟨Z2026,(R Z6494 u92 92),Z2026,Z2026⟩,⟨Z2770,(R Z7288 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4468 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R (R Z5463 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2206 u74 74),(R Z6758 u74 74),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u107 Z3045 107),(R Z7384 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,Z7627,(R u65 Z68 65)⟩,⟨Z908,Z4884,Z908,Z908⟩,⟨(R u88 Z1665 88),(R (R Z5788 u63 63) u127 127),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6936 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R (R Z5050 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1888,(R Z6236 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2590 49),(R Z7140 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z383,(R Z4050 u78 78),Z383,Z383⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R u56 Z2055 56),(R Z6574 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7312 u16 16),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4556,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1498,Z5612,Z1498,Z1498⟩,⟨(R u107 Z2234 107),(R Z6784 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3153 u127 127),Z7415,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7738 u30 30) u92 92),Z139⟩,⟨Z960,Z4921,Z960,Z960⟩,⟨Z1771,(R (R Z5852 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u128 Z2481 128),(R (R Z6992 u30 30) u92 92),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z276,Z3756,Z276,Z276⟩,⟨(R u88 Z1137 88),(R Z5115 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1965,(R Z6278 u16 16),Z1965,Z1965⟩,⟨(R u124 Z2662 124),(R (R (R Z7179 u16 16) u30 30) u74 74),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4166 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z5312 u63 63) u127 127),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2077,Z6638,Z2077,Z2077⟩,⟨Z2942,(R Z7330 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4672 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1546,Z5665,Z1546,Z1546⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6815,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u128 Z3200 128),(R Z7458 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R Z7535 u30 30),(R u65 Z21 65)⟩,⟨Z774,(R Z4763 u78 78),Z774,Z774⟩,⟨(R u23 Z1580 23),(R (R Z5716 u63 63) u127 127),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z177,Z3591,(R Z7779 u30 30),Z177⟩,⟨(R u88 Z1016 88),Z4989,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1841,Z6030,Z1841,Z1841⟩,⟨(R u113 Z2519 113),Z7031,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3829,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u88 Z1244 88),(R Z5157 u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1991,Z6384,Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R (R Z7251 u74 74) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4252 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1408 u92 92),(R (R Z5402 u63 63) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2155,Z6734,Z2155,Z2155⟩,⟨Z2989,(R (R Z7366 u16 16) u30 30),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R Z7599 u30 30),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5761,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u45 Z2335 45),(R Z6918 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨Z1076,Z5021,Z1076,Z1076⟩,⟨Z1875,Z6156,Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z7092,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3876,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1284,(R Z5181 u78 78),Z1284,Z1284⟩,⟨Z2041,Z6518,Z2041,Z2041⟩,⟨Z2780,(R (R Z7297 u16 16) u92 92),Z2780,Z2780⟩⟩,⟨⟨Z579,Z4489,Z579,Z579⟩,⟨(R Z1437 u60 60),(R (R Z5487 u63 63) u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2214 43),(R Z6766 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7389 u16 16),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R Z7697 u30 30),(R u1 Z89 1)⟩,⟨Z923,(R Z4904 u78 78),Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5797,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6940,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z249,Z3708,Z249,Z249⟩,⟨(R u88 Z1122 88),(R Z5067 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1918 109),(R Z6252 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z7149,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z387 88),Z4084,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1315,(R (R Z5267 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u56 Z2059 56),(R Z6582 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2843 56),(R Z7316 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4572,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1504,Z5632,Z1504,Z1504⟩,⟨(R u107 Z2238 107),Z6790,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7442,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z149,Z3521,(R Z7750 u92 92),Z149⟩,⟨(R Z983 u87 87),Z4931,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1778,Z5903,Z1778,Z1778⟩,⟨(R u49 Z2493 49),(R Z6996 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z286,Z3761,Z286,Z286⟩,⟨Z1146,(R Z5125 u78 78),Z1146,Z1146⟩,⟨Z1970,(R Z6288 u16 16),Z1970,Z1970⟩,⟨(R u124 Z2669 124),(R (R Z7184 u16 16) u74 74),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z465,(R Z4182 u78 78),Z465,Z465⟩,⟨(R (R Z1359 u74 74) u92 92),Z5354,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2084,Z6664,Z2084,Z2084⟩,⟨Z2965,(R Z7347 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4691 u63 63) u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1554,(R (R Z5671 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u107 Z2275 107),(R Z6842 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7474,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7553,(R u65 Z25 65)⟩,⟨Z809,(R (R Z4783 u63 63) u127 127),Z809,Z809⟩,⟨(R u23 Z1589 23),(R (R Z5731 u63 63) u127 127),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2323 109),(R Z6885 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z181,Z3614,(R Z7787 u30 30),Z181⟩,⟨(R u88 Z1022 88),Z4993,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1853,Z6058,Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R Z7055 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3842,Z328,Z328⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u120 120),(R Z5163 u78 78),(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R u88 (R Z1251 u87 87) 88) u120 120)⟩,⟨Z1995,Z6418,Z1995,Z1995⟩,⟨(R u56 Z2745 56),(R (R Z7258 u30 30) u74 74),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4340,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1414,(R (R Z5417 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2178,Z6742,Z2178,Z2178⟩,⟨Z2997,(R Z7373 u16 16),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R Z7603 u30 30),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4867 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5768,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z6923 u16 16) u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1090 u87 87),(R (R Z5028 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,(R Z6182 u74 74),Z1879,Z1879⟩,⟨(R u113 Z2557 113),Z7102,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,⟨Z1292,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1292,Z1292⟩,⟨Z2047,(R Z6540 u92 92),Z2047,Z2047⟩,⟨(R Z2784 u120 120),(R Z7301 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4509 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1489 u30 30),Z5588,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2225 43),(R Z6772 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3111 45),(R Z7401 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R Z7703 u30 30),(R u65 Z116 65)⟩,⟨Z929,(R Z4911 u78 78),Z929,Z929⟩,⟨Z1731,Z5818,Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6956,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨Z1127,(R Z5078 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1931 109),(R (R Z6260 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z7163,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4120 u63 63) u127 127),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1322,Z5272,Z1322,Z1322⟩,⟨(R u56 Z2063 56),(R Z6590 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7322 u16 16) u92 92),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4600,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1509,Z5645,Z1509,Z1509⟩,⟨(R u43 Z2243 43),Z6798,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3186 128),(R Z7449 u92 92),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z161,Z3540,(R Z7757 u92 92),Z161⟩,⟨(R Z988 u87 87),Z4942,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1782,(R Z5967 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z7004 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3771,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1162 23),(R Z5130 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1979,(R Z6310 u92 92),Z1979,Z1979⟩,⟨Z2681,(R (R Z7192 u74 74) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z472,Z4204,Z472,Z472⟩,⟨Z1364,(R (R Z5362 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2093,(R Z6715 u16 16),Z2093,Z2093⟩,⟨(R Z2972 u60 60),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4708 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1566 u78 78),Z5681,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2299 45),(R Z6846 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),Z7480,(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R Z7523 u92 92),(R u1 Z5 1)⟩,⟨Z753,Z4742,Z753,Z753⟩,⟨(R Z1571 u78 78),Z5696,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2311 45),(R Z6853 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z166,Z3564,(R Z7770 u30 30),Z166⟩,⟨Z997,Z4954,Z997,Z997⟩,⟨(R u107 Z1819 107),(R Z5994 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z7012,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨(R u23 Z1167 23),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1984,Z6332,Z1984,Z1984⟩,⟨(R u113 Z2712 113),(R (R Z7217 u74 74) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z483,Z4232,Z483,Z483⟩,⟨Z1385,(R (R Z5381 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2101 u120 120),Z6723,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2982,(R (R Z7358 u16 16) u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7579 u30 30),(R u65 Z30 65)⟩,⟨Z821,(R (R Z4837 u63 63) u127 127),Z821,Z821⟩,⟨(R Z1619 u87 87),(R (R Z5752 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2328 109),Z6895,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z186,Z3619,Z7806,Z186⟩,⟨(R u88 Z1034 88),Z5006,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1862,Z6086,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z7065 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z341,Z3855,Z341,Z341⟩,⟨Z1257,(R Z5170 u78 78),Z1257,Z1257⟩,⟨Z2020,Z6434,Z2020,Z2020⟩,⟨Z2759,(R Z7279 u74 74),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4465 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1421,(R (R Z5442 u63 63) u127 127),Z1421,Z1421⟩,⟨(R Z2203 u74 74),(R (R Z6754 u74 74) u92 92),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7380 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,Z7620,(R u65 Z64 65)⟩,⟨Z904,Z4876,Z904,Z904⟩,⟨(R u88 Z1659 88),Z5777,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 Z2361 109),(R Z6928 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3680,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,(R (R Z5041 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1885,(R Z6214 u74 74),Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R Z7137 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4046 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1304,(R (R Z5221 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u56 Z2052 56),(R Z6562 u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7307 u16 16),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z609,(R (R Z4550 u63 63) u127 127),Z609,Z609⟩,⟨Z1495,Z5609,Z1495,Z1495⟩,⟨(R u107 Z2230 107),(R Z6777 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3141 109),Z7408,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R (R Z7735 u30 30) u92 92),(R u65 Z127 65)⟩,⟨Z934,(R Z4916 u78 78),Z934,Z934⟩,⟨Z1768,(R (R Z5837 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u128 Z2477 128),Z6966,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z269,Z3735,Z269,Z269⟩,⟨(R u88 Z1134 88),(R (R (R Z5087 u63 63) u78 78) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1959,(R Z6270 u16 16),Z1959,Z1959⟩,⟨(R u56 Z2640 56),(R (R Z7175 u16 16) u74 74),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4152 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1340,Z5301,Z1340,Z1340⟩,⟨(R u56 Z2068 56),Z6612,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2928 113),(R Z7327 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4646 u63 63) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1516,(R (R Z5662 u63 63) u127 127),Z1516,Z1516⟩,⟨(R u43 Z2251 43),(R Z6809 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3197 128),(R Z7455 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z7531 u30 30),(R u1 Z18 1)⟩,⟨Z764,(R Z4757 u78 78),Z764,Z764⟩,⟨Z1575,Z5709,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z6867,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z174,Z3582,(R Z7776 u30 30),Z174⟩,⟨Z1004,Z4983,Z1004,Z1004⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z7024,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3826,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u88 Z1238 88),(R Z5151 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1988,(R Z6366 u30 30),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z7244 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4249 u63 63) u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1400,Z5391,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6727,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),(R (R Z7363 u16 16) u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,Z3393,(R Z7593 u92 92),Z35⟩,⟨(R Z827 u78 78),(R (R Z4848 u63 63) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5756,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),(R (R Z6901 u16 16) u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z190,Z3635,Z7834,Z190⟩,⟨(R u23 Z1045 23),Z5014,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1867,(R Z6134 u30 30),Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z7079,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3873,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1278,(R Z5176 u78 78),Z1278,Z1278⟩,⟨Z2029,(R Z6498 u30 30),Z2029,Z2029⟩,⟨Z2777,(R Z7293 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨Z1430,(R (R Z5472 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u43 Z2210 43),(R Z6759 u74 74),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7385 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R (R Z7688 u30 30) u92 92),(R u65 Z71 65)⟩,⟨Z920,(R (R Z4893 u63 63) u127 127),Z920,Z920⟩,⟨(R u128 (R u88 Z1666 88) 128),Z5789,(R u128 (R u88 Z1666 88) 128),(R u128 (R u88 Z1666 88) 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6937 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5056 u63 63) u127 127),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1889,(R Z6242 u16 16),Z1889,Z1889⟩,⟨(R u49 Z2591 49),(R Z7141 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z384,(R Z4052 u78 78),Z384,Z384⟩,⟨Z1309,Z5252,Z1309,Z1309⟩,⟨Z2056,(R Z6576 u30 30),Z2056,Z2056⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7313 u16 16),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4560,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1499,(R (R Z5616 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u107 Z2235 107),Z6786,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3158,Z7417,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R (R Z7739 u30 30) u92 92),Z141⟩,⟨Z970,Z4924,Z970,Z970⟩,⟨Z1772,(R (R Z5856 u63 63) u127 127),Z1772,Z1772⟩,⟨Z2483,(R Z6993 u92 92),Z2483,Z2483⟩⟩,⟨⟨Z277,Z3758,Z277,Z277⟩,⟨Z1138,(R Z5117 u78 78),Z1138,Z1138⟩,⟨Z1967,(R Z6282 u16 16),Z1967,Z1967⟩,⟨(R u124 Z2663 124),(R (R Z7181 u16 16) u74 74),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),(R (R Z5326 u63 63) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2079,Z6658,Z2079,Z2079⟩,⟨Z2946,(R (R Z7343 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4676,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1547,Z5666,Z1547,Z1547⟩,⟨(R u107 Z2272 107),Z6833,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3202,(R Z7459 u30 30),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R Z7536 u30 30),(R u65 Z22 65)⟩,⟨Z775,(R Z4766 u78 78),Z775,Z775⟩,⟨(R u23 Z1583 23),Z5718,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2320 109),Z6872,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z178,Z3595,(R Z7782 u30 30),Z178⟩,⟨Z1018,(R (R Z4990 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1849,(R Z6034 u74 74),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z7037 u16 16) u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3830,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z5158 u78 78),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z1992,Z6406,Z1992,Z1992⟩,⟨Z2731,(R (R Z7253 u74 74) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z525 43),Z4276,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1409 u92 92),(R (R Z5407 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2175,Z6735,Z2175,Z2175⟩,⟨Z2990,(R (R Z7367 u16 16) u30 30),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R Z7600 u30 30),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4860,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5763,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R Z6919 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨Z1077,Z5022,Z1077,Z1077⟩,⟨Z1876,(R (R Z6170 u16 16) u74 74),Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z7097 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨Z1286,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1286,Z1286⟩,⟨Z2043,Z6526,Z2043,Z2043⟩,⟨(R Z2781 u120 120),(R (R Z7298 u16 16) u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z581,Z4491,Z581,Z581⟩,⟨(R Z1439 u60 60),(R (R Z5498 u63 63) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2216 43),(R Z6768 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7390 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R Z7699 u30 30),(R u1 Z91 1)⟩,⟨Z924,(R Z4905 u78 78),Z924,Z924⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5806 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6949 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z251,Z3710,Z251,Z251⟩,⟨(R u88 Z1123 88),(R Z5068 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1924 109),(R (R Z6254 u16 16) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z7158,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4117 u63 63) u127 127),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1316,Z5269,Z1316,Z1316⟩,⟨Z2060,(R Z6584 u30 30),Z2060,Z2060⟩,⟨(R u56 Z2846 56),(R Z7317 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 Z625 45),Z4584,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1505,(R (R Z5637 u63 63) u127 127),Z1505,Z1505⟩,⟨(R u107 Z2239 107),Z6793,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7444 u30 30) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3528,(R Z7754 u92 92),Z158⟩,⟨(R Z984 u87 87),(R (R Z4936 u63 63) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1779,(R Z5962 u74 74),Z1779,Z1779⟩,⟨(R u49 Z2496 49),(R Z6997 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z289,Z3762,Z289,Z289⟩,⟨(R u23 Z1159 23),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1973,Z6296,Z1973,Z1973⟩,⟨Z2670,(R (R Z7185 u16 16) u74 74),Z2670,Z2670⟩⟩,⟨⟨Z469,(R Z4184 u78 78),Z469,Z469⟩,⟨Z1360,Z5355,Z1360,Z1360⟩,⟨Z2086,Z6666,Z2086,Z2086⟩,⟨(R Z2968 u60 60),(R Z7348 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z724,(R (R Z4692 u63 63) u127 127),Z724,Z724⟩,⟨Z1556,Z5672,Z1556,Z1556⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6843 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7475,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,Z7554,(R u65 Z26 65)⟩,⟨Z810,(R (R Z4798 u63 63) u127 127),Z810,Z810⟩,⟨Z1599,Z5733,Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6887,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3615,(R Z7788 u30 30),Z182⟩,⟨Z1025,Z4994,Z1025,Z1025⟩,⟨Z1856,(R Z6062 u92 92),Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z330,Z3843,Z330,Z330⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u120 120),(R (R (R Z5164 u63 63) u78 78) u127 127),(R (R u88 (R Z1252 u87 87) 88) u120 120),(R (R u88 (R Z1252 u87 87) 88) u120 120)⟩,⟨Z1996,Z6422,Z1996,Z1996⟩,⟨(R u56 Z2748 56),(R (R Z7259 u30 30) u74 74),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4364,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1415,Z5432,Z1415,Z1415⟩,⟨Z2180,Z6743,Z2180,Z2180⟩,⟨Z2999,(R Z7374 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z7606,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4868,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5769,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6924 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u87 87),Z5030,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,(R (R Z6194 u74 74) u92 92),Z1880,Z1880⟩,⟨(R u113 Z2558 113),Z7104,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,(R Z3980 u78 78),Z366,Z366⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨Z2048,(R Z6542 u92 92),Z2048,Z2048⟩,⟨(R Z2786 u120 120),(R Z7302 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z589,(R (R Z4510 u63 63) u127 127),Z589,Z589⟩,⟨(R Z1490 u30 30),Z5592,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2226 107),(R Z6773 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3113 45),(R Z7402 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,Z7706,(R u65 Z117 65)⟩,⟨Z930,(R Z4912 u78 78),Z930,Z930⟩,⟨Z1742,(R (R Z5822 u63 63) u127 127),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6961 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1128,(R Z5080 u78 78),Z1128,Z1128⟩,⟨Z1939,(R Z6262 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z7164,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z394,(R Z4124 u78 78),Z394,Z394⟩,⟨Z1323,(R (R Z5276 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2064,(R Z6592 u30 30),Z2064,Z2064⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7323 u16 16) u30 30),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4604,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1510,(R (R Z5646 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u43 Z2244 43),Z6800,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3188 128),(R Z7450 u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨Z162,Z3543,(R Z7759 u92 92),Z162⟩,⟨Z989,Z4943,Z989,Z989⟩,⟨Z1784,Z5974,Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R Z7005 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z296,Z3773,Z296,Z296⟩,⟨(R u23 Z1163 23),(R Z5131 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1980,(R Z6312 u92 92),Z1980,Z1980⟩,⟨(R u49 Z2687 49),(R (R Z7193 u30 30) u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z475,Z4206,Z475,Z475⟩,⟨Z1365,Z5368,Z1365,Z1365⟩,⟨(R Z2096 u120 120),Z6717,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2973 124),(R (R Z7354 u16 16) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4730 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1567,Z5685,Z1567,Z1567⟩,⟨(R u45 Z2300 45),(R Z6849 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,(R Z7491 u92 92),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,(R Z7526 u92 92),(R u1 Z8 1)⟩,⟨Z755,Z4743,Z755,Z755⟩,⟨Z1572,(R (R Z5697 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6857,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z167,Z3572,(R Z7771 u30 30),Z167⟩,⟨Z998,(R (R Z4965 u63 63) u127 127),Z998,Z998⟩,⟨(R u107 Z1827 107),(R Z5996 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z7018,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z302,Z3810,Z302,Z302⟩,⟨(R u23 Z1168 23),(R Z5148 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1985,Z6342,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R (R Z7218 u30 30) u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z484,Z4236,Z484,Z484⟩,⟨Z1397,Z5382,Z1397,Z1397⟩,⟨Z2102,Z6724,Z2102,Z2102⟩,⟨(R u124 Z2983 124),(R (R Z7359 u16 16) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R Z7588 u30 30) u92 92),(R u65 Z31 65)⟩,⟨(R Z824 u78 78),Z4839,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5753,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2329,Z6896,Z2329,Z2329⟩⟩,⟨⟨Z187,Z3620,Z7812,Z187⟩,⟨(R Z1039 u92 92),Z5010,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,Z6094,Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z7066 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨Z1258,(R (R (R Z5171 u63 63) u78 78) u127 127),Z1258,Z1258⟩,⟨Z2021,Z6438,Z2021,Z2021⟩,⟨Z2768,(R Z7280 u74 74),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4466 u63 63) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,Z5448,Z1424,Z1424⟩,⟨(R Z2204 u74 74),(R (R Z6755 u30 30) u74 74),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7381 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7623,(R u65 Z65 65)⟩,⟨Z906,Z4878,Z906,Z906⟩,⟨(R u128 (R u88 Z1660 88) 128),(R (R Z5778 u63 63) u127 127),(R u128 (R u88 Z1660 88) 128),(R u128 (R u88 Z1660 88) 128)⟩,⟨(R u109 Z2363 109),(R Z6929 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,Z5045,Z1102,Z1102⟩,⟨Z1886,(R Z6218 u74 74),Z1886,Z1886⟩,⟨(R u49 Z2586 49),(R Z7138 u30 30),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,(R (R Z4047 u63 63) u127 127),Z380,Z380⟩,⟨Z1305,Z5237,Z1305,Z1305⟩,⟨Z2053,(R Z6570 u30 30),Z2053,Z2053⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7310 u16 16) u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z4551 u63 63) u127 127),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨Z1496,Z5610,Z1496,Z1496⟩,⟨(R u107 Z2232 107),Z6779,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),(R Z7413 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R (R Z7736 u30 30) u92 92),(R u65 Z128 65)⟩,⟨Z936,(R Z4919 u78 78),Z936,Z936⟩,⟨Z1769,(R (R Z5842 u63 63) u127 127),Z1769,Z1769⟩,⟨(R u128 Z2478 128),Z6968,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z270,Z3739,Z270,Z270⟩,⟨(R u88 Z1135 88),(R Z5094 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1962,(R Z6272 u16 16),Z1962,Z1962⟩,⟨(R u56 Z2647 56),(R (R Z7177 u16 16) u74 74),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4156 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1342,(R (R Z5302 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u56 Z2069 56),Z6620,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2934 113),(R Z7328 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4648 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1517,Z5663,Z1517,Z1517⟩,⟨(R u107 Z2269 107),Z6811,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3198 128),(R Z7456 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z7533 u30 30),(R u65 Z19 65)⟩,⟨Z772,(R Z4760 u78 78),Z772,Z772⟩,⟨(R u23 Z1577 23),Z5711,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2316 109),Z6869,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z175,Z3585,(R Z7777 u30 30),Z175⟩,⟨Z1005,Z4985,Z1005,Z1005⟩,⟨Z1837,Z6010,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z7027,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z3827,Z309,Z309⟩,⟨(R u88 Z1239 88),(R Z5152 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1989,(R Z6368 u30 30),Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z7246 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4250 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1403,Z5395,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6728,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),(R (R Z7364 u16 16) u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,(R Z7597 u30 30),(R u1 Z36 1)⟩,⟨(R Z829 u78 78),Z4849,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5759,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2333 45),(R (R Z6908 u30 30) u74 74),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z191,Z3637,Z7837,Z191⟩,⟨(R u23 Z1046 23),Z5015,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1869,Z6140,Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z7086 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3874,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1281,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1281,Z1281⟩,⟨Z2032,Z6506,Z2032,Z2032⟩,⟨Z2778,(R Z7294 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z568,Z4476,Z568,Z568⟩,⟨Z1434,(R (R Z5480 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u43 Z2212 43),(R Z6764 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7386 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3456,(R Z7693 u92 92),(R Z87 u74 74)⟩,⟨Z921,(R (R Z4897 u63 63) u127 127),Z921,Z921⟩,⟨(R u128 Z1667 128),Z5791,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6938,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3688,Z244,Z244⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5065 u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1890,(R Z6244 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2602 113),(R Z7142 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4056,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1310,(R (R Z5257 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u56 Z2057 56),(R Z6578 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7314 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4568,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1500,(R (R Z5624 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u107 Z2236 107),Z6787,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3179 u64 64),(R Z7434 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3505,(R Z7742 u92 92),Z146⟩,⟨Z971,Z4927,Z971,Z971⟩,⟨Z1774,(R (R Z5862 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2490 49),(R Z6994 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3759,Z283,Z283⟩,⟨Z1140,(R Z5121 u78 78),Z1140,Z1140⟩,⟨Z1968,(R Z6284 u16 16),Z1968,Z1968⟩,⟨Z2664,(R (R Z7182 u16 16) u74 74),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z449 65),(R Z4170 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5351 u63 63) u127 127),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨Z2080,Z6660,Z2080,Z2080⟩,⟨Z2952,(R (R Z7344 u16 16) u30 30),Z2952,Z2952⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4689 u63 63) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1550,Z5667,Z1550,Z1550⟩,⟨(R u107 Z2273 107),(R (R Z6839 u30 30) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3203,Z7462,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z7540,(R u65 Z23 65)⟩,⟨Z776,(R (R (R Z4767 u63 63) u78 78) u127 127),Z776,Z776⟩,⟨Z1584,Z5720,Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6875,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z179,Z3596,(R Z7783 u30 30),Z179⟩,⟨Z1019,Z4991,Z1019,Z1019⟩,⟨Z1850,(R Z6038 u16 16),Z1850,Z1850⟩,⟨Z2522,(R Z7053 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u23 Z320 23),Z3831,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u120 120),(R Z5159 u78 78),(R (R u88 (R Z1249 u87 87) 88) u120 120),(R (R u88 (R Z1249 u87 87) 88) u120 120)⟩,⟨Z1993,(R Z6410 u92 92),Z1993,Z1993⟩,⟨Z2734,(R (R Z7255 u74 74) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z530 43),Z4290,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1410 u92 92),Z5410,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2176,(R Z6739 u30 30),Z2176,Z2176⟩,⟨Z2991,(R (R Z7368 u16 16) u30 30),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R Z7601 u30 30),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4861,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5766,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6921 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨Z1877,(R (R Z6172 u16 16) u74 74),Z1877,Z1877⟩,⟨(R u113 Z2555 113),(R Z7098 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1287,(R Z5185 u78 78),Z1287,Z1287⟩,⟨Z2044,(R (R Z6534 u30 30) u92 92),Z2044,Z2044⟩,⟨(R Z2782 u120 120),(R Z7299 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R (R Z5502 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u43 Z2221 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7392 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z7700 u30 30),(R u1 Z100 1)⟩,⟨Z926,(R Z4908 u78 78),Z926,Z926⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5810 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,(R Z6950 u30 30),Z2435,Z2435⟩⟩,⟨⟨Z258,Z3712,Z258,Z258⟩,⟨(R u88 Z1124 88),(R Z5071 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1925 109),(R (R Z6256 u16 16) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z7159,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z390,(R (R Z4118 u63 63) u127 127),Z390,Z390⟩,⟨Z1317,Z5270,Z1317,Z1317⟩,⟨(R u56 Z2061 56),(R Z6586 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2852 56),(R Z7318 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4586 u63 63) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1506,Z5638,Z1506,Z1506⟩,⟨(R u107 Z2240 107),(R Z6796 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7447 u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3531,(R Z7755 u92 92),Z159⟩,⟨(R Z985 u87 87),Z4939,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1780,(R Z5965 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R Z7002 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨(R u23 Z1160 23),(R Z5127 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1975,Z6298,Z1975,Z1975⟩,⟨(R u124 Z2674 124),(R (R Z7186 u16 16) u74 74),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z470,(R (R (R Z4186 u63 63) u78 78) u127 127),Z470,Z470⟩,⟨Z1361,Z5357,Z1361,Z1361⟩,⟨Z2088,Z6692,Z2088,Z2088⟩,⟨(R Z2970 u60 60),(R Z7349 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4704,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1558,Z5674,Z1558,Z1558⟩,⟨(R u107 Z2277 107),(R Z6844 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3306 128),Z7476,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z7557,(R u65 Z27 65)⟩,⟨Z811,Z4801,Z811,Z811⟩,⟨Z1601,(R (R Z5737 u63 63) u127 127),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6888,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z183,Z3616,(R Z7789 u30 30),Z183⟩,⟨(R u88 Z1027 88),Z4996,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1858,(R Z6066 u30 30),Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R Z7062 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3847,Z331,Z331⟩,⟨(R (R u88 Z1253 88) u120 120),(R Z5165 u78 78),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2006,Z6426,Z2006,Z2006⟩,⟨(R u56 Z2749 56),(R (R Z7260 u30 30) u74 74),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4366 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1416,Z5433,Z1416,Z1416⟩,⟨Z2195,Z6744,Z2195,Z2195⟩,⟨(R u43 Z3019 43),(R Z7377 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z7608,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4869,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1653 88),Z5772,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 Z2357 109),(R Z6925 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3675,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,Z5034,Z1093,Z1093⟩,⟨Z1882,(R (R Z6198 u30 30) u74 74),Z1882,Z1882⟩,⟨Z2574,Z7125,Z2574,Z2574⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4004,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1299,Z5203,Z1299,Z1299⟩,⟨Z2049,(R Z6550 u92 92),Z2049,Z2049⟩,⟨Z2787,(R Z7303 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4511 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z5597 u63 63) u127 127),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2227 107),(R Z6774 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3115 45),Z7403,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z7728,(R u65 Z118 65)⟩,⟨Z931,(R Z4913 u78 78),Z931,Z931⟩,⟨Z1754,(R (R Z5827 u63 63) u127 127),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6962 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z264,Z3718,Z264,Z264⟩,⟨Z1131,(R Z5082 u78 78),Z1131,Z1131⟩,⟨Z1943,(R Z6264 u16 16),Z1943,Z1943⟩,⟨Z2626,Z7167,Z2626,Z2626⟩⟩,⟨⟨(R u88 Z395 88),(R Z4128 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1327,(R (R Z5284 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u56 Z2065 56),(R Z6594 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7324 u16 16),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4618 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1513,(R (R Z5652 u63 63) u127 127),Z1513,Z1513⟩,⟨(R u43 Z2246 43),Z6801,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3191,(R Z7451 u92 92),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z163,Z3553,(R Z7760 u92 92),Z163⟩,⟨Z991,Z4946,Z991,Z991⟩,⟨(R u43 Z1789 43),Z5978,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z7006 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3774,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1164 23),(R Z5133 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1981,(R Z6314 u30 30),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z7196 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z476,Z4208,Z476,Z476⟩,⟨Z1367,(R (R Z5372 u63 63) u127 127),Z1367,Z1367⟩,⟨(R Z2098 u120 120),Z6718,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2975 124),(R (R Z7355 u16 16) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z750,(R (R Z4732 u63 63) u127 127),Z750,Z750⟩,⟨(R Z1568 u78 78),(R (R Z5686 u63 63) u127 127),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2301 45),(R Z6850 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,(R Z7492 u30 30),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39315 ok39315)
