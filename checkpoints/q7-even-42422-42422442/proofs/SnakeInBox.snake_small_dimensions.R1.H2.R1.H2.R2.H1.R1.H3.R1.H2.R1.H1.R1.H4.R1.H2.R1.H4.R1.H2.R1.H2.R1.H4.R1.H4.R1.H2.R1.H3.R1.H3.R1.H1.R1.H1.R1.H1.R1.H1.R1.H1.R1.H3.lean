import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004410481660166204) (lf 57349) (lf 57349)) (lf 167130062790702) (lf 9224371956932425629850) (lf 3424599)) (node (node (lf 11476787339) (lf 8560090981101837107236) (lf 11476787339) (lf 11476787339)) (lf 11585104751533025017882) (lf 15906726059) (lf 138548666662936)) (node (lf 7748434236364146507923) (lf 1026937276964839556) (lf 139104664330421) (lf 139651667968076)) (node (lf 1324114369164197927) (lf 14027448521) (lf 9445881521099197104318) (lf 1062972117136277518))) (node (node (node (lf 2483200005) (lf 1071979320820219984) (lf 2483200005) (lf 2483200005)) (lf 7852171315) (lf 1892581) (lf 3342701)) (node (node (lf 1171471) (lf 1153051258119880742) (lf 1171471) (lf 1171471)) (lf 69823350956087) (lf 2072813) (lf 139648580960286)) (node (lf 10671562903) (lf 128107668906181) (lf 17114783927) (lf 139649654702126)) (node (lf 12684976293) (lf 134704738771093) (lf 3178765) (lf 1004406082002976804))) (node (node (node (lf 2617368583) (lf 1153029266142167052) (lf 2617368583) (lf 2617368583)) (lf 134702322458773) (lf 6778560549) (lf 3383707)) (node (node (lf 96217938911367) (lf 9002857882564526833714) (lf 96217938911367) (lf 96217938911367)) (lf 140200551768223) (lf 16040960209) (lf 136351119769646)) (node (lf 118757524684936) (lf 59928820162573) (lf 1040507) (lf 1004407179635572744)) (node (lf 26941189349391) (lf 1826967) (lf 3211559) (lf 1004417077253636134))) (node (node (node (lf 110511187370117) (lf 1153019371074240532) (lf 110511187370117) (lf 110511187370117)) (lf 8120623157) (lf 15638257863) (lf 86871082516496)) (node (node (lf 44533509398541) (lf 1153052362329145452) (lf 44533509398541) (lf 44533509398541)) (lf 532529) (lf 9224480056519836713138) (lf 139650191573046)) (node (lf 8191210140077751713934) (lf 12322785372643846045710) (lf 141304224522429) (lf 1004410478438940684)) (node (lf 105015105904807) (lf 1007691) (lf 3522875) (lf 116011630624816)))) (node (node (node (node (lf 1106053) (lf 1071979319478042684) (lf 1106053) (lf 1106053)) (lf 3691421747) (lf 6241820749) (lf 3375457)) (node (node (lf 7453250302387237781643) (lf 1153019372147982372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8389107765) (lf 16846250155) (lf 105563317338136)) (node (lf 117108257235091) (lf 1646665) (lf 9150688575524852891828) (lf 138555109113976)) (node (lf 127005875364007) (lf 114912724066449) (lf 17249067261) (lf 1004392886789505044))) (node (node (node (lf 10000343173) (lf 1071986468652433516) (lf 10000343173) (lf 10000343173)) (lf 3557072917) (lf 1990887) (lf 3252619)) (node (node (lf 43433863667727) (lf 1153029268155433002) (lf 43433863667727) (lf 43433863667727)) (lf 8523341879) (lf 13503584176538450182190) (lf 1572928)) (node (lf 12282159251) (lf 8560262142083443769540) (lf 8121131113) (lf 113262583201856)) (node (lf 15906201741) (lf 9003002018649834406036) (lf 3326221) (lf 1044957720103157796))) (node (node (node (lf 10134610055) (lf 1153055654421626892) (lf 10134610055) (lf 10134610055)) (lf 3691405351) (lf 15906676933) (lf 3506559)) (node (node (lf 7600842271574581174406) (lf 9003074055346641010738) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1144019871287591070) (lf 15906709713) (lf 109963242962996)) (node (lf 10671579283) (lf 114912724082829) (lf 17114816755) (lf 1071979315988381704)) (node (lf 61026184060967) (lf 729173) (lf 3178801) (lf 122606955397162))) (node (node (node (lf 900803497552822404) (lf 1153051256911921172) (lf 900803497552822404) (lf 900803497552822404)) (lf 8120705077) (lf 15503777959) (lf 139647641436176)) (node (lf 114908697059469) (lf 17181450430) (lf 66528305913909) (lf 116561118134336)) (node (lf 204817) (lf 8191291231262545068174) (lf 9445872513900345131196) (lf 1071979316256817164)) (node (lf 131404458746027) (lf 1810635) (lf 3547567) (lf 129757338239024)))) (node (node (node (node (lf 1204359) (lf 1062972120357503038) (lf 1204359) (lf 1204359)) (lf 133053122248883) (lf 16980353229) (lf 3490145)) (node (node (lf 1207006482650996746) (lf 9002947946860493013028) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 16980123837) (lf 1639378441399517284) (lf 98966650126366)) (node (lf 117110136316053) (lf 57729796874249) (lf 8121147447) (lf 100066161770526)) (node (lf 126455515504774) (lf 696403) (lf 17249050873) (lf 1044957719029415956))) (node (node (node (lf 11074117765) (lf 140746615554056) (lf 11074117765) (lf 11074117765)) (lf 103915996995749) (lf 7315726437) (lf 3219847)) (node (node (lf 113809185431691) (lf 1098976173398310960) (lf 113809185431691) (lf 113809185431691)) (lf 106115691372703) (lf 16040943791) (lf 1736788)) (node (lf 1253401) (lf 13893214411) (lf 1153058410315284712) (lf 1004379691844468744)) (node (lf 103365502861452) (lf 974919) (lf 3490079) (lf 1099000915631702052))) (node (node (node (lf 1122313) (lf 1153029266276384782) (lf 1122313) (lf 1122313)) (lf 135802505322663) (lf 15369543845) (lf 86871082516496)) (node (node (lf 1140973581) (lf 1153052359107919932) (lf 1140973581) (lf 1140973581)) (lf 4362592317) (lf 130857723298000) (lf 139650057355316)) (node (lf 4228112399) (lf 130305886822541) (lf 14020088513050675347548) (lf 1004392886252634124)) (node (lf 34637770743847) (lf 991321) (lf 3309873) (lf 1004417077522071594))) (node (node (node (lf 2885804043) (lf 9002776810074652622884) (lf 2885804043) (lf 2885804043)) (lf 1405189058732671028) (lf 16712016103) (lf 98966247473176)) (node (lf 936828446616682632) (lf 11953940561512800755716) (lf 136905641320629) (lf 112163608428616)) (node (lf 160532187619332) (lf 44535523156041) (lf 1720444884832141374) (lf 1004396184921784334)) (node (lf 131403384938639) (lf 2056415) (lf 3424585) (lf 855781791305809970)))) (node (node (node (node (lf 2483101701) (lf 1062972120760156228) (lf 2483101701) (lf 2483101701)) (lf 1482805) (lf 193520221225040) (lf 3178861)) (node (node (lf 13758472331) (lf 1153055656032239652) (lf 13758472331) (lf 13758472331)) (lf 4362592311) (lf 1639378441399468108) (lf 112160789856286)) (node (lf 954862087049461892) (lf 128107132035271) (lf 16712130791) (lf 139648580960286)) (node (lf 11745452171) (lf 1744981) (lf 3252619) (lf 1004396186398179364))) (node (node (node (lf 13221798021) (lf 6567779557548658819084) (lf 13221798021) (lf 13221798021)) (lf 134702322573477) (lf 7852630117) (lf 3441021)) (node (node (lf 113810124972175) (lf 140750642249776) (lf 113810124972175) (lf 113810124972175)) (lf 140200686117023) (lf 16040714415) (lf 98967723868206)) (node (lf 84122707067016) (lf 1053955576194228362) (lf 1153058410180968664) (lf 1004393985495842824)) (node (lf 129754989887628) (lf 1777815) (lf 3260709) (lf 122606686961702))) (node (node (node (lf 110510650499207) (lf 1153011674492731412) (lf 110510650499207) (lf 110510650499207)) (lf 1107986125593821334) (lf 7449927751) (lf 112159850332176)) (node (node (lf 44533509398543) (lf 1153035866970128452) (lf 44533509398543) (lf 44533509398543)) (lf 4362592305) (lf 16577896691) (lf 113261912113206)) (node (lf 999886538786652302) (lf 8707854109071898083468) (lf 141304224768189) (lf 1004400582834143244)) (node (lf 61026049810447) (lf 14564368537) (lf 3277113) (lf 1099000916034355242))) (node (node (node (lf 10403029131) (lf 140748494602276) (lf 10403029131) (lf 10403029131)) (lf 4094058539) (lf 7449976939) (lf 112160387203096)) (node (lf 10403094675) (lf 125908377215173) (lf 139104933028053) (lf 139651399532616)) (node (lf 15369412773) (lf 5436448841) (lf 141304358985919) (lf 1004407180038225934)) (node (lf 1071961176664260750) (lf 1728667) (lf 3457359) (lf 1098994319501459506))))) (node (node (node (node (node (lf 90117) (lf 1004417078730031164) (lf 90117) (lf 90117)) (lf 167129056133136) (lf 761941) (lf 3359067)) (node (node (lf 13624270987) (lf 8707664933691781955620) (lf 13624270987) (lf 13624270987)) (lf 1548349) (lf 16846282987) (lf 139648178307096)) (node (lf 1220629) (lf 5302198343) (lf 9298276040563618513108) (lf 136353267253326)) (node (lf 1324114368627269638) (lf 114912858284177) (lf 9445881518900173848766) (lf 1071979316391034894))) (node (node (node (lf 4630683653) (lf 1062977070374420584) (lf 4630683653) (lf 4630683653)) (lf 64324987412517) (lf 1925349) (lf 3162479)) (node (node (lf 25840603766799) (lf 140748897255466) (lf 25840603766799) (lf 25840603766799)) (lf 69823350956079) (lf 1941709) (lf 1425454)) (node (lf 10268893319) (lf 128106595131529) (lf 16577781943) (lf 105565196386356)) (node (lf 15906201765) (lf 134704470204565) (lf 3195149) (lf 1004407181514620964))) (node (node (node (lf 9597689991) (lf 1153035863212032012) (lf 9597689991) (lf 9597689991)) (lf 846776247694688404) (lf 16443580645) (lf 3408255)) (node (node (lf 113810124955783) (lf 1153024870645727282) (lf 113810124955783) (lf 113810124955783)) (lf 864796144030826654) (lf 17248936169) (lf 139649654702126)) (node (lf 118757524668552) (lf 59928551661581) (lf 17114833147) (lf 1004417075240370184)) (node (lf 61026184060971) (lf 1630359) (lf 3227943) (lf 1044957720237375526))) (node (node (node (lf 110511187435657) (lf 1153024868632461332) (lf 110511187435657) (lf 110511187435657)) (lf 8120705079) (lf 15638257831) (lf 95667175669776)) (node (node (lf 3288473609) (lf 1153055660864077932) (lf 3288473609) (lf 3288473609)) (lf 141300197744829) (lf 2007157) (lf 109964048269376)) (node (lf 253977) (lf 12322920481182758551566) (lf 139104664527037) (lf 1004417075508805644)) (node (lf 96218744414351) (lf 1007643) (lf 3195197) (lf 122608700391472)))) (node (node (node (node (lf 1138821) (lf 1004410481794383934) (lf 1138821) (lf 1138821)) (lf 11289920813158069854226) (lf 8389369941) (lf 3408225)) (node (node (lf 1155085) (lf 9002857874867945439268) (lf 1155085) (lf 1155085)) (lf 68723839311925) (lf 15772246187) (lf 136349643374616)) (node (lf 117110136283283) (lf 57729259987013) (lf 9298262528114529304756) (lf 139654620758136)) (node (lf 127005875298439) (lf 14027432081) (lf 17249067257) (lf 1004396185324437524))) (node (node (node (lf 11074084997) (lf 1099008066416705644) (lf 11074084997) (lf 11074084997)) (lf 7852171301) (lf 1990891) (lf 3424633)) (node (node (lf 81604190059559036492267526) (lf 1153035865225297962) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8523341871) (lf 13503516619794991923246) (lf 1638472)) (node (lf 10671546503) (lf 7969930299079227113608) (lf 13872496543863466164312) (lf 136352327729216)) (node (lf 12684927117) (lf 9002984002601856041108) (lf 3162383) (lf 1062972118612672548))) (node (node (node (lf 11208351879) (lf 6567779558648170446862) (lf 11208351879) (lf 11208351879)) (lf 4228309031) (lf 15906676901) (lf 83572547584016)) (node (node (lf 7600842271574514024582) (lf 9003083062545895768114) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 9371810785588483047582) (lf 17248919761) (lf 112162266251316)) (node (lf 10671579275) (lf 112713566560397) (lf 17114816747) (lf 1099000913752653832)) (node (lf 34637904994319) (lf 5973385289) (lf 3211569) (lf 1004406082405629994))) (node (node (node (lf 1138699) (lf 1153055654958497812) (lf 1138699) (lf 1138699)) (lf 8120606745) (lf 1908841) (lf 86871619387416)) (node (lf 114908697059465) (lf 17181450428) (lf 68727329169461) (lf 136352327729216)) (node (lf 532505) (lf 8781650092566125297806) (lf 9335178535360133824700) (lf 1099000914021089292)) (node (lf 131403384971407) (lf 2056413) (lf 3227973) (lf 130856849883184)))) (node (node (node (node (lf 1204363) (lf 1071979319612260414) (lf 1204363) (lf 1204363)) (lf 1089971177462849682) (lf 1827023) (lf 3514795)) (node (node (lf 1207006482449645572) (lf 1153035864822644772) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 16980091061) (lf 1639370194860933196) (lf 100066161770526)) (node (lf 117110136283269) (lf 99135754527527676485877828) (lf 8523800631) (lf 105563719991326)) (node (lf 126456052375686) (lf 1745107) (lf 17249050817) (lf 1062972117538930708))) (node (node (node (lf 13221601413) (lf 9002812823478508863496) (lf 13221601413) (lf 13221601413)) (lf 103915996995733) (lf 7852597349) (lf 3375485)) (node (node (lf 87420906365063) (lf 140749434142768) (lf 87420906365063) (lf 87420906365063)) (lf 140200686117047) (lf 17114718439) (lf 2031736)) (node (lf 204821) (lf 15772262603) (lf 1153058410315284696) (lf 1004380791356112904)) (node (lf 129754989936804) (lf 12618104419557378146326) (lf 3178789) (lf 140751649669156))) (node (node (node (lf 9739988966106397196292) (lf 1153051256509267982) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 855784546461073558) (lf 1892455) (lf 1179664)) (node (node (lf 26939175854093) (lf 1153055657642852412) (lf 26939175854093) (lf 26939175854093)) (lf 35738356260913) (lf 140753462198480) (lf 105565330604086)) (node (lf 10551816850382935736334) (lf 8707854109071898132676) (lf 14020088513050675216444) (lf 1004393985764278284)) (node (lf 25841409253391) (lf 729113) (lf 3326257) (lf 1044957720505810986))) (node (node (node (lf 2885902347) (lf 1153014974101405732) (lf 2885902347) (lf 2885902347)) (lf 1405189058732654616) (lf 16712016101) (lf 100065759117336)) (node (lf 114358941237388) (lf 11953940565910847266820) (lf 139104664576213) (lf 116561655005256)) (node (lf 160535408967717) (lf 5436465229) (lf 1720444884832075838) (lf 122605076348942)) (node (lf 131404458745999) (lf 1826971) (lf 3375437) (lf 1004410480989077554)))) (node (node (node (node (lf 1409392645) (lf 1071979320014913604) (lf 1409392645) (lf 1409392645)) (lf 4094074931) (lf 843877) (lf 3195245)) (node (node (lf 9731940485) (lf 9002812839971183280166) (lf 9731940485) (lf 9731940485)) (lf 4362592303) (lf 16980484325) (lf 116558836432926)) (node (lf 954862087250813060) (lf 128106595147913) (lf 16712130743) (lf 109962840309806)) (node (lf 15772016811) (lf 102762974726248130400632900) (lf 3350935) (lf 122606552743972))) (node (node (node (lf 1105927) (lf 9002749775282748817420) (lf 1105927) (lf 1105927)) (lf 134702322573461) (lf 7315693637) (lf 3506557)) (node (node (lf 113811198713999) (lf 140753326932016) (lf 113811198713999) (lf 113811198713999)) (lf 105015642808479) (lf 9372022478413690945710) (lf 100067235512366)) (node (lf 972861642219094152) (lf 1679437) (lf 2056315) (lf 1004396184519131144)) (node (lf 1433647) (lf 2023635) (lf 3309861) (lf 1004406082137194534))) (node (node (node (lf 110511187370119) (lf 1153014973027663892) (lf 110511187370119) (lf 110511187370119)) (lf 1107989974220062870) (lf 7449927719) (lf 116557896908816)) (node (node (lf 1140957193) (lf 1153051260133146692) (lf 1140957193) (lf 1140957193)) (lf 4362575921) (lf 16443662515) (lf 116560447045686)) (node (lf 999903581552459926) (lf 61028331806735) (lf 139105067245757) (lf 1004406080392364044)) (node (lf 61027123585063) (lf 16711885001) (lf 3359035) (lf 122607492284464))) (node (node (node (lf 11476770955) (lf 6936777502612443775012) (lf 11476770955) (lf 11476770955)) (lf 4228276267) (lf 7315742763) (lf 113259898847256)) (node (lf 12013707411) (lf 954875284611965060) (lf 136905641205973) (lf 116561923440716)) (node (lf 125356406513796) (lf 5436448785) (lf 140204578824383) (lf 1004410478573158414)) (node (lf 1071961176664227982) (lf 2056395) (lf 3391829) (lf 1099000916571226162))))) (node (node (node (node (node (lf 155653) (lf 1044957721713770556) (lf 155653) (lf 155653)) (lf 1369129474381430800) (lf 761933) (lf 3490139)) (node (node (lf 11476885643) (lf 8781451909986754379812) (lf 11476885643) (lf 11476885643)) (lf 4362575925) (lf 16040943819) (lf 7084261376612771282968)) (node (lf 46732801155093) (lf 13893181639) (lf 9298276040563618513076) (lf 136353669906516)) (node (lf 1324114369164140550) (lf 14027448465) (lf 9408965512754617893054) (lf 1099000914155307022))) (node (node (node (lf 4630814725) (lf 1071984269629177960) (lf 4630814725) (lf 4630814725)) (lf 4094074917) (lf 1990885) (lf 3285391)) (node (node (lf 43432789811215) (lf 9002812842170206535722) (lf 43432789811215) (lf 43432789811215)) (lf 4228309039) (lf 1957999) (lf 1474612)) (node (lf 12282175639) (lf 128107668971721) (lf 9372063017957968363702) (lf 136351522422836)) (node (lf 12684976269) (lf 9003002018649834406084) (lf 3244301) (lf 1004410480049553444))) (node (node (node (lf 11208302727) (lf 1153049057351761932) (lf 11208302727) (lf 11208302727)) (lf 1098981675319459988) (lf 15638241477) (lf 3441023)) (node (node (lf 7600770206283894702214) (lf 7674701316454277955634) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1144019871287656622) (lf 17248936145) (lf 100067638165556)) (node (lf 1269787) (lf 100344237589254090412032012) (lf 16980599027) (lf 1044957718224109576)) (node (lf 34637904994343) (lf 2023575) (lf 3162411) (lf 1062972118746890278))) (node (node (node (lf 7379382255801213173892) (lf 1153029266679037972) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8120623129) (lf 16040911015) (lf 112159850332176)) (node (lf 44533509398537) (lf 12953567420) (lf 68727597867093) (lf 112163071557696)) (node (lf 253969) (lf 12322920481182758518798) (lf 139104664395965) (lf 1044957718492545036)) (node (lf 131403384971431) (lf 12765696388744587329562) (lf 3244349) (lf 122609505796144)))) (node (node (node (node (lf 1204357) (lf 1004417078864248894) (lf 1204357) (lf 1204357)) (lf 100617462112403) (lf 14832804045) (lf 3440993)) (node (node (lf 1206973497100812292) (lf 7674701308757696561188) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1423205656265465908) (lf 9224444023324234301610) (lf 9150539907251877609496)) (node (lf 99516071190661) (lf 57729796874309) (lf 9298276040562678857908) (lf 139654889193596)) (node (lf 100067236438150) (lf 14027399313) (lf 141304358969537) (lf 122605479002132))) (node (node (node (lf 13221568645) (lf 1152998479547695112) (lf 13221568645) (lf 13221568645)) (lf 7852171285) (lf 133056612319460) (lf 3449251)) (node (node (lf 87420906365067) (lf 1153051258388316202) (lf 87420906365067) (lf 87420906365067)) (lf 8523341855) (lf 13503584176538449985582) (lf 1671244)) (node (lf 12282224791) (lf 8560262138234951729288) (lf 141303956283625) (lf 139651667968076)) (node (lf 15906152589) (lf 729159) (lf 3408159) (lf 1071979317867429924))) (node (node (node (lf 11208417415) (lf 1153011674090078222) (lf 11208417415) (lf 11208417415)) (lf 105015642841255) (lf 16443547845) (lf 5829855753602429288464)) (node (node (lf 1187857) (lf 1153055656971763762) (lf 1187857) (lf 1187857)) (lf 1144019320927797406) (lf 17248886993) (lf 136351522422836)) (node (lf 86871821664394) (lf 121510062301325) (lf 2072701) (lf 1004380791624548364)) (node (lf 61027123601455) (lf 8120901717) (lf 3244337) (lf 1004407181917274154))) (node (node (node (lf 1006739467) (lf 6567788577942053109796) (lf 1006739467) (lf 1006739467)) (lf 8120705049) (lf 1621361843598311524) (lf 1245208)) (node (lf 114908697043081) (lf 1613893) (lf 139104933028083) (lf 138551351017536)) (node (lf 532497) (lf 8781650092566125265038) (lf 9445872510601273245884) (lf 1004392886386851854)) (node (lf 105015105872015) (lf 1810587) (lf 3293509) (lf 134155384815664)))) (node (node (node (node (lf 80273610948740) (lf 1004417079266902084) (lf 80273610948740) (lf 80273610948740)) (lf 133052988022930) (lf 2089183) (lf 3228009)) (node (node (lf 1207006482650996740) (lf 1153049058962374692) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 138551351550132) (lf 1639378441399517260) (lf 105563719991326)) (node (lf 810731505810817156) (lf 99135164195684672269221896) (lf 16712130803) (lf 113260301500446)) (node (lf 1400875) (lf 1990867) (lf 17249018049) (lf 140751649538068))) (node (node (node (lf 11074183301) (lf 1153019370268934152) (lf 11074183301) (lf 11074183301)) (lf 134702859460787) (lf 7047258181) (lf 3391869)) (node (node (lf 113809185431687) (lf 855787287454646320) (lf 113809185431687) (lf 113809185431687)) (lf 106115691307167) (lf 17114718415) (lf 2064508)) (node (lf 1677893641) (lf 15772278987) (lf 1121531563521933528) (lf 1004384089891045384)) (node (lf 129753781928076) (lf 1827033) (lf 3195173) (lf 140752454975524))) (node (node (node (lf 9740205143286557491204) (lf 6567779561946705330196) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1107989974220161190) (lf 7449944167) (lf 100065222246416)) (node (node (lf 26939175854089) (lf 9002947961154144174142) (lf 26939175854089) (lf 26939175854089)) (lf 4362592305) (lf 140753327947984) (lf 109963377180726)) (node (lf 105014032031887) (lf 8707800064226900869260) (lf 14020088513050138345532) (lf 1004396184787566604)) (node (lf 61026049810471) (lf 14564368585) (lf 3227955) (lf 1062972119015325738))) (node (node (node (lf 5033517067) (lf 801730896981262372) (lf 5033517067) (lf 5033517067)) (lf 4228358195) (lf 16712016073) (lf 105563317338136)) (node (lf 114358941237384) (lf 11953940565911115702276) (lf 134706483601589) (lf 136352864600136)) (node (lf 160535408844804) (lf 5436465225) (lf 1720444884563640382) (lf 1004400582968360974)) (node (lf 1071961176664260774) (lf 1728715) (lf 3391821) (lf 1062972119552196658)))) (node (node (node (node (lf 2483134469) (lf 1099000917779185732) (lf 2483134469) (lf 2483134469)) (lf 3557187621) (lf 876645) (lf 3244397)) (node (node (lf 13758505101) (lf 1153019372282200102) (lf 13758505101) (lf 13758505101)) (lf 4362592287) (lf 1941733) (lf 136350046027806)) (node (lf 3691241495) (lf 128107132035269) (lf 16577880247) (lf 112161863598126)) (node (lf 15771984011) (lf 102762089264516544363790356) (lf 3227913) (lf 950357388916310052))) (node (node (node (lf 1006706695) (lf 140746883989516) (lf 1006706695) (lf 1006706695)) (lf 103915996881045) (lf 7315693605) (lf 3539325)) (node (node (lf 96217938911371) (lf 140753863868464) (lf 96217938911371) (lf 96217938911371)) (lf 140200551833775) (lf 16040960233) (lf 105564793733166)) (node (lf 118757524684948) (lf 59928820162629) (lf 8523849851) (lf 122604673695752)) (node (lf 26941189349415) (lf 1827015) (lf 3326245) (lf 1004407181648838694))) (node (node (node (lf 84122371432581) (lf 140747420860436) (lf 84122371432581) (lf 84122371432581)) (lf 4362526773) (lf 16040927463) (lf 136349106503696)) (node (node (lf 26939175837705) (lf 1153051260938453072) (lf 26939175837705) (lf 26939175837705)) (lf 532541) (lf 16577880243) (lf 136351656640566)) (node (lf 999903581552459918) (lf 61028197556239) (lf 141304224719037) (lf 950363984375562252)) (node (lf 61026049777679) (lf 14564270233) (lf 3391803) (lf 122608163455024))) (node (node (node (lf 13624254603) (lf 7231925407792333471780) (lf 13624254603) (lf 13624254603)) (lf 11584834534455200006170) (lf 7449960491) (lf 116558433779736)) (node (lf 12013723795) (lf 1026932878649892996) (lf 136905641074869) (lf 136353133035596)) (node (lf 1368103) (lf 5436416017) (lf 9445881521099734106334) (lf 1004417075643023374)) (node (lf 35737416622097) (lf 1663131) (lf 3424597) (lf 140752455090226))))) (node (node (node (node (node (lf 90119) (lf 1062972120223285308) (lf 90119) (lf 90119)) (lf 167130062790672) (lf 1024093) (lf 3318163)) (node (node (lf 13624500363) (lf 9002812838871671652388) (lf 13624500363) (lf 13624500363)) (lf 8389140541) (lf 16040943787) (lf 98966247473176)) (node (lf 99516071190675) (lf 1035941177416278150) (lf 9298276040563618382004) (lf 139652204838996)) (node (lf 100617059360903) (lf 14027432137) (lf 141304359002361) (lf 140752454795278))) (node (node (node (lf 9463472261) (lf 1099005867393450088) (lf 9463472261) (lf 9463472261)) (lf 7852236853) (lf 1925351) (lf 3482023)) (node (node (lf 43433863553039) (lf 1153024870108856362) (lf 43433863553039) (lf 43433863553039)) (lf 4228309023) (lf 69826438094895) (lf 1490998)) (node (lf 10671546515) (lf 128107132035209) (lf 2039929) (lf 112163071557696)) (node (lf 15906349227) (lf 8117540287063797563540) (lf 3293453) (lf 1004417077119418404))) (node (node (node (lf 13355786375) (lf 1153051256375050252) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 15638241445) (lf 3473791)) (node (node (lf 7600842271574581174410) (lf 8781505960878864318514) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1144019871287656606) (lf 17248919785) (lf 105565196386356)) (node (lf 253979) (lf 100344827939109294114947084) (lf 16980599019) (lf 1062972116733624328)) (node (lf 26941189316623) (lf 9076798002143725928598) (lf 3195179) (lf 1071979318001647654))) (node (node (node (lf 900799099506311300) (lf 1153035863748902932) (lf 900799099506311300) (lf 900799099506311300)) (lf 4362510361) (lf 16577781927) (lf 113259361976336)) (node (lf 79724190736521) (lf 140750441922748) (lf 68727597867061) (lf 113262583201856)) (node (lf 532511) (lf 131405532717199) (lf 9445872513900345131228) (lf 1062972117002059788)) (node (lf 105015105904783) (lf 1827037) (lf 3350935) (lf 127558314950704)))) (node (node (node (node (lf 1138823) (lf 1044957721847988286) (lf 1138823) (lf 1138823)) (lf 100067639189650) (lf 16980353237) (lf 3473761)) (node (node (lf 9887797105876965343236) (lf 1153029267752779812) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12953559221) (lf 1941613) (lf 1294366)) (node (lf 117108257235077) (lf 57729259970569) (lf 8523817079) (lf 95668115193886)) (node (lf 126456052433063) (lf 941365585509941392) (lf 17249067201) (lf 1004410478975811604))) (node (node (node (lf 10000375941) (lf 1153011673687425032) (lf 10000375941) (lf 10000375941)) (lf 64325524299813) (lf 1876069) (lf 3187075)) (node (node (lf 96216999387275) (lf 1153055656434892842) (lf 96216999387275) (lf 96216999387275)) (lf 106115691372719) (lf 17114718443) (lf 1687630)) (node (lf 12282159239) (lf 5302231115) (lf 9445854497302812360920) (lf 139651802185806)) (node (lf 15906349197) (lf 974937) (lf 3440927) (lf 1098994318561935396))) (node (node (node (lf 13356032135) (lf 9002812826777043746830) (lf 13356032135) (lf 13356032135)) (lf 135802505322675) (lf 16443547813) (lf 7084234350616960499728)) (node (node (lf 9346855575561) (lf 1153025970828460092) (lf 9346855575561) (lf 9346855575561)) (lf 1581121) (lf 140753462198504) (lf 138550545711156)) (node (lf 1302559) (lf 130306155323533) (lf 68727329366077) (lf 1004384090159480844)) (node (lf 61026184060943) (lf 729161) (lf 3260721) (lf 1004410480452206634))) (node (node (node (lf 2885787659) (lf 6567806592340562624548) (lf 2885787659) (lf 2885787659)) (lf 1405158271735988248) (lf 1621353597059760200) (lf 95667712540696)) (node (lf 79724123619464) (lf 46734412161093) (lf 136905641320661) (lf 139650862661696)) (node (lf 1351717) (lf 1712209) (lf 1720444884832141422) (lf 1004393985898496014)) (node (lf 131404458746023) (lf 1827019) (lf 3408201) (lf 17181696048)))) (node (node (node (node (lf 1089541) (lf 1044957722250641476) (lf 1089541) (lf 1089541)) (lf 133053122240658) (lf 1826975) (lf 3342697)) (node (node (lf 9731940491) (lf 1153051257985663012) (lf 9731940491) (lf 9731940491)) (lf 1564735) (lf 13429788191944845590604) (lf 109961766567966)) (node (lf 954862087250813074) (lf 128106595147973) (lf 17114800375) (lf 138549069316126)) (node (lf 1342130966160039946) (lf 1728659) (lf 1157564759124410560) (lf 1004393987374891044))) (node (node (node (lf 13221666949) (lf 1153055654153191432) (lf 13221666949) (lf 13221666949)) (lf 99517816152213) (lf 7047258149) (lf 3416479)) (node (node (lf 96217938927759) (lf 140750105313328) (lf 96217938927759) (lf 96217938927759)) (lf 140200686117039) (lf 17114718383) (lf 2080894)) (node (lf 204809) (lf 13893197963) (lf 1153058410315186392) (lf 1004392885984198664)) (node (lf 129754989936780) (lf 2023641) (lf 3227941) (lf 1004396186532397094))) (node (node (node (lf 84122371432583) (lf 9002749779680795328532) (lf 84122371432583) (lf 84122371432583)) (lf 1107989974220161174) (lf 7047274535) (lf 105562780467216)) (node (node (lf 3288473615) (lf 1153051259730493502) (lf 3288473615) (lf 3288473615)) (lf 532543) (lf 7852679219) (lf 112162400469046)) (node (lf 105014031999119) (lf 8707854109071898132620) (lf 114852565098911132447113276) (lf 122604942131212)) (node (lf 34637770743823) (lf 16711885013) (lf 3227961) (lf 1071979318270083114))) (node (node (node (lf 9597722763) (lf 1098968476816900132) (lf 9597722763) (lf 9597722763)) (lf 4228358187) (lf 1117020816129425608) (lf 109961363914776)) (node (lf 114358941221000) (lf 117111747322053) (lf 139104933028069) (lf 138551887888456)) (node (lf 12148056197) (lf 5436465169) (lf 141304358985967) (lf 1004406080526581774)) (node (lf 1071952929991475342) (lf 2056403) (lf 3359055) (lf 1071979318806954034)))) (node (node (node (node (lf 4630618117) (lf 1044957723055947856) (lf 4630618117) (lf 4630618117)) (lf 3557187605) (lf 876647) (lf 3309933)) (node (node (lf 918813498284261508) (lf 1153024869840420902) (lf 918813498284261508) (lf 918813498284261508)) (lf 8523358271) (lf 16980484301) (lf 138549069316126)) (node (lf 10268893331) (lf 114912455598217) (lf 17114783975) (lf 113261375242286)) (node (lf 128654538793098) (lf 102762974726248130400632852) (lf 3293449) (lf 1004400584444756004))) (node (node (node (lf 2617319431) (lf 9002812825677532119052) (lf 2617319431) (lf 2617319431)) (lf 134702859460757) (lf 7852564517) (lf 3359103)) (node (node (lf 113810124955787) (lf 7010609522600271380530) (lf 113810124955787) (lf 113810124955787)) (lf 140200551833759) (lf 17248936173) (lf 109962840309806)) (node (lf 972861642219094152) (lf 44535388872717) (lf 1024123) (lf 1004406080123928584)) (node (lf 34637904994347) (lf 2023647) (lf 3162407) (lf 1004410480183771174))) (node (node (node (lf 110510650499205) (lf 9002812830075578630164) (lf 110510650499205) (lf 110510650499205)) (lf 3691421721) (lf 16577798375) (lf 139647641436176)) (node (node (lf 3288473613) (lf 1153051262549065832) (lf 3288473613) (lf 3288473613)) (lf 4362575921) (lf 16846315699) (lf 138550679928886)) (node (lf 999903581552427150) (lf 12322920481182758551622) (lf 141304224653501) (lf 1004407179904008204)) (node (lf 61027123585039) (lf 16711884953) (lf 3506491) (lf 122608297689136))) (node (node (node (lf 10403045515) (lf 7674647265562168016932) (lf 10403045515) (lf 10403045515)) (lf 11585104751533025017898) (lf 16040960235) (lf 136349643374616)) (node (lf 12013756563) (lf 1026937276696404100) (lf 139104664461525) (lf 138552156323916)) (node (lf 1324087980348203014) (lf 114912858317001) (lf 9445881521099733975230) (lf 1044957718626762766)) (node (lf 1369129474381430800) (lf 2056347) (lf 3490133) (lf 1004407183125233724))))))
set_option maxRecDepth 524288 in
private def p14760 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5861e2816092d316344b4463d8a7e25ea0a5c90305e102fe0a580bf02b10c1e18383c68bc30a042f0863c934f04940a049a592a2186a4d1c063027126861978600933f00cc17d499d860618a2498c40307920de41778930818302d400a40bd817a030400a499b8b16145c29b45878b0e150c4ccc5170af9265e289862e8c1f17e43074995824205024c4c2bf02b5250601982fc8b0b148415f858480cb010c032493d802204521f0c3e10add0c2e185852a8bdf17bc1cd49338a8215c6287857086cf120c1b383388c4704bc31148ef91de0e6a498c39d11da190630584188c6f049c00a46318a1e18be29e85708aaf014418a450d89c6123c2ab45078a1a109428345b782ea16dc103462d920205d22bfc5210afd18ae22282fc8c530cbc1af46258a3614d2194c305065101a60348029005a0eaa023c12f008e0f1a311c129002913be277893c8c370f644c440b387be02ca30bc12d1265184e2c5894086db104c1b645e9888224c229cc4310a710bd621d82f4873f0e441cf439b87220e6a2f0c5e90bc10f9630983e48b3b18a42ce45d78c52175a2f1c6310bc516d631885b48c0f18c430d43b38c5a0eca302c62d0c5517d631b85f48c03190430045db8c82176a2f3c5e70c2d167e303859e8bb318942ec46038c5e188a2d5c62f0b550f9630283e48c03180c1f243b38c020eca296c4430a5925861ea840d12c1264e090815a85f3103c17c451f882a147a4c0c3df130113861ca84e082030e5c08043a787260e9a1d5c39307550da6209836886d7104c1b54585882a16122bec4150af9160620a8580828704940a1415f882e057a0acc41702b1056e20b815a8aff10542bf4583882a160a4c8c3db08ea14d24a1c12d0576058620b816086630cc41ab415d882e057217cc39309fe0be228fc51f1285263e22f8476931b0f1409e498b8a7a154c23a84e30a69262609e8141021225c24a8c41712a113c6031812111e102ce28b85330a6e13c44a040ad815a02cc00a4987822225e24c2c5470a8a10b22f8c62d0be118fe320863f0ae1175631485d49307150415485130ae1260628d853692df048420b80b701ea056402b805d029223ca4b3c417060a0e0c4b3450187b21402497c417057e24ba1cec391073925a628b85328a0314044b743a98726103c1d445ff8c2617fa2fbc6410bed14be2978969128125861c9896088d30e4c23443a58822127c2b342f985f20e924bfc59109a525be1c9840f12dd13d6090841702b2050409e80ad020e25c2089c4f50859042e089810b00290956279842c84a7094c1e2825492fb14fc273897b8512154a4bcc12512ef0f6409e4975872213941cf497380c623c24b8c05d00ae0052313c50f1291177631b85dc87530f641d445f98c4e17e24b7c11107510db61c2836c92ab146c2994933882e0ac4499804302bd24ce20b82b112aa24cc0a4801492db0aec12b496b882a0ae42bf83ff02b525a61ca854909c1259e05c836892cb0e4c20683a892c70e4c1d4496185ee0e924afc39307491846309861092bb03ec107494188e625024adc209117d256625784b30859255e1ef813c92ab105c158812d02b5254e1ef893e92a3052c0568158928f0f6c23a85368bf7251c2fd494f8c8218fa31ac6370c6917f62fe85530c5a18e22f7c5fb0c6e17ba4a6c209050125161ef8944929718b42fe49498a7a24e42b88635128f18dc3214945824204f24a1c45d0af923ae47586349283145c20a8471085a152c257857c927f049409e493d872613ec241842c89ef13b427b842c8b63184c2d8493b824a148412b49398a7a154a49bc4fd126b0f5c29949338296056a498c02502e911a620682f7074d119e2348467078d24be290857e925b10ac07f8214925701140c84621833610b218bc445062e11da2e3c5b50c62172c10145c1809606322dbc6210b6915b62b685b68a0b113428241d988fa07642dfc071032d074e02081d30b7e060c20d841f02e6249449345bf8b7e170431786310b66171c0b9841d124d24a607d823b11fd249e03881d3032d0bd61a182f4924b0d642d945ed8c0e17b2491c4510b65248634881630ce1247e23d8496923b117c216422f887e08bc0b9453988f21242242c037090914c629883b70a711856314861492370b8410049198872153c48945e581a607fa2b6c6290bc9122624484008ad315a41f5856c922f013c1e349158676027a489c4910402188430d4911809606422d1c08d040a168c310c6310b95170e04088e88b37166c31044518c5e16fa01cc03908a205ea2ccc5990b85243e16f8200921b0b54100490b8b7e18bc2e4490989b61412296c55d0a5a1412483c6310b8d171601c845105f90fa601c845105fd0d6631785c486ab0d641f48354920b125c049861f8c3e169e30385a6920716942f5c6290bd5240631485b691ff136c10a40c98082074c0c140c7818e003c06448fd807e23ee22b818291f3021c20048f7810223d6240819e8643119423f84ba862f0c8418b83c68fc31f8c3f083c68ebb1d743af83c691e7052c00a4485874611341804483890a120c20048f187ba0502477c60b11db18dc2fd48eb8c6e182a1a2c32f06890dfe209830506620dfc1b448e9890e067a473c5210591050e1ef81408273050c1dc813880fb11ec248407980f201f4200421381f6084a472c02f013d) (ReplayFast.packedGroup 6 0x8bc3f080210fda0d44242878c86b7105420b872106030ab438741f78e8e1e4c415881903eb0e8c4e84113920205ca074c1790ea2044c07489f506b606ec3cc847d03ea0b3c14787a103661e6c13b87a303ee1db403883010fe907de167847d0376104c20b807703da1e5c22d841b0fea07fc003890a83eb0d6c0fb879b094a06ec3cc8413082e07e40fa80770096031406680e70e6e27741018003000e17342ce813700a507de1ad87990f3607dc0f684310ed907de1ad879b094a06ec2098415082e1e5c0fb845b00ee0b1c123818108a21724101841b819a031402180e30e6d0d6e3cc879b13e61eb40e186a28603036426487a685ab116c0c140ed85921e8a074c64101da03a420a84170e32059433440e982f21d4408980ed01d206ec09887a90f321e6c16a87ab060206bc1ad87a085ab033423d82030b9a17242ce8359032e000c003807100a624643b640ed82f21ea408987990ea20b5432080ed0f32105c20980c70eda1e6c06b81c10cc503b61e083b5013a25cc0a0813d0f36039c07681110eda1e9c4cf81c10f4a0c3438d42d582f2044c3cc875105aa1eac0d7841a886301c406b89dc883719043d087a9077e0f041da813d04f21e7c11d87b10a6a14a4359435b82620b3c10c83c1076a03340ff813d0b9a175c13c82730f3e14a411d87b0860305e43a883010f550c3e16387a286031e6c0d787a105b61aa216ac1bb0432105420b848f06021e84147879b05aa0b1c123864102620b8413782010bb2173a16ac7a305aa105c156871286030a0c0d9411382f21d440d281a90f421eac3cd87670336044c16f81a90f561ea4218879b037606943d08413040217342e586150b32181c18087ad09a211e422a849308de0cec184838f013603b439b830f0f4a0bf429c844d0a9e1ec2180c1bb03d607943b68797008223ea089c1bb13aa1e5c0f281e103c6118c3d687a30eda11e416982010f6a1724301811309560d6c26687a6822708042e586070836274c489833b0a9e1ec422184cd0f4e0cf43d2803302260c024eac9d50eda275c4fac7ad13e7130c3da49d788b6275a4eac1bb00f6104c20b81e703d61e8c3d682d308b608042e68599030600ec01f80c51233039c39b47678f3601ec20984170ece1ca43d689190f2e072422d89d70eda031c06580cd007627524ebc04113ae03644f987a692331ca43d6879b13d624643b649f3899a1ed23b3c76713d61db4396879b0f5a24660e786a28e5b104c20a872c8ecf104c1e08417076a1d643b680c701ce050432047598f2e1ea43cd80d713b11cb6243846509751ca62098415090e117425d40e98826105420b87190e5e1c84054876d018e0274074872d06e61e9a0d1c4a3034504fe27e813e8e4f104c20b870f014a1c7a346c72906e61c9a332c0430189068e209866706e619920bcc64102f20fc41e083e7076a2464141813d04821d643aa876b03461d9c2b5868c92330f041da8919027905e61e083b502f224644f8c13d0c83190420b868e923308f43ad87598782105c1da868f02c6059433686530282041c04b897082f309e40bc847d04720b7c0e189db048208dc3fd89190eb1276e1e08417076a04f43bac68f0c83058c336423987820ed411c417987820ed40bc827904731f6c11b813d0f1a04cc336417982f2105c0d6c1650d1d05e616f820713b627c40d686a905060bac172817902ee194c04b809d07820f9c1da82790eea08dc11c813d12c60c0432083f107ce0a0c2b587810f0a1a362a786b48c83104c1de83b501d2039c19585950d1a1aac35786b10c821ab23bac413077e0f0420b87750fee07cc4bd80cb009609624f8c2df0d520a0c0ca81b70ed212fc17549db8b920d642e6859905be1aa41418413082a07040388197083e11ec13c80c90eb20b944ed81ad0ed21d4c0f7832093b720a43e281ef049a25ea3fac9db03fd1d663ac81ad0fe927be232891093c7037c4f149ed803a05c24f5c413082e020402580ca93d30f7c29b408f803e0bc4481808e93cf00640ba49e588aa27824f1c06f13b9278621b89b9003a05d24efc31f0b89277623e81c30406276e31f819693b3010422b89d7838e2756101890b9216060a4e9c41b083e124a4e0c4a70ae5224e01380e71381219e4338229112527461918445005a0bfa09fc3df0222259409f83aa939f0f3c1ba841880ff03e403f8014939b0f3c2038418875b191c32485f90c220d7c1d6841882770f6402e810f0275272e0cf807b037104fe28d81250a6a04fc4e4c02d088a0c8c17e49c7938e1a72320c3790c81271e0b1867e90bf004c08c485590be221c116885490bf08ac114885e89ff00bc08c449b881e126c27f8566938b101420c49c3857202b24e0c077013d26fe4af8963006e04524dec3c302560da419b801488d30f5423440ad936602b4479c9b302be057409588f2937714fc2a949b988de179c2de464185de100c1a285f50c8126de2a0811a936b058c34849b38292049c0ad49b1871a03da31bc12b0c6d26be288850f0dc126b61db83b912d522fe10482a7051222fa4d5c9010b490c9601b830086330c9418c83c688bf118422f83c68d1b0f241e883d30d1915b60b9856d051926a6289811b823610624bdc417082a0b32483c0d7040d18fe48385ca8b0312dc2c143c5896e160208dc63f0c11045e08d800d022d)) (q (ReplayFast.packedGroup 6 0x6c406c81bb022601dc03a80cb0e76012c0de8738822706ec209841502260c840c18771037a1dba0c1c1c1038e1eda089c7d703821e0a06cc1830fae20243a480750f0601c406c80cd05be07fc3fa85cd083a044a06cc0750f06074c3e38027082a105c06c8825086e05cc2da85cb04f209dc3fb8813049a0d4206cc04500ce0c9c41080d9034501d6209841700e9060e2098417097a060c3e98745035201d43bf41a9897a2014209841503a61f0c19081ef04ee203a0c1c413082a10dc0b985b50b96060c39d873f03521ccc0e9873904ee0c840f787408353104c20b820104060b4c066874103e6031a0c1c413082e13040c1807580ee01d20c1c43702e616d42e58201086e05cc2da85cb068e080a0bec017014a03a410c817d03521da439884bd0eca10dc0b985b308a207ec020c0410ea6079439640418826105c22b8183007601043a6808103d6032a0fdc413082a105c0dd83210ea6071c3a68081045d05f600b80a501d205e410c81b900f607ec2da85cb02fa06ec11d82cb0e9209d43c182db120d0b2e03d81bb11d109d62098417045d08ee0dd8413082e202439f872d0f76071c3bb822f8086032a0fdc173045e10f4403417d840208642098415082e0b3c16c817d05be201c40487ff087a121c39684bb059605cc3dd8453048e16cc228818082fb0b6416f880903d21ffa00bc0a501d20864209841704ea0c9400b81a900f60b4419583a3040205f406380c503ce010c3a082d30e7d05f610c80e9014a09d4192801703520b441958201047605f416c81fb0f7607843ff41fb83f60b7c06b81fe82fb0d3c0be8923045d07ee3b781e104020b4c3bc417d894a105420b817d08b606040fd824706a30b1c1678200847703a4052827504320c9400b81a905a20cac11d820105be0d3a117c5e902e205cc1178021086e07de21e81f6869f201c3bb843d0266248c0b9434785be1ddc06c8802847703a4052827504320c9400b81a905a20cac1008203014a005c06b823a865701ec10c81bb0392073c11d832b0e661e04013843d08f2081c0b980cd0b7a166c48a84928657104c20b80c713d6039c39c42d1835208641928413082e0b440dd81c9039e08ec19580c7019a081a195c01902e216f42cd84130f0210f423c820709261e1c066832b06760e3c18484cd090a1dfa11dc23b13d60b7c3dd432b8826105c06680e5018e1df2168c219064a01ce07182028067104c1d1838e802f086407480a504ea0c940bc81b3002e16cc2dd845106b2180c2f6803300e60b4423f8413082e0cac10180cd01aa03943be8077018a00ec02582d50f810cb623e819686570e8c1a742d180a20ef41da832b09920cb211dc2df0eed01ce11d80250882123c1928073068e0bc423f8203019a0d3c1be82d0869f104c1a7838e85a3104c20b82d0868f11fc20984170676080c066838f06f60b463e8874308fa07640cb877d00d6199203ac0e70cc901ce11d830905e60bc41c8840908fe0b4423e81d9032e01d4039820306f60d1c2f985f70c02150425684a908b20d82168c90f0f9508ee168847d0f9d00ce00b821900660d4422482fd0612121411d4017843205c400b8172847711fc224803306a20bf411d847d0b660d640cb806b013e0e8e066820284771f4c1d1823a890b10dc22a89b902e511fe20984170376070c0e481cf08631edc3b8841b809601dc06543a3863a1f44072820285a3104c20b87cf1002070c0ec819704ee1dec035800710160b543df804b03da032a11dc73b06461f4a00bc43f086e110421780170032008416883a310021e3c40e823b04f21fca1d1c35105fa0e8c242882713921d2a1d1c73506461e42192c5cd0b9224041ac85e902e205cc0018019004210bc20e8437087e10f40fb81a905a2070c0cb42d18f9e1e2c3ec835107460c920fbc1f7104509d605280e902f208643ad81b103ea243c2e6890103bb05c40ee817283eb06ec0e481cf0ea627ac3a641dd887e1dac21b876508821d8400c80210e6207d43a741338082077416a40a5814a03a40bc82190826105c3ab87dd0fbe04cc0d987c9083616cc2de845106b2179c13882750fd607643b980770196012c01d87b903aa0b5213ac413082a105c25e847f064212ec3f384c10f72114c21b846f0fca074c18887730e7a039c063427184e21fac0f781f30f72074c3b94271837611f40ec81970ee6001c0f6813785aa1ee2099c0a50fbe1d5c0748179043206a43f4843d02e616cc22881330376079c0f081e90ee61ee43f5804105a904ce3ee82dd00f61f7c10c87e9087a05cc2dc85d90fba0efc1e089cb12f6108c215824704de09c42938133026e1e342b6873d0a9a153c3f685030476042c0228258841b1d4c3a6804102fd029621880e904321d5c0d487e9087a05cc2d98451095602943dc824b030f06ec0c0817f08b601043f581eb0ee5029610c81a90fd210f40b985b308a212ac0dd85bd0b36180c03d81e503c61fac3b981870a721f7414b8413082a09d43ed820d05a21664156872f014a005404d86688b33105c17287128a7311e420b819308a612a415482ad0e21061e3f484790fba00440c382750fb6085c26d87ed0a9e1242255c07b11d21fac25587b913d61dcc0ef835a8957104c20b845b03b6060c01d804101961dca218c7dd04ee1f2220dc3bd077e0f041da85e902e2) (q (ReplayFast.packedGroup 6 0x172c0b7828f011606d4019803b008100ce10c89ed0b76169c2d9835908a200743e4804b00e601bc04640198032086400b89ed0b6616ac228828f0066014c02a87eb00d61f7c01f87b9007a1dcc0f189ea807b01b401e80cf02a202aa01fc03f05a901ae20a841705920b1c0f08247030e1ee202ac415082e01543ef81e905910156029835b03d607943b987b900da00f406780ab054e061a029c413082a105c0dd82c90fbe0a9402987eb090e12ec396845302261ee2029c1bb03be076c3b989eb0f7100ce00c8219002e27b42da85cb051e105420b80dd0b8e06ec16481bb040e0a6c019881311d21ca43968081101e1ef44ec8778806706ec0e781c90ef227ac3de40198432005c4f685b50b9605bc147808b00a6123c02a81b500ea00cc035806d0032105420b81bb059209d44748779039a1e0a03ac5b50b9601d406f807b0b8e1d040dd81cd11d21d2203dc415082e0b240dd820280eb105420b808103321ccc06f82c900f61d02019c017011605bc029848f051e007410c89ed0b76169c0da80550b6a172c20a841700ea0664164809306760d041a180df014a01ec406880b063e00ca03dc1cb040500ce20b8415051e066416480330396202c4e4807a814b02043be877b13920c7c03d4075843227b42dd85a7003a024c10c89ed0b6a172c1f383b506760d041a18075102a2724016881f014a0c2417d82fd084611340cf89630376042c101804301a61df2052c9e513c2208422b88e903ca1f0203ac343067601d41848327063e205c4f289e11036115c47481e50f7d01d62098415082e00cc1c781bb019a03ac16488e9040e0a6c3bc81cf1025015600b801d043227b42dd85a700a601542d9845108260ef41df83c1076a1cf43e4807501260cec1a083430fca1f8418f838f019a023203dc293051e104c1df8415076a002c0ce819905fa108422684bb099e14d42cb407580d6001c036877304ea06ec0f581e3026e1faa02ac48f02de022c0ca81b480a7005c029805500de065410c89ed0b76169c2d9835908a20074147804b011a01ce037835908a2104c20b80cd01a21dcc06381bb032e107c23e87eb03e21ee4125818080ab1fa40d387c880a7086400b89ed0b6a172c0b7828f011600ec02081b501be16d42e580531052080c20a841703760b243968811038a1f12029c415082e080c0dd81cd05922042020c415082e069c06f80410fae080c0dd81cd05921f32020c2030826105420b81bb05920c843e681c50f6d00ee10c801713da16d42e5803b008206fc00c4041811605bc0ca81b500de27b42da85cb01be277420984151026080c0dd81bd06421ef201dc017043227b42da85cb051e105420b82c90376006606f8202802f086420a841701d2005c1478019007606bc0d280730b6611441ac80410096014c3a387d5102201d4164878103a607643e281ef1051012e3e4804b0fbd014e0d780730b6a172c2de859b0b660d640d2807b00aa11ec0cb807100d610f41018493019a0cec04f8009004e014c39940558e7601d410180d70ee1010610c80730b6a172c02a890d008101ce2f4817102e6008421b843f03ed010639e87e90f9201d421e847b0ee605cc492804080ab01ec39e87c900ea075c3b9403b8eae07742d985b508a2172c02a875500e61d7c48681f500761da2039c415082e0b2416381bb03ce0784123820c80ab1d5c1de83bf082a0f0420b83b500aa1d7416481bb123501560df890c80a7104c20b806b000603140b880cd0b8d01060eb85be803301043ab8041043203a400c81710b660d642288017051e104c20b81af034a1fa43e4804b0fbe014c0eb81bb03a21dcc20d87b880a711ec21e8219003205c42de859b0b76167c2d983590826065c0038493067609ec3ed82330f1a04d402a8053061203341bd838f0fc9012e20a841704e20b22020c21901d200640b885b50b9616cc2288017051e0104025807300f7104c20a841703760b2403d81bf03960714218407b8376104c20b87cd038206f43bc841b0f79012e1de83bf082a0f0420b83b50eaa038c10181bb037e0b243ae4041834a01043b481f500e5010601d80410eca080c39480d503d61d3201dc415082e06ec39682c90ea607143af401781d205e410c8413082a029400b80d9003205c42d985bb0b7a16d4228859f0bce172c01d804b03721da424084bd0eca10dc02081bb0976130422980e50ec5012e0bc80e9014a005c06c8219003205c42d984510b76167c2da85cb0076104c20b807b00e606ec02580cd01aa031c47487828097029400b80d9043203a400c81710b6611442da85cb02f216ec2cf803b00e60b2c0254113807e0612072c31108dd012e052801701b20864074801902e216d42e5880905be081a01dc019036606c401d8113009605f425e80e5040603543bf88fd0edd03961018413082e033407280c703e61304100880d05a6200a0bec415082e20243e3803f02fe091c13b83511025012e209841702fa01dc02580c5019603340f881ed03fe2024169881282fb105420b817d10121e0c06a81ff04f209dc16787f710260934163417d8982080c06a80e50ef9044e20984150f961f5c25e87d311fa1edc19081ef03e21f343b882d301aa07fa01dc413082e06ec08980770196031c01d80cd00a604c432040d9802e029407481790432104c20b817d0366) (ReplayFast.packedGroup 6 0x1d60b880750d09079600581e4829b03e40a6418f92e6047c09181a9031d079604081e4816b0e0c05a432b8102067a0ecc2b903b10ca6090858d0a2e25aa03fc3df028204f4021802900fd0c9e0158255888e05ea112c397072604620a4c12112a2056407a814912e1054e0a3811d054e054a0b0c40f093609542b340838106058210dc21b110e0894460421b8436087444543158bee253c18a42d58a32145421684f705a90c961ef85328643119c183431f880a268218ec86b0452226218ac36506c60ec41f0431387860562188c4f50292042a030c12511e2018430b430f8b22251a16ec2b705b90b1e1e482c682df05240b740878916021a182c127137907e628b858d03f10bf6199848c85f7136c28542f988e614d2016c9d1005a0bfc226853485eb12dc05241e5836e07940d842df8a7a155216ec58f07890b6e1ed898a85af0f5c4b242d588e614c2169c40712f90b4620389388597127c1c38352858f100c1cd429d88d224a44b042918a420acc2c140bb860a02ea146c199036d077620281dc81df022c077427f8d1209ac391427d824a0b1a136c26904da1a1a077c0ef01ee02841b7836084730e2411c40bb817612e41b6427b894606e213cc30306e20c5213bc12512e509d60b181670ce909ce13086d284e3059c354426f85660762125c6450c0a14aa124c6310bf6079a122c38b01ed090e02b8241835203ca11ec38b01e508ee1b8899c83cf102c0f34239813a03da11bc3a70a0a258a118c5210af908be272855283a712d40e9421788461274106c19f0369082e24e844f0369080e01881d683ff178431e41fb824a096a0fcc2b70b0107de12d82530a3a08520c7c0631361063607d8214809b06340c7804d08cd021e043819e83eb0edc1dc825883db0c7431541e7879a25d20f2c44b02f5077e1db83b904ad036629e80d88253094c12d81290429036606c863083bb0cbc1b984a7075a15d20edc373138903062c782ea816b02d407a40b1816203020ecc58f05d1075e227817a83a70e141b541d1897202ec1b541cf87a2101427481c6838b071431941cd8556046a0e5c2ad126507260228066838f0de417788ef083107164a78630837f0de408d41af855a26da0d4c0970136005201dc1670075040608f8100834f0edc4c641a381e613140fc419585ba0b8445b418785ba0b5c17088b4830b190c2ee8280830717bc1894181848a090c26d821682fb0a7c14c86e082f304b415d815e82e70ff40ac417182ce05b432640b38b1602ca0b7c12702b1028e20180a282a304b44c44137803e0bd209ac3d505f104ce2a0829f0ae1044e1ba830306bd020e200808306cd042e090814112a225c2076c59505d503a626680f681bb13ac06e40e58792102c27280dd8bfa0e7a06cc6430c6a154206bc28f05d5035628b858d13d1034e1ef896881a3215410e8856819f0a4417540c7939606ca062c521024a0f1a055c12d04b5029e058833706d102962c5899881470f2420c408987020ca203dc27f07c609f203ac1650c9d01ce246842c80db118c0c7406b87820ed409e4053855e0b92020c3f107de12c4246403f88c6064a01ec47b032d00ce01480668037118c21640198c7e081200bc4630321000600b8001003200fc00d803300a6104c20b868f0d4602a435740338002005c01e8019007e006c01982cf04320f041da86410262050413a808112f6091c02082070b9a175c137405380660b3c3b982070b9a172c2eb85e30eee0b3c10c864113b604c4088828d048209cc35884e50f0900ce2098417019a00cc06380df0ee500ce0298726803700fc0008017011606e40d888f70002005c04581b1037200fc00c82cf043201ac00d80330e521cb425f875913da16d42e587ef01a6081a019c06d0f5a1fac00e89ed01a600ca00dc08b037201ac03a82cf0826128c00d871f0e4e1c741b9866300f601cc079407b8fca132c3f7401b8116104c02981cf094e1e6c33387ef098e006c07740758826105420b87190e5e02a43904073811606e40e785e50b9a240426589ed0f6901ae167876d0ee627b42da85cb00ab037c10340538826105c05380a30e2900fe00b8001007e022c0d8804101160fcc1f783c1076a19044ed80df0282041c329804b015e0222020c7c90fba09e411c403f807e066400b8219008201543cd87df13da079c0f081e90b661dcc3dc80530fd501561e083b50c82276c06f8141020e012a029c451026501060cc80010032005c17281e1055e0f041da864113b6050411b81070082037c025c9710ca501063dc87db04921a9a01fc297007b0004172801880371f9c22a84a3093a132c4f0801b061200b417e403b82da1942019c9ab0119006e3cd87e50fce1f8c18689e480331aa420b81670d1d000620a8417051e000400c82310d52006c14e829f0e31006e00d82e10fbd006e20a841705920efc20a83c1082e0b1c0f682588033000400c828f002e105420b879b00361e8c16481f303ce1eb44f18798803700643cd82d9000b0a3c3544001802e006401e876d00da0a3c10c8415082e1e6c01d80df00660004002801b0f120b8411f823303fe1ec43cf85cd0b92135c2ea85ab041602ac12382a7061d00f61e083b5047a27c201dc019051e005c3b6879b00da037c01982e10b4500ce20a84170376072c07640198032086400b89ed0b6a)))) (q (q (ReplayFast.packedGroup 6 0x2741c5827b036e0fa40438410846f13940e341f9854226a20e9c21d0442226203ac07502d2074a041c3bb010507560ea88b1043a21da0eac22b044221d20e9c07502d6195a0c3c6e502d619e20aec40d066105464df8116825f15242908129052211940c88011025e0ee2098c00912790356251809d06ad031610f888881530314160854907fe1a940a8821102620dd406a86a7080e0a241fd853b0412098434e8147054e0a040b285df0cba16c40a980a103a61c0c05486c1056e12dc46387f106ba0f92098c0c502621a9416081510ce6098433f858d0412101c2a482890a76184c0fc866f054a05741e082b90cd6051c14085db0c660f820aec151026219cc06286a504c219fc2c681d482a309bc06240d58a92184c06a40c5830e1b1c0ae86eb04e6061c06281510af204c449d867482a3061c2a483ff04220544105c2710d2903160c386c70582057437584e7051204c433a8543052a15241f580c5031a08dc10540c58a86061c1608295026219d4363828902ba031436386eb09ce0f64105c50711a503160c381310cea1b1c2a182c10416082436983f7018a049429084151276096415e804f88ce013a105c6c705120a54461415d830e04c433a815d0416145c2a48543082a084417d829906a1082e0ae81870d8e0b0414481310cea150c14a826b0af624ec105426b82ba061c09883510ce9082e22586d282bb061c09886750d8e0b042a1829507fe15e40ae8549088e08420aec93b0da622fc4c9869482631a940c3815d02620ffc13a815104be1b4a0aec15d04d60acc2c682e882bb1a94105825f04d605740b486548417097c0b1869282bb15240fc83530422163415c834712b2152c1ff89c302ba26b4195838f0136082a082c1050dd109ae13589b506a609ac36682650d8909ae135813107fe097c36e8151138d11160b1869e8583150c35a429987fe0fac1eb89350a6e117427741d58af60ba20ddc00d00cd061e2a181d50d9e07540c386b9089e114c1ff82c11325061e2a182cf052a0754143829b088a06ec229854b07fe0a6409081870af223440ac832b114e070c45b445383aa05ac338444f83aa0a660b3869083ab09a40ea829907fe0544220c25d0db90a660ea8167051709a434e41d588820a2c2a182cf052a15240ea8275089e111c108829902ce1a4a227c2cf04ea15e42bd83508897082446141d58a920ffc0a88211089611041458543059e0a540b5816d088a075414c89930ce507561ff81510a960fdc20a85790582230c10486bb0ce619541ef8121009a25440cf81d4889b0b3c13a423787b208da225c297030f150c1678295030d112601a8254888f15241ef81251276063409e44458af615dc46744418a86110412e86de88830d4c2a181670d3d081e06f82e1040d10fe138868e886710ec23c83430925106e22a843308350cb60e1832c886f0e541cb82148863274c236441f805e089220dc52908d910462068356808b08ac02244098812210446c834111b5102620488dd067e211a204c33d0686210a202c12504b10b0e47382c283cb147448e418382d605b4325407780ee079205ac4090305016602c80b4859710f448f41c7880a071a13dc09d04f509fe20882ca84db09b413f4413824204ec05641f1858a0f34166407183e227ba01ec1c100e200f207fc23501fe23fa201c92d09050fd60b4866c83d707ac2e143f3825a07da13ac2750d2a05ac33543af87be26521d6c119002a048c30d42a385460e021b2c373080a0ebc1d884190c1e18a2197c405065e0eb41b2856f0c120ebc20c41cd8a1e0f442a081cc86eb0ae44c94367853e0e0219bc0b706d10c561c5809d066d071e1e481c681a30344110885485cf0dd418a4227856e0b9a10dc21b044e0d9a1e0c58d068d0d7e2ca83df0a36254c1af83c112a90fbe1ff8566864313f41ec832081a3215410f80d080bf017c07b43e7881e257a1f1c11112ed0f86298850d099d0f3615a86a2879704844d243c58946134a1b8c0b906d908ee32385f904750c8608883aa84f300dc0f640ef82220b5a028c37104f201440774303922e0c820c1c3cb05de0dc4181818287830494494825886bf04940a0835f12550efe28c84710a6d0ef621485230773085412b43b580ee23921a8c51706a227a21d1c42908ed0a6614c895a873f04641ec895e868b05441ff858482f302dc0bc40ef86060cbc0778344862b0c54051438f8a2e14ba089c513139e129c30485f7129e0f8408942d789fa0b5a1c4c00f013d0e1e1ef831087070a8c0ee40dd88160f2c06e435b880a0dcc1ad431b878e0c6c0a040c988a20d64064841f124d075646888a703aa227a1c0c40b09ca189a17dc51b07be2604299844305f5041e08f810712ad011610e88c880670114019436982420562062c41501890d9e110822b10f50d962fb894f0c520ec42b7436392a6050c014811886c30ac4172407f80fe057a1afc2af05d10616104818513050d6e253832f075a27021a9c3ff02a1013e027819086a3184c2a480a4869f14fc2f0855283ff14fc104828903fd0c5618a860880b7048c02d88f082b704b40ad431f86e6271418f8608868f145c2c14073872a0fd41fb8072866f128c1aa403b86460cda012c02502ce059432b402580761a52010c0250042219219bc44508ed052605c8385029105c6114821d10c1) (q (ReplayFast.packedGroup 6 0xcc369817d0a26046c1be837706f61b8c37386e5017e0dfa019c121070e146c4c8803304b100061478275000201441c48001000b0a3c1d140018002060c147816900030a3c0008005053e14fc203828302d619fc28783d1069a04cc4a4811b0c92138c1b78611008e076c33b80590cf5013e05c8967060a05ca000c00103060004147816880030a3c29f840700a20a0c000800502d619cc4c186430c9218d430882df091e011c33b838d08ea1344252804f015a0b140f980bb047a19ec1608186809f026c02f4047880e013c4e6400180020a3c29f840700a204b428d8179008e01a414d816b0cde19f41e480890cee03dc304894f0ae6270425282c70cf503de02780a281130a0c23a83db05b62644319863b09c6253c2ff839b13820bb4044867a809f05ac4e78379009e19ea034c53f080e19d41e986bd065e1ac407b86e300d218244a785731382129416386e680d301a405140f7850611d41ed82db132218cc31d84e3129e17fc1cd89c105da02243734069939e0de4373804f8756061a023c51b07260e0c17383d709fa0b5c23a84cd009e011c119806901ed0eae05c823c83e707cc268405f871a017a1d1c0510ddd0e3e0b6865e871305ac34143678242254402542d582ce1a82028c05101660b54226800485ab014416a85170b16251411f832485ab0014055c16b0cd9014600280ab00a205b432e4051800a02ac384838906ce101c27881b90dea1c141e7838f0c12182c30685f70bea17c41a282d50dfa1c0c1778050871f0f3c20c8379068a1bf21c4c005015605ac33f438389fa0f5c3124375888a1a021b9c1eb03690b3e1c582ce81570a3c21f800506e6098c05586a686e700140b58263035a19ca0edc1db139e19e44b0867686db0df4371436b87160f121b3c1670d390d7e41e835f11750d9635382630d650d7e1a188b886bb20dc41a8223105d0c0e092830304b10b3e18a83e9059d0d461308692869f1c2c156869c8617150418540bd936602f21a6c3670cf908be205822e85471afc37c86f50dee0a8c379420f81fa083a0fec495083a126203ac41700e906ce101809e82bb075c1a881b282af17140ae83e881971aa435181fd0ca502060408157019502562a68490812302440018094816b1b9437186e7016a1ac20b4c67502d2195a049c06f0125010e021834c867f0cf4378414b803e038419f814b01290d360758066811f0c3419f8435011d0cc61c0865a82fb05f437782a90da50cbe197829b85360a7c361432f8d7a0aac37743218dd613943584087810e122218dc0fb09fd07de0fb83bd032102c61c280b101e508f604e823c81af0ac406b430b855608ea121c2b100fd03d612180f4859f128c198809d06150b061b9832e857f0b3c1604287850a0a1a0d6c2bf03590c662c384af096613da17cc3dd06350bd6234823f12c106e609083e2836306e447a81b0822302a417a40ef87be13f408880ef064204e40d3831885af0f5c27d82f881ab0e2c06a406989fa0f5c16b89410755011e1c9804700d1087e10f834e8633272429a423b894e08ec4e04307894e0d941c1410182120402173c51b126d059625382e6809f013c12c41238246015c0a0404f809e0f1a0adc2bb02b502ae09282bf02ca148415f80aa82e323a40f5817084070d241a68400823f004408f8306836706cc10181b686070c64181407b837a01ea1abc3f902b1030e42e895d1165029e0538716817f02fc0618014866b0cd424641d1870a0742120c0090711016605c805902de09021a9c3cd00fd0c4e2ca8312868b128c090838b062a02741a243518016067a1a2c973068a03dc07989d1068f07ac268434587d206d2198c38b09460c544e884d4863b063412c431387be0efc1af430b81e206d2052c0a901490c0618a803904f50bee3638287850e1b3a082c1050ce90bae1bc867685830b0413682670d150b5625a82c781720e141b5836d07fa0c4a160c26d0e49074e0e988890456233215ec42507450ade269845d09a903c607881eb09a50a6615b8116819f164c067425185321a82126c251049a006e270801a856f26140b042a787be0efc27b82d506490a86008800902310a660b18682817b02f44794031805e00c40684171810a0562062c171018a2162148c45f08ed0a36005885e84b708843ce41e7886e079a116c31d045608b442c422785560c020ffc3df12a9079e07f8400835b1484096825b02cb0d14038815e82a70fd432940d381a606b4330412f825e15fa08ec0a70d69035e4d9812d02be0fcc1de891081a70594329407f824201fc4c940a78d1e1a9c06980d70d621acc08e814f0a2213940b181670cda1aa40d68653014e25cc35581c70d5a0e2c0f381530142027407941e787920e442d685af11da18141d9830b058d029e329828109ca0f242038123023e029c09c8103021a079c00a894b0c7207fa053c11f02460f0c32984070096018c0ff86ab0c76184405340d7880e0a9c0a786b302ce058c0d6828107a21aa4336865307b204444d1813d02721aac1e1811f0096029c304894f0c621adc2c780d6814f10644e7836f014e1aba0ffc53f13761544141848f05d60b942c782cd03520a32069c0d30d4d0616147822681a709c42ca82eb080e0a9c0a3853f0506058c336828f0d4a07fc0c284e301a61ada140c6a504c21a9a135c4a3062a) (ReplayFast.packedGroup 6 0x7da026c55d0ac6133a025c1250a4610a42808259031a25e2024c523085204941ec8501081e0e4c2508049075215ac0c683f108ce0962024c04b082a105c0028523024a012412b825903120b22025c3d9024a0e4c233852304b224a449f4049925225e2019c2690d6500b627c81fe800b033c35a802d00b6076402580050066047c00082e503e202ec2038049009e09ac029805d0a7a015c4cb86490c220994026405d805a016c0ec804b0176001400082e5006607c42038049009e09ac03380538d0619fc02e81cc809f00b402d81d900960014019811f0136000417281f101760e3403d805300ee021c36e86d7135e013a043c2650d6501de016804b000a076405d80678dc2099438540538cda0126203802d00b6076402580050066047c00082e503e202ec27881b900921ac403b81490e161b7437a81130e0500b6025800101da00b402d80cf0d3e1c24025800100ce09bc38681cb0c92058c3088681031e261c02986f70d6209ac05183790dfd00b6016877480f7012c000805b013a091418a84a3047a06dc1918346805b019c137805b080e012c000818f130e00b4029826b0d620a5c1e480770e161a7437a804d0dfa24c4177860d06f2040c2f881af02720ec42ab40778792101c27280770a7a143c097863101b2046c32188ed07360c3419f40778df2071c3804067819e047202ec2eb0cf10126000809d04f60e2c18a84a3047a055c1f481b700920f8a02bc6dd0daa1b5c1e889af037d013637a80ef0df9012e0258595009a015c17482b10cda021c35340578eea013602580cf01da0c4c026404b80ae012c053805b02f21dd202bc04b014e0abc02d8179019e015c0c7812505ca0ba4141805d0e121b341a7869d0a7e1bd42038147015e186c35880dd09d6087a02ec6b50d4a1a3c35b82ad00f5015e2c780668097029c06b80cf0096015c1ba8251138e089c03d89208097033c0ec858f0096047202bc05b019e063c03b80bd0182049402b83d912f204ec091810903ee0a5c17180f70186150406386c10dfa06a41ad80b10e05015e02d80c100ee063c358810701ee0b8c092805b013a091418a805d00ae0fa417f81f70026085a060c0bd00b6030406983cb0599034e02d80cf08260472060c05b019e063c3588107068a047205ec0cf03b209bc08e4077814e02f402d82e5052e0304180818f019e1ac41ec8979134e0424061854100ee031e2b886490c22031c36786c901de1b2a063c07b0d6901de18086c10dea1bf44b8823b00ee1c0c1c280f481871c34368870b0df21c04203897d11d603ba05ec05b0602063c08340a785021aca043c25f0d49016e067805a80ff021c0cf407b838a0b4a033c18501520b72030c15d018d016e0a9805b00c2090c069406180b60184026c001023a25141d7802912ba040c194812105060f7c35a86a70d6e1a9403f80bd0a2604341a9862f04120b8c0268643018622742ee807a80c303b402dc6b300b6018415880d280c300b435a86530d4a0f4420382d301a618ec03086110d560df420c405b8266029c35981210d6a194c3538261080e1a940dc802d0d620a5c1e682b90d6e0734124837d02061aac02d80668267053c08e412f8a1e13941258630809f077402786d8813700040058177013606c208fc10d0d760aac370410d854a0aa436141078d4a1acc35681cf0d5502be05780970332068a07bc09d09460c541b5823d00720dca008c011037503be1bc89cc81cb146c187406780ce04e205ec2b50179020600480110105019e09e83dd00ce00340158080809b105c2e08357009902fe294884881770004076408180020602024c049010102b6000852c8133000414a40898002107a041c3ad022901b6126806c80d30e5c08f405f8b220a9a02cc23503cd014620b808280970acc0974047886e100a019c2b5005b0004172400586c2000614986b500a200b400282d5000206e4002802d00a20e3c028828f006600b400084f10b2e1c2c38386f9059e08dc3804033805a014401982d5000900ce00083df005a01440028311071d0016002802d805a00cc02380010096059c34982630d39012e1418167053e1a741c089870d3500b6019828f004a00cc016804702ce029a016c001027e00cc02381670d3604fc28d812507be255c0a08973020600b434b8931062a1a62019c001009600cc0908047053e0a0c0b683e306621972025c0330002011c147805109e201640dc8597053e14fc203828300960b3c19b814507fa074402f87050db61bec37983d106f207e202fc39107920e0437e831f0e05016600084f10066011c147805102f2261c025c597053e14fc2038283059e0a8c1e7804b0a1e0e0408d83790df5012e36086fd02920c2c381403380020f7c09080470a7e101c141816d01de041c4ab8995020608fc119803300b2196c32a83c9130607e4321836f11da18d41ce82df05da0cf4247865906aa0264025405987be0d9c4ca4047851e082c14780010a7e014414180470dd6016432b805f0dd60f44287853f080e0a0c369817d1306046c321837d06f618d437186e505a20bd4190405f87a2101c4c386b1045e039431d81030c2224fc20c83dd06d90166028828f0b2e000427881b90dc60b3c3588321038e1b92023c001051e14fc20383870cae0f7c090805101de041c4ca89570d62043411f82330792))) (q (ReplayFast.packedGroup 6 0x428484d904b201da004c443000a00240958131054208941e584f30742032c22f8620803b02ec0018013010200a4494806708c6156c494844300be0014001800108ee007409882a109e205840cd80ca803b118c02f80030002005c0c9819b03ca0072022c05f036900a6040801300be001400180bb0002074c4ae80bd031a10ac26f856707da103c08b828d063600a4012820d0576250c0fd81e3036900a600980030176074c07d80010102017c0c684df0ace103c08c8029063610a421281b508ee0e34078401d8532058409282a104b2026c12b4015821e0052009c003017608b4006c44300060004024890909b615942ad8211001a105428f80470461003600280490886000426d82110a1225e413a804901fe110c000890900be000c2b284db0422142421b821501fa0034009855b082e007402c81b5008a0f5414e83a708be07b418b84d300e20142022c47708ba0adc1a48045013d012600180c5017500ee21d8343006f124c008c61f0121000e001801109b602b2008c0050132004402b8031800a035200dc0790061004600d85610006015c0678005006e03ec043803b002204e201dc005019e000c02b8561006e03ec04380fd009204f201bc001042a10a415e8049006e021c09e88f1005200ec1cf404987ba021a022c4170802109c2308371067100c604281b48037015c00280bb000200cc03d85890006015c00280d7099a000405d846b04ee0af423b898f042a118c024800d02520bfc18a801b0592052405a401b92de082a001c057019e001406b80bb0102157c2ae85610ab20174063804b036a00c403c84cd0986011404e80d500360cd405f8003006608743468890808b02ec0da80d111ca0bf4022401b83ca188c00d8258808b02ec000804500f607940928259004a095c15d806c809702ec06780810aba15642b08057000a035c07684cd01c213840258053085a01a40ef804480a702ec23182530089012e07084e10176034400080d500a610b4231804b03ea03a4072827480a702ec0ea81a500a6031c02e819b091603cc16440e1817607540d28053018e017407080d503ca066c24582c301e710040aa80f301df037c01640e1876e02ec03481e5008901a605d81d5034a014c063805d01a200040cd848b033a100407c814d02a2042c016832f01c201a2076c5890101015e0028591013100de07e800100ae083c092803680af02ec068800100ad03a6090827c81cb049c0908150819f00041938255006a04e4000815303560c9c0744057841e033c02b40b58dd61ac427480b481bb007c21d83431209036601980ba81af001423986b3017609a435440d5808a02ea05fc2210005021604288f8812b09c405d83510d3901fe2f5813680fb1aa40b68652808b0114139872a805b00b405d8655000a097432b402d80fe001432b8005010e001404c807d0cb61644016407d80020e640b5807d0c9501fe00280bb0cae09a432e407d81ca050c008836280e3093c2924055824a0be2027c0bf1089013617b896104fe04d427983330859012e000804a808b09a4220401d82b601fa003c21900f5000e00e80530006086c0d2804f03aa221c02f88830872001c4368045038607040268884808b01142cd85d31235001e02f888308f606f402286190b3611441ac85d3032e0804003825d02fd0136038884a808b017c441800500fa153404c401d8006086c02f8883110e075400e8885008a220404a804d0b36174c02a404d88f2221c21c80d1092610cc19d834110fa09e4026409585c20752022c41b0bce174c103401d84360754001888700be220c21c801d110214a40e98045098a0132022c34101c202442d285a90c2a166c218401d8986074a001c00300a6086c02f8045043a08ac45880df087a007404a4003843600140018098812b0b842db40038456087410d805f008a07540d2804f0006035423d843d0129035621e86190c3a0d64480803d13ce213c44988328007086c02f8045034a013c23d81d5087a001410e822b067602642a682cb0c3218741ac8901007a05d44278003032e0cb40de88cb00e2226a063c0c7045608743fd40c78f6208843cf405380a6031a069c44305210106002804100ef01dc05d4041800a026427684f90aba260400280990a3600044a9818d054210140208016819f04b410740c79072088441d40c3861a10d40a540a9815224ba060c879117a088c45940bd89ba0632039c00100f501a646a888d0446231202fc00509420262023c04708590106250851b0b220f7c072805f064a27a41df84230a8e066c2588335008201cc4bf806911fe0c0a00ac109002902ee00086a4816f10ec48f40b18c6e0562057c23d09460c54057840d07d2027405b8039000206dc195809d036e0c541c5848709a2274411c40af816e128c06a8315013a0ccc01c8001065606da053c6b10dc61af437381650ddd028e34c81670dc9013e027886f044221c204dc1e1032100de08a8117006e0f9a043c18302d10206002809880f709b415f872a80ef1aa412e86a680cf21e410e88b280bb017412d87ae80bb087411587f880b71ed410e87fc80af049413a4053843a08ac41f404f84560874452404d90fe0884448400f801e0202025c52308520c72024c049024a0f6428083930096119c23281890316118c20b8415009a0ea408480050592) (q (ReplayFast.packedGroup 5 0x4041388697038e002a006c0190022009c0028013017608b406280ff001a039c04b8017016209d200bc019002602ec008800d01ce08b406280ff06d2011a006c00d000a007a006c05f0032004c05d800d112e08a4434400d800a005c04c80190026216400888790f66014c43980bb045a031407f805f004e15342b2855b00b2006c04f833b04060d2c433888f004610ec05b86190c3a0d642f5803d05e22134184830d00ca225400e800c802f004c00c80bb045a014c114885b0f2a11ec040855b087a004c05d8019018a08b402f8011004e15342b280590036027c19d834b092e008400b401f80d601d200cc1ab002300440098001003200ac19381d7009e14c435940118022022c00cc053008900460458013000200ac193805f02f6075c01c8421085e00440378035019a007c23d8043007600dc20480eb10a20b8400c401f819a01bc45d88df11b6023c00f88dd011a03ac2d085a710a60d642e889d903820cb4450820511c224ac16c81ef11ad010e00980bb117a22e406e84eb00a100d6008806f005600040bd842f0072075c02f8327002602ec02b88bb11be238c46d8055003e030c04688dd0b4a16842f5804306120bcc01a84e90cb9010e0e48043114203244294057802201bc00080390056075c045805f002602ec23d80ef117a0d7c45c801f01ba015c049403788f600da02ac0df1175006601e81c10031004601580010072075c02f8053002602ec4568055115e22a400880530026037c45140118122004402bc5a509d601fa02ac0530026017c456833b06820d0c45589df1151014e0298055008e04840f5815f03d205c202ac01300a600740d0805f0006133a029c005009a01ca028c01f026e240c046404d8d5202ec133801d0cd9012e14486ec809316242b44047800a10fa020c01d04e900fe0da81b309a90076020801c806b004c298402987da0fba00ec01303fe000405d83250a6214540d384490426074a00bc62d0c39005601a81b48027020400286a90b220362008c01103f9003e00280bb04e20a2c34a400b8d36059c3744009850a2532001c0bb00060014009802912520024012800b04ea016c2218001001e00542848095072a136402a82bc80170204014855b00be000c05d80131252016c2b280010016089400d40098002004c0048089000602ec04080291252016c2b2855b00f200bc31b8443000e00741508509008e136400b896d007d00760178637074200541e5845f01a601341204007817600140034009800a02ec0038001002602040148003017624a402d804500ce002400e855b0aca017c09080470726006c00a4047802600a44948443000a) (ReplayFast.packedGroup 4 0xa10fc003816d0ca6000c35b80090d46002c35783070d5a02bc000400b800e05b4329816b029219b2004c00500121a9c003843f02da05e43294009800e02ac00380030d6e260c0b3868f0c861774123829f0a8205b4329800906c9000e00380ab0016000c35986a704c6001a001c0b30005002e00286a902ce06b43474007800a1aa2001c0030b16145c0528111095e266c29984bd001d000e003858b0005001e00586a50b160f5c1ef8005022e001c082800c8017128418c800a80130cdc1c3814500121a92000c00104f5003e0008060801b0004431400b80020122003c2fb050e012a001c19500030014026800d0026000401880a900be0014001800b0176001c0bc84f1079604e4007816f014202e401980a6801f014c00084ff002a0462006c0050082003a001c02d0016004c00180df01b620c2001c0030016004c41680e31079000e0a9800b02720014012805f010206ac0a9800b002602ec000800300520da41da83a50a8a00b40c680c101c60d72001c02f0112054c0028025082e017c04081ab003a014c00980010ab6159400d800d07b213fc00180f9007d0036002802502a62654005c00500fa0014008800d0032009c00980bb0002039c04e8097010603e407d816f03a609d405184e300c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14760 : (runProg 6 (evenMask 217) (s14760,get4 s14760 0) p14760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h28 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u86 := (R (R (R (R (R Z5073 u14 14) u20 20) u22 22) u78 78) u84 84)
  have u29 := (R (R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84) u93 93)
  have u48 := (R (R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84) u112 112)
  have u120 := (R (R (R (R (R Z5084 u14 14) u20 20) u56 56) u78 78) u84 84)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have good : Claims4 f s14760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6576,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1223 u20 20) u22 22) u56 56),(R u109 Z2328 109),Z3719⟩,⟨⟨(R u65 Z232 65),Z7439,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1489 29),(R u113 Z2714 113),(R (R Z4919 u14 14) u78 78)⟩,⟨Z455,(R Z1782 u97 97),Z2991,(R (R Z5171 u14 14) u78 78)⟩,⟨(R (R Z958 u17 17) u20 20),(R u120 Z2081 120),Z3261,Z6156⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6664,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 Z1311 28),(R u113 Z2506 113),Z3817⟩,⟨⟨Z300,(R Z7563 u64 64),Z300,Z300⟩,Z1579,(R u120 (R u86 Z2775 86) 120),(R (R Z5072 u14 14) u78 78)⟩,⟨(R u107 Z545 107),Z1877,(R u107 Z3044 107),(R (R Z5339 u20 20) u84 84)⟩,⟨(R u86 Z1126 86),Z2197,Z3372,Z6316⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7021 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1353,(R u49 Z2532 49),Z3881⟩,⟨⟨Z343,Z7703,Z343,Z343⟩,Z1618,(R u120 Z2869 120),(R (R Z5112 u14 14) u78 78)⟩,⟨(R (R Z616 u80 80) u92 92),Z1959,(R u45 (R u29 Z3121 29) 45),Z6000⟩,⟨Z1151,(R u107 Z2237 107),Z3500,Z6380⟩⟩,⟨⟨⟨Z182,(R Z7247 u64 64),Z182,Z182⟩,(R u28 Z1417 28),(R u113 Z2604 113),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z369,(R Z7850 u64 64),Z369,Z369⟩,(R u28 (R u16 Z1642 16) 28),Z2942,(R (R Z5137 u14 14) u78 78)⟩,⟨Z776,(R Z2018 u47 47),Z3200,Z6076⟩,⟨Z1185,(R u45 Z2309 45),Z3596,(R Z6466 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6592,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1255 29),(R u45 Z2334 45),Z3758⟩,⟨⟨Z244,(R Z7443 u64 64),Z244,Z244⟩,(R u29 Z1526 29),(R u113 Z2725 113),(R (R Z4942 u20 20) u84 84)⟩,⟨Z489,Z1837,Z2996,(R (R Z5190 u14 14) u78 78)⟩,⟨Z980,Z2088,(R u120 Z3292 120),Z6176⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6692,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1321 28),(R u113 Z2512 113),Z3854⟩,⟨⟨Z320,(R Z7617 u64 64),Z320,Z320⟩,(R u29 Z1585 29),(R Z2809 u56 56),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z554 107),Z1884,(R u28 Z3067 28),(R (R Z5375 u20 20) u84 84)⟩,⟨(R u86 Z1131 86),Z2204,Z3380,Z6332⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7036 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1362 28),(R u113 Z2554 113),Z3885⟩,⟨⟨Z351,Z7728,Z351,Z351⟩,(R Z1622 u93 93),(R u120 Z2878 120),(R (R Z5118 u14 14) u78 78)⟩,⟨(R u109 Z657 109),Z1973,(R u109 Z3143 109),Z6020⟩,⟨Z1155,(R u48 (R u43 Z2243 43) 48),Z3545,(R Z6404 u88 88)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z7289 u64 64),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u28 Z1426 28),(R u113 Z2617 113),(R (R Z4798 u20 20) u84 84)⟩,⟨Z383,(R (R (R Z1676 u80 80) u88 88) u92 92),Z2962,(R (R Z5151 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z795 16) 48),Z2044,Z3206,Z6092⟩,⟨Z1189,(R u109 Z2315 109),Z3620,(R Z6480 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6616,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1302 u81 81) u93 93),(R u109 Z2363 109),Z3762⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z7477,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,(R u86 Z1560 86),(R (R Z2756 u22 22) u56 56),(R (R Z5060 u14 14) u78 78)⟩,⟨Z501,Z1856,(R u43 Z3009 43),(R (R Z5196 u20 20) u84 84)⟩,⟨(R (R Z985 u81 81) u84 84),(R u45 (R u43 Z2103 43) 45),(R u120 Z3301 120),Z6216⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6828 u64 64) u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1338,(R u49 Z2523 49),Z3868⟩,⟨⟨Z330,(R Z7641 u88 88),Z330,Z330⟩,Z1604,(R u120 Z2817 120),(R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84)⟩,⟨Z565,(R u109 Z1918 109),(R Z3100 u92 92),Z5956⟩,⟨(R (R u86 Z1142 86) u88 88),(R u43 Z2222 43),Z3465,Z6344⟩⟩,⟨⟨⟨Z141,(R Z7157 u64 64),Z141,Z141⟩,Z1404,(R u113 Z2558 113),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u16 Z355 16),(R Z7795 u64 64),(R u16 Z355 16),(R u16 Z355 16)⟩,(R u28 Z1626 28),(R u120 (R Z2889 u88 88) 120),(R (R Z5126 u14 14) u78 78)⟩,⟨(R u16 Z732 16),Z1988,(R Z3179 u64 64),Z6044⟩,⟨Z1159,(R u48 (R u43 Z2248 43) 48),Z3550,Z6428⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7421,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u28 (R Z1435 u20 20) 28),(R u120 Z2659 120),(R (R Z4908 u14 14) u78 78)⟩,⟨(R Z402 u88 88),(R Z1754 u33 33),Z2976,(R (R Z5157 u14 14) u78 78)⟩,⟨(R (R (R Z904 u17 17) u20 20) u22 22),Z2050,(R (R Z3234 u47 47) u64 64),Z6120⟩,⟨Z1193,(R u109 Z2320 109),Z3654,Z6501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6640,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1307,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3810⟩,⟨⟨(R u86 Z283 86),(R Z7488 u64 64),(R u86 Z283 86),(R u86 Z283 86)⟩,(R u29 Z1573 29),(R (R Z2760 u22 22) u56 56),(R (R Z5065 u14 14) u78 78)⟩,⟨(R Z510 u78 78),Z1869,(R u107 Z3033 107),(R (R Z5207 u20 20) u84 84)⟩,⟨(R u86 Z1071 86),Z2155,Z3322,Z6300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1342,(R u49 Z2527 49),Z3876⟩,⟨⟨Z335,(R (R Z7672 u64 64) u88 88),Z335,Z335⟩,Z1608,(R u120 Z2823 120),(R (R Z5102 u14 14) u78 78)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1939 u97 97),(R Z3104 u92 92),Z5976⟩,⟨(R (R u86 Z1147 86) u88 88),(R u107 Z2230 107),Z3493,(R Z6356 u88 88)⟩⟩,⟨⟨⟨Z174,(R Z7201 u64 64),Z174,Z174⟩,(R Z1410 u92 92),(R u49 Z2587 49),(R (R Z4760 u14 14) u78 78)⟩,⟨⟨Z363,(R Z7822 u64 64),Z363,Z363⟩,(R u16 Z1633 16),(R u113 Z2921 113),(R (R Z5131 u14 14) u78 78)⟩,⟨(R Z772 u80 80),Z1995,Z3188,Z6060⟩,⟨Z1164,(R u107 Z2272 107),Z3585,Z6444⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7433 u64 64) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u29 Z1471 29),(R u49 Z2682 49),(R (R Z4913 u14 14) u78 78)⟩,⟨(R u65 Z437 65),Z1771,Z2984,(R (R Z5164 u14 14) u78 78)⟩,⟨(R u86 Z927 86),(R u48 Z2060 48),Z3241,Z6140⟩,⟨(R Z1198 u88 88),(R u109 Z2324 109),Z3684,Z6526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6580,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R (R Z1224 u20 20) u22 22) u56 56),(R u48 (R u45 Z2330 45) 48),Z3733⟩,⟨⟨(R u65 Z233 65),Z7440,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1519,(R u113 Z2718 113),(R (R Z4920 u14 14) u78 78)⟩,⟨Z459,(R u43 Z1789 43),Z2993,(R (R Z5175 u14 14) u78 78)⟩,⟨(R (R Z959 u17 17) u20 20),Z2082,Z3262,Z6160⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6676,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1316,(R u113 Z2507 113),Z3818⟩,⟨⟨Z308,(R (R Z7577 u64 64) u88 88),Z308,Z308⟩,Z1581,(R u120 (R u86 Z2776 86) 120),(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z547 107),Z1879,(R u107 Z3045 107),(R (R Z5342 u20 20) u84 84)⟩,⟨(R u86 Z1128 86),Z2201,Z3373,Z6320⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7026 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1354 u92 92),(R u113 Z2550 113),Z3882⟩,⟨⟨Z344,(R Z7704 u64 64),Z344,Z344⟩,(R Z1619 u93 93),(R u120 Z2871 120),(R (R Z5114 u14 14) u78 78)⟩,⟨(R (R Z617 u80 80) u92 92),Z1962,(R u109 Z3134 109),Z6008⟩,⟨Z1152,(R u107 Z2239 107),Z3501,Z6384⟩⟩,⟨⟨⟨Z185,(R Z7264 u64 64),Z185,Z185⟩,(R u28 Z1420 28),(R u113 Z2605 113),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨(R u16 Z370 16),(R Z7851 u64 64),(R u16 Z370 16),(R u16 Z370 16)⟩,Z1655,Z2946,(R (R Z5148 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z784 16) 48),(R Z2020 u47 47),Z3202,Z6080⟩,⟨Z1186,(R u45 Z2311 45),Z3599,(R Z6468 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6604,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1278 u17 17),(R u45 Z2335 45),Z3759⟩,⟨⟨Z247,Z7459,Z247,Z247⟩,Z1532,(R u113 Z2726 113),(R (R Z4949 u20 20) u84 84)⟩,⟨Z495,Z1840,Z2997,(R (R Z5191 u14 14) u78 78)⟩,⟨Z982,(R u120 Z2091 120),(R u120 Z3295 120),Z6184⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6696,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1322 28),(R u113 Z2515 113),Z3860⟩,⟨⟨Z321,(R Z7622 u64 64),Z321,Z321⟩,(R u29 Z1587 29),(R Z2810 u56 56),(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z556 107),Z1885,(R Z3073 u64 64),(R (R Z5379 u20 20) u84 84)⟩,⟨(R u86 Z1138 86),Z2205,Z3382,Z6336⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7071,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1365 28),(R u113 Z2555 113),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z352,Z7730,Z352,Z352⟩,Z1623,(R u120 Z2880 120),(R (R Z5119 u14 14) u78 78)⟩,⟨(R u109 Z659 109),Z1976,(R u109 Z3145 109),Z6024⟩,⟨Z1156,(R u43 Z2244 43),Z3546,Z6416⟩⟩,⟨⟨⟨Z194,(R Z7292 u64 64),Z194,Z194⟩,(R u28 Z1429 28),Z2628,(R (R Z4904 u14 14) u78 78)⟩,⟨Z386,(R (R (R Z1677 u80 80) u88 88) u92 92),Z2965,(R (R Z5154 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z796 16) 48),Z2046,Z3209,Z6096⟩,⟨Z1190,(R u109 Z2316 109),Z3635,(R Z6484 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6620,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1304 u81 81),(R u109 (R u107 Z2419 107) 109),Z3763⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z7478 u64 64),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u86 Z1563 86),(R (R Z2757 u22 22) u56 56),(R (R Z5061 u14 14) u78 78)⟩,⟨Z505,Z1858,(R u43 Z3018 43),(R (R Z5198 u20 20) u84 84)⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 (R u107 Z2129 107) 109),(R u120 Z3305 120),Z6220⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6837,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1339,(R u49 Z2524 49),Z3873⟩,⟨⟨Z331,(R (R Z7642 u64 64) u88 88),Z331,Z331⟩,Z1605,(R u120 Z2818 120),(R (R (R (R Z5085 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u28 (R u16 Z577 16) 28),(R u109 Z1924 109),(R Z3101 u92 92),Z5960⟩,⟨(R (R u86 Z1143 86) u88 88),(R (R u43 Z2225 43) u47 47),Z3488,(R Z6346 u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7169 u64 64),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1407 u92 92),Z2575,(R (R (R (R Z4752 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z356,(R Z7796 u64 64),Z356,Z356⟩,Z1627,(R u120 (R Z2890 u88 88) 120),(R (R Z5128 u14 14) u78 78)⟩,⟨(R Z750 u47 47),Z1990,(R Z3181 u64 64),Z6048⟩,⟨Z1160,(R u48 (R u43 Z2249 43) 48),Z3551,Z6432⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7422 u64 64),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u28 (R Z1439 u20 20) 28),(R u120 Z2665 120),(R (R Z4909 u14 14) u78 78)⟩,⟨(R (R Z403 u80 80) u88 88),(R Z1755 u33 33),Z2978,(R (R Z5159 u14 14) u78 78)⟩,⟨(R (R (R Z905 u17 17) u20 20) u22 22),(R u48 Z2051 48),(R (R Z3235 u47 47) u64 64),(R Z6124 u88 88)⟩,⟨Z1194,(R u109 Z2321 109),Z3671,Z6508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6644,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u28 Z1308 28),(R u49 Z2490 49),Z3811⟩,⟨⟨(R u86 Z285 86),Z7520,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u29 Z1574 29),(R u120 Z2771 120),(R (R Z5067 u14 14) u78 78)⟩,⟨(R Z511 u78 78),Z1873,(R u107 Z3035 107),(R (R Z5331 u20 20) u84 84)⟩,⟨(R u86 Z1072 86),Z2176,Z3328,(R Z6304 u88 88)⟩⟩,⟨⟨⟨Z88,Z6944,Z88,Z88⟩,Z1343,(R u49 Z2528 49),Z3878⟩,⟨⟨Z336,(R (R Z7684 u64 64) u88 88),Z336,Z336⟩,Z1615,Z2839,(R (R Z5103 u14 14) u78 78)⟩,⟨(R Z613 u80 80),Z1943,Z3105,Z5980⟩,⟨Z1148,(R u107 Z2233 107),Z3495,Z6368⟩⟩,⟨⟨⟨Z176,(R Z7226 u64 64),Z176,Z176⟩,(R Z1411 u92 92),(R u49 Z2588 49),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R u16 Z364 16),(R Z7829 u64 64),(R u16 Z364 16),(R u16 Z364 16)⟩,(R u28 Z1636 28),(R u113 Z2928 113),(R (R Z5132 u14 14) u78 78)⟩,⟨(R Z773 u80 80),Z2006,Z3191,Z6068⟩,⟨Z1166,(R u107 Z2276 107),Z3589,(R Z6452 u88 88)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7435,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1477 29),(R u49 Z2688 49),(R (R Z4914 u14 14) u78 78)⟩,⟨(R u65 Z440 65),(R Z1779 u97 97),Z2986,(R (R Z5166 u14 14) u78 78)⟩,⟨(R (R Z933 u81 81) u84 84),(R u48 Z2064 48),Z3252,Z6144⟩,⟨(R Z1199 u88 88),(R u109 Z2325 109),Z3708,Z6528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6584,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1225 u22 22) u56 56),(R u48 (R u45 Z2331 45) 48),Z3739⟩,⟨⟨(R u65 Z237 65),Z7441,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 Z1520 29),(R u113 Z2719 113),Z4927⟩,⟨Z475,(R u107 Z1815 107),Z2994,(R (R Z5180 u14 14) u78 78)⟩,⟨(R (R Z960 u17 17) u20 20),(R u120 Z2085 120),Z3263,Z6164⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6680,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 Z1318 28),(R u113 Z2508 113),Z3823⟩,⟨⟨Z309,Z7586,Z309,Z309⟩,(R u29 Z1583 29),Z2787,(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z548 107),Z1880,Z3047,(R (R Z5349 u20 20) u84 84)⟩,⟨(R u86 Z1129 86),Z2202,Z3375,Z6324⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7030 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1359 u92 92),(R u113 Z2551 113),Z3883⟩,⟨⟨Z348,Z7706,Z348,Z348⟩,(R Z1620 u93 93),(R u120 Z2874 120),(R (R Z5115 u14 14) u78 78)⟩,⟨Z618,Z1965,(R u109 Z3137 109),Z6012⟩,⟨Z1153,(R u107 Z2240 107),Z3517,Z6388⟩⟩,⟨⟨⟨Z189,(R Z7277 u64 64),Z189,Z189⟩,(R u28 Z1423 28),(R u113 Z2614 113),(R (R Z4791 u20 20) u84 84)⟩,⟨Z372,(R (R (R Z1672 u80 80) u88 88) u92 92),Z2958,(R (R Z5149 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z786 16) 48),(R Z2021 u47 47),Z3203,Z6084⟩,⟨Z1187,(R (R u45 Z2312 45) u47 47),Z3601,(R Z6472 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6608,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1283,(R u109 Z2360 109),Z3760⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z7462,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R (R Z1545 u14 14) u22 22),Z2731,Z5044⟩,⟨Z499,Z1849,Z2998,(R (R Z5192 u14 14) u78 78)⟩,⟨(R (R Z983 u81 81) u84 84),(R u120 Z2094 120),Z3297,(R Z6188 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6730 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1323 28),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3861⟩,⟨⟨Z328,(R Z7629 u64 64),Z328,Z328⟩,(R u29 Z1588 29),(R Z2811 u56 56),(R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z557 107),Z1887,Z3089,(R (R Z5396 u20 20) u84 84)⟩,⟨(R u86 Z1140 86),(R u43 Z2212 43),Z3462,Z6340⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7081 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1397,(R u113 Z2556 113),Z4734⟩,⟨⟨Z353,(R Z7732 u64 64),Z353,Z353⟩,(R Z1624 u93 93),(R u120 Z2883 120),(R (R Z5124 u14 14) u78 78)⟩,⟨(R (R Z665 u78 78) u93 93),Z1984,Z3158,Z6032⟩,⟨Z1157,(R u43 Z2245 43),Z3547,Z6420⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7400,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u28 Z1432 28),(R (R Z2650 u20 20) u56 56),(R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84)⟩,⟨Z392,Z1731,Z2973,(R (R Z5155 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z797 16) 48),Z2047,Z3210,Z6112⟩,⟨Z1191,(R u109 Z2317 109),Z3639,(R Z6488 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6632,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R (R Z1305 u81 81) u93 93),(R u109 (R u107 Z2420 107) 109),Z3795⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z7482 u64 64),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,(R (R Z1568 u78 78) u93 93),(R (R Z2758 u22 22) u56 56),(R (R Z5063 u14 14) u78 78)⟩,⟨(R Z506 u78 78),Z1859,(R u107 Z3028 107),(R (R Z5201 u20 20) u84 84)⟩,⟨Z1042,(R u109 (R u107 Z2140 107) 109),(R u120 Z3308 120),(R Z6230 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6838 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1340,(R u49 Z2525 49),Z3874⟩,⟨⟨Z333,(R Z7652 u88 88),Z333,Z333⟩,Z1606,(R u120 Z2821 120),(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u28 Z579 28),(R u109 Z1930 109),(R Z3102 u92 92),Z5964⟩,⟨(R (R u86 Z1144 86) u88 88),(R u107 Z2227 107),Z3489,(R Z6348 u64 64)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z7191,(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1408 u92 92),(R u49 Z2576 49),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z359,Z7806,Z359,Z359⟩,(R u28 Z1630 28),(R u120 (R Z2892 u88 88) 120),(R (R Z5129 u14 14) u78 78)⟩,⟨Z764,Z1992,(R Z3182 u64 64),Z6052⟩,⟨Z1161,(R u107 Z2270 107),Z3557,Z6436⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7423 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u29 Z1467 29),(R u120 Z2671 120),(R (R Z4911 u14 14) u78 78)⟩,⟨(R (R Z404 u80 80) u88 88),(R Z1756 u33 33),Z2982,(R (R Z5162 u14 14) u78 78)⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R u48 Z2054 48),(R (R Z3236 u47 47) u64 64),Z6128⟩,⟨(R Z1196 u88 88),(R u109 Z2322 109),Z3672,Z6520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6648,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 Z1309 28),(R u49 Z2491 49),Z3813⟩,⟨⟨(R u86 Z289 86),(R Z7521 u64 64),(R u86 Z289 86),(R u86 Z289 86)⟩,(R u29 Z1575 29),(R u120 (R u86 Z2773 86) 120),(R (R Z5070 u14 14) u78 78)⟩,⟨(R u43 Z531 43),Z1875,(R u107 Z3041 107),(R (R Z5332 u20 20) u84 84)⟩,⟨(R u86 Z1078 86),Z2177,Z3353,Z6306⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6981 u64 64) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1350,(R u49 Z2529 49),Z3879⟩,⟨⟨Z340,(R (R Z7687 u64 64) u88 88),Z340,Z340⟩,Z1616,(R u120 Z2867 120),(R (R Z5105 u14 14) u78 78)⟩,⟨(R (R Z614 u80 80) u92 92),Z1955,(R u45 Z3108 45),(R Z5984 u88 88)⟩,⟨Z1149,(R u107 Z2235 107),Z3496,Z6372⟩⟩,⟨⟨⟨Z178,(R (R Z7237 u64 64) u88 88),Z178,Z178⟩,(R u28 Z1414 28),(R u113 Z2602 113),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z365,(R Z7839 u64 64),Z365,Z365⟩,(R u28 (R u16 Z1637 16) 28),(R u113 Z2934 113),(R (R Z5135 u14 14) u78 78)⟩,⟨(R Z774 u80 80),Z2012,Z3197,Z6070⟩,⟨Z1167,(R u107 Z2277 107),Z3591,(R Z6460 u88 88)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7437,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1487 29),(R u49 Z2694 49),(R (R Z4915 u14 14) u78 78)⟩,⟨(R u65 Z446 65),(R Z1780 u97 97),Z2988,(R (R Z5169 u14 14) u78 78)⟩,⟨Z936,(R u48 Z2067 48),Z3258,Z6148⟩,⟨Z1209,(R u109 Z2326 109),Z3710,(R Z6532 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6588,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R Z1227 u20 20) u22 22) u56 56),(R u48 (R u45 Z2332 45) 48),Z3756⟩,⟨⟨(R u65 Z239 65),Z7442,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1523 29),(R u113 Z2720 113),(R (R Z4939 u20 20) u84 84)⟩,⟨Z488,(R Z1833 u97 97),Z2995,(R (R Z5182 u14 14) u78 78)⟩,⟨Z979,(R u120 Z2087 120),Z3291,(R Z6168 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6684,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1320 28),(R u113 Z2511 113),Z3830⟩,⟨⟨Z310,(R Z7604 u64 64),Z310,Z310⟩,(R u29 Z1584 29),Z2807,(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z551 107),Z1882,Z3052,(R (R Z5374 u20 20) u84 84)⟩,⟨(R u86 Z1130 86),Z2203,Z3378,Z6328⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7033 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1360,(R u113 Z2552 113),Z3884⟩,⟨⟨Z350,Z7709,Z350,Z350⟩,(R Z1621 u93 93),(R u120 Z2877 120),(R (R Z5117 u14 14) u78 78)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1967,(R u109 Z3139 109),Z6016⟩,⟨Z1154,(R u107 Z2241 107),Z3519,Z6392⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7282 u64 64),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u28 Z1425 28),(R u113 Z2616 113),(R (R Z4792 u20 20) u84 84)⟩,⟨Z380,(R (R Z1673 u88 88) u92 92),Z2959,(R (R Z5150 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z787 16) 48),Z2038,Z3205,Z6088⟩,⟨Z1188,(R u109 Z2313 109),Z3613,(R Z6476 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6612,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1301 u81 81) u93 93),(R u109 Z2361 109),Z3761⟩,⟨⟨(R Z269 u14 14),(R Z7473 u64 64),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u86 Z1556 86),Z2734,(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84)⟩,⟨Z500,Z1853,(R u43 Z3005 43),(R (R Z5194 u20 20) u84 84)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z2097 u112 112),(R u120 Z3299 120),Z6208⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6792 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1325,Z2522,Z3866⟩,⟨⟨Z329,(R Z7632 u64 64),Z329,Z329⟩,Z1603,(R u120 Z2815 120),(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u107 Z558 107),(R u45 Z1892 45),Z3099,(R (R Z5402 u20 20) u84 84)⟩,⟨(R u86 Z1141 86),(R u43 Z2213 43),Z3463,Z6342⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7126,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1399,(R u113 Z2557 113),Z4741⟩,⟨⟨Z354,(R Z7775 u64 64),Z354,Z354⟩,Z1625,(R u120 (R Z2888 u88 88) 120),(R (R Z5125 u14 14) u78 78)⟩,⟨Z724,Z1985,Z3176,Z6036⟩,⟨Z1158,(R u48 (R u43 Z2247 43) 48),Z3548,Z6424⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7412,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u28 (R Z1434 u20 20) 28),(R (R Z2651 u20 20) u56 56),(R (R Z4907 u14 14) u78 78)⟩,⟨(R (R Z400 u80 80) u88 88),Z1742,Z2975,(R (R Z5156 u14 14) u78 78)⟩,⟨Z883,Z2049,(R (R Z3232 u47 47) u64 64),Z6116⟩,⟨Z1192,(R u109 Z2319 109),Z3653,(R (R Z6492 u64 64) u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6636,Z35,Z35⟩,(R (R Z1306 u81 81) u93 93),(R u109 (R u107 Z2421 107) 109),Z3800⟩,⟨⟨(R u86 Z276 86),(R Z7485 u64 64),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1572,(R Z2759 u22 22),(R (R Z5064 u14 14) u78 78)⟩,⟨(R Z508 u78 78),Z1866,(R u107 Z3031 107),(R (R Z5206 u20 20) u84 84)⟩,⟨(R (R Z1065 u17 17) u22 22),(R u109 (R u107 Z2141 107) 109),(R Z3313 u112 112),Z6296⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6883 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1341,(R u49 Z2526 49),Z3875⟩,⟨⟨Z334,(R (R Z7659 u64 64) u88 88),Z334,Z334⟩,Z1607,(R u120 Z2822 120),(R (R (R (R Z5087 u14 14) u20 20) u78 78) u84 84)⟩,⟨(R u28 (R u16 Z582 16) 28),(R u109 Z1931 109),(R Z3103 u92 92),Z5972⟩,⟨(R (R u86 Z1145 86) u88 88),(R u107 Z2229 107),Z3491,Z6352⟩⟩,⟨⟨⟨Z172,Z7200,Z172,Z172⟩,(R Z1409 u92 92),(R u49 Z2579 49),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u16 Z361 16),(R Z7814 u64 64),(R u16 Z361 16),(R u16 Z361 16)⟩,(R u28 (R u16 Z1631 16) 28),(R u49 Z2902 49),(R (R Z5130 u14 14) u78 78)⟩,⟨Z767,Z1993,Z3183,(R Z6056 u88 88)⟩,⟨Z1162,(R u107 Z2271 107),Z3583,Z6440⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7432 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1468 29),(R Z2678 u84 84),(R (R Z4912 u14 14) u78 78)⟩,⟨(R (R Z405 u80 80) u88 88),Z1768,Z2983,(R (R Z5163 u14 14) u78 78)⟩,⟨(R u86 Z926 86),(R u48 Z2058 48),Z3239,Z6136⟩,⟨(R Z1197 u88 88),(R u109 Z2323 109),Z3680,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6656,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u28 Z1310 28),(R u49 Z2495 49),Z3816⟩,⟨⟨(R Z295 u78 78),(R Z7538 u64 64),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u29 Z1576 29),(R u120 Z2774 120),(R (R Z5071 u14 14) u78 78)⟩,⟨(R u107 Z542 107),Z1876,(R u107 Z3042 107),(R (R Z5333 u20 20) u84 84)⟩,⟨(R (R Z1094 u81 81) u93 93),Z2178,Z3357,Z6308⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6990,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1352,(R u49 Z2531 49),Z3880⟩,⟨⟨Z341,Z7697,Z341,Z341⟩,Z1617,(R u120 Z2868 120),(R (R Z5106 u14 14) u78 78)⟩,⟨(R Z615 u92 92),Z1956,(R u45 (R u29 Z3115 29) 45),Z5996⟩,⟨Z1150,(R u107 Z2236 107),Z3498,Z6376⟩⟩,⟨⟨⟨Z180,Z7246,Z180,Z180⟩,(R u28 Z1416 28),(R u113 Z2603 113),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u16 Z367 16),(R Z7845 u64 64),(R u16 Z367 16),(R u16 Z367 16)⟩,(R u16 Z1639 16),(R u113 Z2937 113),(R (R Z5136 u14 14) u78 78)⟩,⟨(R Z775 u80 80),(R Z2017 u47 47),Z3199,Z6072⟩,⟨Z1168,(R u107 Z2278 107),Z3595,(R Z6464 u88 88)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7438,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u29 Z1488 29),(R u113 Z2708 113),(R (R Z4918 u14 14) u78 78)⟩,⟨(R u65 Z449 65),(R Z1781 u97 97),Z2989,(R (R Z5170 u14 14) u78 78)⟩,⟨(R (R Z957 u17 17) u20 20),Z2076,Z3260,Z6152⟩,⟨(R (R Z1222 u20 20) u22 22),(R u109 Z2327 109),Z3713,Z6572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14760 ok14760)
