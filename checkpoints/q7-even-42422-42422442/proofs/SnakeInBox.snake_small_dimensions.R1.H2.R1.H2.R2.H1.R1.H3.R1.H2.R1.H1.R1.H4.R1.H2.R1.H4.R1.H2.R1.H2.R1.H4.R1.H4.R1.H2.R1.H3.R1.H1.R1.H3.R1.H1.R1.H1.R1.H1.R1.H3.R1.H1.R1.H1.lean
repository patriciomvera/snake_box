import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 918839882200645660) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 680016) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 15570108496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110510650499207) (lf 107213658423336) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819161231) (lf 8855355976573503766558) (lf 12819161231) (lf 12819161231)) (node (lf 1827033) (lf 855761998687109134) (lf 1827033) (lf 1827033)) (lf 139104933028069)) (node (node (lf 13892706439) (lf 1144026468625399884) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 1117005965339246644) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600517712) (lf 101165807829048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139544861982818492)) (node (node (lf 1279038238836817932) (lf 8265042144118633463824) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369576645) (lf 7527172407557188288576) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 1044936275599491120) (lf 66528037642343) (lf 66528037642343)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 1117004865827602460) (lf 92919941079177) (lf 92919941079177)) (node (lf 999912930287337614) (lf 10738532360) (lf 999912930287337614) (lf 999912930287337614)) (lf 16175194343)) (node (node (lf 10403029131) (lf 112163272884276) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154960) (lf 7527136365566029725736) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 991321) (lf 1062937482922655764) (lf 991321) (lf 991321)) (lf 66528306077753)) (node (node (lf 79724190736521) (lf 9663905808) (lf 79724190736521) (lf 79724190736521)) (node (lf 138551351550138) (lf 131953878499386) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876163) (lf 91270471270436) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 105014166282383) (lf 864777994168942620) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 9150593972437638709312) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 15838576688) (lf 132506789388489) (lf 132506789388489)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 1597475) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346338) (lf 7084306415907579953182) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388905489) (lf 9127460872) (lf 44535388905489) (lf 44535388905489)) (lf 62129856716849)) (node (node (lf 9887797112474236461066) (lf 16107462768) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987412517) (lf 13825835086) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 97866467393556) (lf 1827037) (lf 1827037)) (lf 1121531562716496056)) (node (node (lf 1946329107) (lf 8264852992934283558928) (lf 1946329107) (lf 1946329107)) (node (lf 12819325087) (lf 113263388508236) (lf 12819325087) (lf 12819325087)) (node (lf 7047258181) (lf 1098981674178215972) (lf 7047258181) (lf 7047258181)) (lf 3244303)) (node (node (lf 123158188531856) (lf 1134999473395925020) (lf 123158188531856) (lf 123158188531856)) (node (lf 119310502109321) (lf 8265069198701746569292) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 882808893406216248) (lf 7449976939) (lf 7449976939)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 136352529055772) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 131951999451166) (lf 130303739125901) (lf 130303739125901)) (node (lf 134155184308420) (lf 97865930522636) (lf 134155184308420) (lf 134155184308420)) (lf 16577896691)) (node (node (lf 43432789794823) (lf 1008913531800387648) (lf 43432789794823) (lf 43432789794823)) (node (lf 8120639529) (lf 16107044916) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 801730904363253796) (lf 8389369885) (lf 8389369885)) (lf 2072701)) (node (node (lf 1261056277933637652) (lf 112159850332176) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115624304824) (lf 139654083887216) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 107763280150566) (lf 15369543845) (lf 15369543845)) (lf 3359007)) (node (node (lf 774711505958748292) (lf 12885426204) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13758980235) (lf 9395920908) (lf 13758980235) (lf 13758980235)) (node (lf 13429788193594314408036) (lf 13154877508) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1116998268757737500) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472097464460) (lf 5239505895649074839560) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 16375513168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 110512261177481) (lf 1135014319756378152) (lf 110512261177481) (lf 110512261177481)) (node (lf 104465014505614) (lf 9298239963929923944478) (lf 104465014505614) (lf 104465014505614)) (node (lf 2023647) (lf 101164599672846) (lf 2023647) (lf 2023647)) (lf 1135043461982863588)) (node (node (lf 9346855575561) (lf 1117015863829921888) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610987) (lf 1135030259721961524) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709958095064) (lf 1540256) (lf 123709958095064) (lf 123709958095064)) (lf 14093884496544365527102)) (node (node (lf 10478164980977407000588) (lf 7600977371862391160848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840311429) (lf 7600977398250670227520) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129453998121) (lf 127555966140464) (lf 62129453998121) (lf 62129453998121)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 1080977167783411740) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 90169080578056) (lf 44535523156041) (lf 44535523156041)) (lf 17114718443)) (node (node (lf 13624270987) (lf 138551552344116) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 9150449844055423057960) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101272265) (lf 846766899831537684) (lf 15101272265) (lf 15101272265)) (lf 13872496543862660726840)) (node (node (lf 720655664502898824) (lf 918813493921284112) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738356244511) (lf 109964048269376) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 11006246948) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 1008893184392282140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 9372026958916594040896) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 828760193340211250) (lf 128108474212521) (lf 128108474212521)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 107212987154460) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 837764099294576670) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192777) (lf 639588118269378572) (lf 62128917192777) (lf 62128917192777)) (lf 62129454063665)) (node (node (lf 112709673787531) (lf 16644595832) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864341) (lf 16912842876) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 101165002326036) (lf 1827019) (lf 1827019)) (lf 8389615723)) (node (node (lf 10000416900) (lf 11543904272) (lf 10000416900) (lf 10000416900)) (node (lf 1144019871287689374) (lf 138552156323916) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693605) (lf 11006509092) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 417827) (lf 102266124582940) (lf 417827) (lf 417827)) (node (lf 972888033719779464) (lf 9298167931624653324364) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846266603) (lf 107764488110136) (lf 16846266603) (lf 16846266603)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 9150422816960100646942) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184144532) (lf 12617613324) (lf 134155184144532) (lf 134155184144532)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 918844288233209928) (lf 87420906365067) (lf 87420906365067)) (node (lf 16644513960) (lf 918836583665713204) (lf 16644513960) (lf 16644513960)) (node (lf 1810637) (lf 11007164452) (lf 1810637) (lf 1810637)) (lf 1711436586065690716)) (node (node (lf 2080612379) (lf 138548129792016) (lf 2080612379) (lf 2080612379)) (node (lf 1597507) (lf 7527136375461634375738) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 130853024677926) (lf 7449927719) (lf 7449927719)) (lf 3490079)) (node (node (lf 1026915284114751620) (lf 15033171996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 1310803) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 15839232108) (lf 132507057873069) (lf 132507057873069)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 927851479636181020) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 7010393326728413020168) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 134155988795496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 900812293645844612) (lf 123158389948512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130854635749518) (lf 11274715176) (lf 130854635749518) (lf 130854635749518)) (node (lf 2023575) (lf 127552879132686) (lf 2023575) (lf 2023575)) (lf 8523800679)) (node (node (lf 44531361898505) (lf 1135039058432458864) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150619963546) (lf 1144046255204073524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958062240) (lf 1310800) (lf 123709958062240) (lf 123709958062240)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399830) (lf 8855364976076177129488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 9298077853035035983936) (lf 5302198343) (lf 5302198343)) (node (lf 108807751456828358694338600) (lf 127550328799280) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1117015860944044060) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 103363220209672) (lf 53331750412361) (lf 53331750412361)) (lf 17114718415)) (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (node (lf 133053390676130) (lf 1409076) (lf 133053390676130) (lf 133053390676130)) (node (lf 1007709) (lf 846770198366470164) (lf 1007709) (lf 1007709)) (lf 136905775456441)) (node (node (lf 87970662154376) (lf 1116971880478375952) (lf 87970662154376) (lf 87970662154376)) (node (lf 1432179870104240158) (lf 131954281152576) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1925283) (lf 9002812838871671652388) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 123705863954577) (lf 1144001175226662940) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 8265069196502723313736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 1098981675117740082) (lf 136904835670185) (lf 136904835670185)) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 1597468) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 1080950779504132126) (lf 12550758539) (lf 12550758539)) (node (lf 679955) (lf 10738565132) (lf 679955) (lf 679955)) (lf 132507192107241)) (node (node (lf 112711552868493) (lf 17046986878) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737953542185) (lf 1080976072298594380) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 9002866873271107174420) (lf 1663131) (lf 1663131)) (lf 16980599027)) (node (node (lf 188423) (lf 837748699420852240) (lf 188423) (lf 188423)) (node (lf 175926223028280) (lf 138552290541646) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 134151425392676) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 1466531) (lf 426012) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 9298240000213807661152) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943819) (lf 8707908139066776682552) (lf 16040943819) (lf 16040943819)) (lf 3539279))) (node (node (node (lf 1140924423) (lf 878304192522305566) (lf 1140924423) (lf 1140924423)) (node (lf 1062952877763674252) (lf 8265006123018195828766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 680007) (lf 129751768203276) (lf 680007) (lf 680007)) (lf 68727329415221)) (node (node (lf 9731956871) (lf 1117002666804314147) (lf 9731956871) (lf 9731956871)) (node (lf 34638576115755) (lf 1135009369000722484) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 101165807632432) (lf 778319) (lf 778319)) (lf 139104664527069)) (node (node (lf 3959676955) (lf 9297996761853464100880) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 9150512904345811009594) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 12617859114) (lf 15638257831) (lf 15638257831)) (lf 3227941)) (node (node (lf 10847144904496058220550) (lf 17046683676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 14966620196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 129755123646526) (lf 139104396091621) (lf 139104396091621)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 1144024264971190300) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 7010402333927667777544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735787)) (node (node (lf 1006739467) (lf 1597492) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446929) (lf 131952670539816) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120967257) (lf 747685509006147604) (lf 8120967257) (lf 8120967257)) (lf 17114783987)) (node (node (lf 44533509398541) (lf 1144052856904466556) (lf 44533509398541) (lf 44533509398541)) (node (lf 139101174472891) (lf 105565599039546) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 16375873652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 88521357615247) (lf 756691601501437980) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 9150512907644345892928) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 1062977062656868400) (lf 136904835915977) (lf 136904835915977)) (lf 3309875))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 1135039055815114780) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 846777894142672904) (lf 53331750412305) (lf 53331750412305)) (lf 62129856946257)) (node (node (lf 42333143965709) (lf 13826023502) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 12483657786) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007691) (lf 6789203541226405904404) (lf 1007691) (lf 1007691)) (lf 1121531563521933528)) (node (node (lf 12013723795) (lf 7084261372214724771856) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 123158724870216) (lf 140200686117051) (lf 140200686117051)) (node (lf 8929278100447367282850) (lf 8560118002699601379364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 123156108132496) (lf 927833887449874460) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147973) (lf 9371873840927309676616) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 129754318340146) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 112161125400604) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 109961766567966) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482309) (lf 103363488645132) (lf 16443482309) (lf 16443482309)) (lf 16175186152)) (node (node (lf 918828891447050372) (lf 1008908582051905594) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279119913) (lf 13422362676) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389402717) (lf 127553281785876) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 3825393673) (lf 1080943082922737680) (lf 3825393673) (lf 3825393673)) (node (lf 106115691421857) (lf 138553498501216) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 11140464678) (lf 15906676933) (lf 15906676933)) (lf 3440925)) (node (node (lf 88255274414891845003001860) (lf 131948911951900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996939) (lf 9372081032898448162936) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 130854232637496) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 4899086345) (lf 1116982328389730334) (lf 4899086345) (lf 4899086345)) (node (lf 16040419495) (lf 8265042151815214858270) (lf 16040419495) (lf 16040419495)) (node (lf 974919) (lf 10738581518) (lf 974919) (lf 974919)) (lf 13724918087124272316468)) (node (node (lf 10671480971) (lf 1144024269602144328) (lf 10671480971) (lf 10671480971)) (node (lf 105016045559987) (lf 1135017065582231604) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827023) (lf 1310768) (lf 1827023) (lf 1827023)) (lf 1139548161054703804)) (node (node (lf 12550660251) (lf 8265006115321614434320) (lf 12550660251) (lf 12550660251)) (node (lf 11953940561512599404548) (lf 9298167921729048674362) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 129753781469226) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 1384489) (lf 1080966172666970140) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 14966734898) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 129755526299716) (lf 139104396091565) (lf 139104396091565)) (lf 3342697))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 927847081589604380) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970472097464516) (lf 1826896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 1071986461069115472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583335) (lf 9150503881753393463326) (lf 16040583335) (lf 16040583335)) (node (lf 1777863) (lf 78070694674446) (lf 1777863) (lf 1777863)) (lf 16980582645)) (node (node (lf 13892837519) (lf 1008919579315667022) (lf 13892837519) (lf 13892837519)) (node (lf 138001394393267) (lf 1135020364117164084) (lf 138001394393267) (lf 138001394393267)) (node (lf 12986944728738600517712) (lf 1044936279357980728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 8855337954478412857360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490495621) (lf 7600959383852160712768) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755017) (lf 1062950674377408560) (lf 66527500755017) (lf 66527500755017)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1135019264605519900) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998050958) (lf 6125057697579801018376) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140203907735759)) (node (node (lf 11476770955) (lf 123158389325876) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333628944) (lf 7600923341861002149928) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1843417) (lf 10738630676) (lf 1843417) (lf 1843417)) (lf 13872496543863466164312)) (node (node (lf 88520417992845) (lf 837748699420655632) (lf 88520417992845) (lf 88520417992845)) (node (lf 138551150198956) (lf 136351925076026) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876131) (lf 93469494558756) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 105014032031895) (lf 900806791724777500) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486430125394151096454) (lf 9298167925027583557696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 15972810800) (lf 132506789388457) (lf 132506789388457)) (lf 3162431))) (node (node (node (lf 13221568645) (lf 112163272884259) (lf 13221568645) (lf 13221568645)) (node (lf 1342130965958639626) (lf 8855193846986918133790) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192781) (lf 127552476479496) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761)) (node (node (lf 9887797112474035109892) (lf 16107044931) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 15033794656) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 846777894947979284) (lf 1810635) (lf 1810635)) (lf 1121530463204868280)) (node (node (lf 1946329093) (lf 8855148803294062952464) (lf 1946329093) (lf 1946329093)) (node (lf 17114325179) (lf 123158993305676) (lf 17114325179) (lf 17114325179)) (node (lf 7047258149) (lf 12617809956) (lf 7047258149) (lf 7047258149)) (lf 3260687)) (node (node (lf 303139) (lf 1144006672784883740) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 8855365009061525962828) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1098981675520393272) (lf 7315742763) (lf 7315742763)) (lf 3408201))) (node (node (node (lf 10134610055) (lf 138551552344092) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 136350046027806) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960776175764) (lf 846777894411108364) (lf 120960776175764) (lf 120960776175764)) (lf 16846332147)) (node (node (lf 9961376916589078724614) (lf 1080969474624847936) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 136902151184553) (lf 16643981364) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843421) (lf 828752502127525924) (lf 1843421) (lf 1843421)) (lf 14020088513050675347548)) (node (node (lf 1261056277933637640) (lf 123154966773776) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115624304800) (lf 138555109113976) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 11140726822) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 1026915284316102818) (lf 13422362652) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893197963) (lf 9396019212) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144652) (lf 127555966140496) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1135012667535654940) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 720652915320127496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 8781713156148537688168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 756683911430455428) (lf 11544059956) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130854635782310) (lf 9372062969021915398174) (lf 130854635782310) (lf 130854635782310)) (node (lf 1826967) (lf 103363623125006) (lf 1826967) (lf 1826967)) (lf 2023543)) (node (node (lf 26939175854093) (lf 1117015865977405536) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010609527555859234970) (lf 1144037459110920244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764448) (lf 12751994942) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884494345342271550)) (node (node (lf 1279072873654419468) (lf 8265060158517142978576) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15369543813) (lf 8265060184905422045248) (lf 15369543813) (lf 15369543813)) (node (lf 66527500509225) (lf 130854501072944) (lf 66527500509225) (lf 66527500509225)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 1135020364117164060) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412365) (lf 747672308155727880) (lf 53331750412365) (lf 53331750412365)) (lf 16040943823)) (node (node (lf 11476885643) (lf 139651063988276) (lf 11476885643) (lf 11476885643)) (node (lf 11289920812058490978322) (lf 9371810772940340330536) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 16711950553) (lf 738671708118220820) (lf 16711950553) (lf 16711950553)) (lf 13872496542763149099064)) (node (node (lf 79724123619464) (lf 927820693310242832) (lf 79724123619464) (lf 79724123619464)) (node (lf 69823350956091) (lf 112163071557696) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 6789203550022498926628) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 1080950779503951900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 7600977402648716738632) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 9002839868166017318962) (lf 136905372803273) (lf 136905372803273)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 107213658325020) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 1008900885134966814) (lf 11611234443) (lf 11611234443)) (node (lf 53331750363153) (lf 81373255860236) (lf 53331750363153) (lf 53331750363153)) (lf 13577312605488510992464)) (node (node (lf 112711552835723) (lf 16912769148) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 17047060606) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 855787293226024980) (lf 2056415) (lf 2056415)) (lf 8389615675)) (node (node (lf 1237015) (lf 927836090902626320) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 127554355527716) (lf 7852564517) (lf 7852564517)) (lf 3293461)) (node (node (lf 1351843) (lf 109962706092060) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 8855446074954330406990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1044936275599687736) (lf 15906726091) (lf 15906726091)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 9297996769550045495326) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729159) (lf 107761535320076) (lf 729159) (lf 729159)) (lf 1126035163149394098)) (node (node (lf 9731956875) (lf 927851487487967304) (lf 9731956875) (lf 9731956875)) (node (lf 136352328261800) (lf 927843783054671924) (lf 136352328261800) (lf 136352328261800)) (node (lf 2072797) (lf 11141382182) (lf 2072797) (lf 2072797)) (lf 1711436585663037532)) (node (node (lf 1946378259) (lf 139647641436176) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 7600959380553625829434) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 11408900138) (lf 16040927463) (lf 16040927463)) (lf 3522847)) (node (node (lf 1324080283297005574) (lf 16107044892) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388872717) (lf 1826976) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 15973449838) (lf 139104127639757) (lf 139104127639757)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 1008916274136809500) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 720654014831771656) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324303) (lf 130857722298476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900812294115631238) (lf 426019) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35737416572945) (lf 102265856147496) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568620961942) (lf 129751902421006) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 16712130803)) (node (node (lf 44533509398543) (lf 1135039060579942512) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224218816401005428890) (lf 1135043453861691444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843877) (lf 15570567272) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 10551960982613777399822) (lf 8855446040869469945872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912860231) (lf 9371864829330008408128) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803303) (lf 129749620490288) (lf 136905372803303) (lf 136905372803303)) (lf 3326257))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1135030259721961500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434569) (lf 855758700152225800) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017742)) (node (node (lf 15944059559947) (lf 13087801408) (lf 15944059559947) (lf 15944059559947)) (node (lf 133052920774802) (lf 102266124582964) (lf 133052920774802) (lf 133052920774802)) (node (lf 761883) (lf 9002776801278559600660) (lf 761883) (lf 761883)) (lf 136905641238745)) (node (node (lf 10134659219) (lf 1134986279256293392) (lf 10134659219) (lf 10134659219)) (node (lf 1432213954964701214) (lf 136352327729216) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1990851) (lf 97867541135396) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 123708011454623) (lf 11274616860) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 8855365006862502707272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063176) (lf 12617924658) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 107214866432028) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 1116979577059967006) (lf 15772115115) (lf 15772115115)) (node (lf 16443449541) (lf 90169349013516) (lf 16443449541) (lf 16443449541)) (lf 132507124990184)) (node (node (lf 774698310208405636) (lf 17046683715) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362543157) (lf 1080977171810222158) (lf 4362543157) (lf 4362543157)) (node (lf 2056347) (lf 104463537258516) (lf 2056347) (lf 2056347)) (lf 16980599019)) (node (node (lf 10671546515) (lf 900799095143563280) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 139651802185806) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 93469628776486) (lf 15638241477) (lf 15638241477)) (lf 3490073)) (node (node (lf 1351717) (lf 105557411659804) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 127555697705016) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 4899020807) (lf 900827138461597726) (lf 4899020807) (lf 4899020807)) (node (lf 1062952877763625100) (lf 8855301933377975222302) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 974931) (lf 130851279847436) (lf 974931) (lf 974931)) (lf 68727597867109)) (node (node (lf 10671497359) (lf 1117002666804314179) (lf 10671497359) (lf 10671497359)) (node (lf 11585104751532957909018) (lf 1144016568389681204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1040479) (lf 12617777200) (lf 1040479) (lf 1040479)) (lf 139104664527037)) (node (node (lf 3959644171) (lf 7379562399781945344016) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 107763548586026) (lf 16577847527) (lf 16577847527)) (lf 3309861)) (node (node (lf 11342766215) (lf 864793387331960860) (lf 11342766215) (lf 11342766215)) (node (lf 100344237589254090412032012) (lf 122607894986800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 134153170223166) (lf 132507057823949) (lf 132507057823949)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 927853678659469340) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 720657313366704136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194347)) (node (node (lf 2885787659) (lf 107214866432052) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381381648) (lf 138549740404776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 794713) (lf 765699907515662356) (lf 794713) (lf 794713)) (lf 17114783975)) (node (node (lf 44533509398537) (lf 711647907975233552) (lf 44533509398537) (lf 44533509398537)) (node (lf 139100906021037) (lf 109963645616186) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 747687701318516772) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 105014166282395) (lf 86864908501020) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 9298086860234290741312) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 1071984262045827120) (lf 136904835915945) (lf 136904835915945)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962452104) (lf 1144046255204073500) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434513) (lf 101164197019656) (lf 62127843434513) (lf 62127843434513)) (lf 62129856946225)) (node (node (lf 9887580933094851559428) (lf 15033720928) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 12886310976) (lf 31339638579221) (lf 31339638579221)) (node (lf 614427) (lf 846774596413046804) (lf 614427) (lf 614427)) (lf 1121531563521933496)) (node (node (lf 12013756563) (lf 7379409277394614468624) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 131954818023496) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 9002839860469435924516) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 123158188531870) (lf 1008898681950502940) (lf 123158188531870) (lf 123158188531870)) (node (lf 110514274869385) (lf 8855446071655795523656) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579047833768) (lf 130853829984306) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 112163272884252) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832672917) (lf 855760899175481356) (lf 14832672917) (lf 14832672917)) (lf 16175169768)) (node (node (lf 918828891648401540) (lf 1008913531397734458) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639541) (lf 13690830900) (lf 8120639541) (lf 8120639541)) (node (lf 6510321693) (lf 129752305074196) (lf 6510321693) (lf 6510321693)) (lf 17114816699)) (node (node (lf 3825377289) (lf 1116971880478572560) (lf 3825377289) (lf 3825377289)) (node (lf 106115691389089) (lf 139653010145376) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676901) (lf 8560118003799113007142) (lf 15906676901) (lf 15906676901)) (lf 3473693)) (node (node (lf 95119098552453) (lf 136347495333916) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302214667) (lf 1004392885984198664) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930667) (lf 134152767569976) (lf 68727060930667) (lf 68727060930667)) (lf 3318163))) (node (node (node (lf 4899282953) (lf 1116999920575774750) (lf 4899282953) (lf 4899282953)) (node (lf 12819193999) (lf 8855337962174994251806) (lf 12819193999) (lf 12819193999)) (node (lf 581655) (lf 90169483231246) (lf 581655) (lf 581655)) (lf 139104933028083)) (node (node (lf 113810124955787) (lf 927853686511222860) (lf 113810124955787) (lf 113810124955787)) (node (lf 105016045559979) (lf 1144024264971190324) (lf 105016045559979) (lf 105016045559979)) (node (lf 2089183) (lf 828760198708920370) (lf 2089183) (lf 2089183)) (lf 1139548161054572732)) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 13758963909) (lf 9298239979323086733370) (lf 13758963909) (lf 13758963909)) (node (lf 15503777959) (lf 130853293113386) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 26940786663461) (lf 1135009369000722460) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 14966784056) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 130855037943876) (lf 132507057627309) (lf 132507057627309)) (lf 3178861))))) (node (node (node (node (node (lf 90119) (lf 3162479) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 1008911876090232860) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 15973736558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167116) (lf 15838576720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 92918464454789) (lf 864783498371137576) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040386703) (lf 8265069173412979130398) (lf 16040386703) (lf 16040386703)) (node (lf 2023641) (lf 9529851918) (lf 2023641) (lf 2023641)) (lf 16712114405)) (node (node (lf 7600770206283894702214) (lf 1135020366734786638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911276699) (lf 1144027563506122804) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348696) (lf 12349341752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902529118)) (node (node (lf 1279072873654468628) (lf 9150485859658302554128) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15369609413) (lf 8265042170506912530496) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642313) (lf 12348489776) (lf 66528037642313) (lf 66528037642313)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 1144026463994478620) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 738665108900970504) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17114734831)) (node (node (lf 13624254603) (lf 131954482479156) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161333628944) (lf 8265006128515753967656) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777865) (lf 6567779561946705330196) (lf 1777865) (lf 1777865)) (lf 13872496543863466164280)) (node (node (lf 88520417992841) (lf 864770297587531792) (lf 88520417992841) (lf 88520417992841)) (node (lf 138551351550124) (lf 138550948364346) (lf 138551351550124) (lf 138551351550124)) (node (lf 1925351) (lf 828752495148138532) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 918821190502694940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 16375513136) (lf 136904835899593) (lf 136904835899593)) (lf 3277119))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 94568603615262) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395921) (lf 639588116121894924) (lf 53331750395921) (lf 53331750395921)) (lf 62129722695729)) (node (node (lf 9887797112474236461060) (lf 16107724912) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638464533) (lf 16107536496) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 828743700665794580) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 3557007381) (lf 7084306408210998558736) (lf 3557007381) (lf 3557007381)) (node (lf 140200551866527) (lf 131955086458956) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 104464611000356) (lf 7852630117) (lf 7852630117)) (lf 3293455)) (node (node (lf 319523) (lf 11543150620) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 9298086866831360507980) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 12617973816) (lf 7449960491) (lf 7449960491)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 139651063988252) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 138549069316126) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184308372) (lf 101164465455116) (lf 134155184308372) (lf 134155184308372)) (lf 16443662515)) (node (node (lf 9961593089371192508422) (lf 1080971125838446656) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12886417576) (lf 16912449588) (lf 12886417576) (lf 12886417576)) (node (lf 15101305037) (lf 90170691551268) (lf 15101305037) (lf 15101305037)) (lf 1711436586065756268)) (node (node (lf 1261056277933621256) (lf 131951059927056) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 106115624272032) (lf 139654620758136) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449944167) (lf 127554489745446) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 13690830876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634004080183119200394) (lf 14966489108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 1540176) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 1144019866924613660) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097415308) (lf 630578717843881992) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 129757942218856) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 1409187) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130853293572238) (lf 9372080983420424912926) (lf 130853293572238) (lf 130853293572238)) (node (lf 2023623) (lf 12617629710) (lf 2023623) (lf 2023623)) (lf 8523817079)) (node (node (lf 44531361898509) (lf 1135030264486920288) (lf 44531361898509) (lf 44531361898509)) (node (lf 9224227824150620029098) (lf 1117024657037197364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 13154648132) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 140204578889967)) (node (node (lf 1302559) (lf 8855355968876922372112) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8855355995265201438784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820840) (lf 1540144) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1144027563506122780) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434573) (lf 8560036922513145774088) (lf 62127843434573) (lf 62127843434573)) (lf 140203773452495)) (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 8855364989270316662824) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711885001) (lf 9002749779680795328532) (lf 16711885001) (lf 16711885001)) (lf 136905775554793)) (node (node (lf 87970662170764) (lf 1008885487810871312) (lf 87970662170764) (lf 87970662170764)) (node (lf 69823350956063) (lf 113262583201856) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 846774597486788644) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 1116979577059786780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 101167015591986) (lf 136905372803241) (lf 136905372803241)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 13087637532) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 10603626526) (lf 15772000427) (lf 15772000427)) (node (lf 62127843385361) (lf 87970325856268) (lf 62127843385361) (lf 62127843385361)) (lf 13577312605488510795824)) (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363446580124630417428) (lf 1008908582655885370) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1826971) (lf 1098981673104474132) (lf 1826971) (lf 1826971)) (lf 8523833403)) (node (node (lf 188435) (lf 1008900884195442704) (lf 188435) (lf 188435)) (node (lf 35738356228145) (lf 123159127523406) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 129753378816036) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 1368227) (lf 112161729380380) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 9298239990318203011150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1062950674377605176) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 9371783745845017919518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974937) (lf 9395896332) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 113809185431691) (lf 1008916280780783688) (lf 113809185431691) (lf 113809185431691)) (node (lf 136352328261800) (lf 1008908577555300404) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353229) (lf 93469226434602) (lf 16980353229) (lf 16980353229)) (lf 139105067245805)) (node (node (lf 1946378251) (lf 8264979093723850162192) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 8265042167208377647162) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 97867943788586) (lf 16577798375) (lf 16577798375)) (lf 3178789)) (node (node (lf 1324114368224616482) (lf 16643981340) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928820162573) (lf 122606552743972) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 16376103028) (lf 139104127639725) (lf 139104127639725)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 1080973869248479260) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 639585917098639368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 134156257230956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 900812294115631236) (lf 1335348) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62126769446953) (lf 105564391079976) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 130851414065166) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 26939175837705) (lf 1144046259834699888) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227823600260169882) (lf 1144050653250650164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 15839002732) (lf 876645) (lf 876645)) (lf 1148555359906676926)) (node (node (lf 10551960982613777367054) (lf 9150593946049359642640) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302181895) (lf 8265069192104676802624) (lf 5302181895) (lf 5302181895)) (node (lf 132506789404873) (lf 130849266335792) (lf 132506789404873) (lf 132506789404873)) (lf 3162419))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1144037459110920220) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523123217) (lf 1044909887320358920) (lf 44535523123217) (lf 44535523123217)) (lf 1974385)) (node (node (lf 42333143932939) (lf 13423370312) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376418857106) (lf 123156845822004) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680011) (lf 93468420816916) (lf 680011) (lf 680011)) (lf 136905641238713)) (node (node (lf 10403094675) (lf 1143993478645252112) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 138551351017536) (lf 12953575611) (lf 12953575611)) (node (lf 1990819) (lf 846777896021721124) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 123708011454609) (lf 864783491727163420) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877768) (lf 9150512912042392404040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 104465550524466) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 107215269134364) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 102265185058846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564237461) (lf 91268860657676) (lf 14564237461) (lf 14564237461)) (lf 132507124990184)) (node (node (lf 918813498284261508) (lf 17047249022) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524816023605) (lf 12482723892) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126021967398912154) (lf 107762072190996) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 16980598971)) (node (node (lf 10671546503) (lf 918813493921480720) (lf 10671546503) (lf 10671546503)) (node (lf 175926222979120) (lf 131956428636256) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241445) (lf 828753594659766310) (lf 15638241445) (lf 15638241445)) (lf 3375389)) (node (node (lf 10773132748219717271556) (lf 113254932578332) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302231115) (lf 9372081019704308629600) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 8781713129760258621496) (lf 16846250155) (lf 16846250155)) (lf 3359067))) (node (node (node (lf 1140924421) (lf 918841536971112478) (lf 1140924421) (lf 1140924421)) (node (lf 12819194023) (lf 9371810767442782191646) (lf 12819194023) (lf 12819194023)) (node (lf 679959) (lf 87970460073998) (lf 679959) (lf 679959)) (lf 68727597867061)) (node (node (lf 113810124972175) (lf 1117002671837872200) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751532957843482) (lf 1008911876090232884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778271) (lf 10738073648) (lf 778271) (lf 778271)) (lf 139104664395965)) (node (node (lf 10671579283) (lf 7527136352371890192400) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 8855446063959214129210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 11409162282) (lf 16040911047) (lf 16040911047)) (lf 3326245)) (node (node (lf 15503532199) (lf 918836583665713180) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 107757710114864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 13153992772) (lf 132507057823917) (lf 132507057823917)) (lf 3228009)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 1008918473160097820) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717199) (lf 87970057420808) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735783)) (node (node (lf 2885804043) (lf 107215269134388) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154984) (lf 7084387486198430908456) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8120901705) (lf 801728704534691860) (lf 8120901705) (lf 8120901705)) (lf 1144050661371822310)) (node (node (lf 10035389073414974177288) (lf 756683904920027152) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 139101174472877) (lf 112162668904506) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 6789149506826970382372) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 88521357582479) (lf 10603446300) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 9371873836529263165504) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 15570108464) (lf 128108608430249) (lf 128108608430249)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1144050653250650140) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 103363220471816) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913489)) (node (node (lf 81000833945388945089052676) (lf 15033983072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 13423181896) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007643) (lf 801722102901522452) (lf 1007643) (lf 1007643)) (lf 1121531563521802424)) (node (node (lf 801725406134829203) (lf 7526983229984559317008) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 17114341567) (lf 138551887888456) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 101166076067876) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 1008911880453079184) (lf 1080956277062172700) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147913) (lf 9298239987019668127816) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 134152364916786) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 123158389325852) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059277) (lf 113260301500446) (lf 103915460059277) (lf 103915460059277)) (node (lf 16443482261) (lf 76971183046668) (lf 16443482261) (lf 16443482261)) (lf 1990771)) (node (node (lf 1171471) (lf 1135014320964337722) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 13825065012) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 134150351650836) (lf 8389369933) (lf 8389369933)) (lf 16846315707)) (node (node (lf 1261038683465875464) (lf 102264245534736) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115557171361) (lf 136355548954736) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 101166210285606) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 125905692598437) (lf 139646432870428) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 122604673695752) (lf 13893214411) (lf 13893214411)) (node (lf 68726792478797) (lf 1098982775300456510) (lf 68726792478797) (lf 68726792478797)) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 1135014319085289502) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583339) (lf 9371846796239801221150) (lf 16040583339) (lf 16040583339)) (node (lf 974871) (lf 93468018163726) (lf 974871) (lf 974871)) (lf 16712114419)) (node (node (lf 13892706443) (lf 1080976073842098252) (lf 13892706443) (lf 13892706443)) (node (lf 105016045559963) (lf 1117004865827602484) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826975) (lf 11946688562) (lf 1826975) (lf 1826975)) (lf 1139548160517701820)) (node (node (lf 12550627467) (lf 7527172381168909221904) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 9372062984415078187066) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 11945787440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863)) (node (node (lf 31338833174565) (lf 1144016568389681180) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629957) (lf 1827004) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1062977062656868432) (lf 139104127590605) (lf 139104127590605)) (lf 3195245))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1080969471201902620) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062962225558880396) (lf 16376389748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167084) (lf 15972810832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 110510650499205) (lf 878307491728326696) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583311) (lf 9150666011339979096094) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 846777894545326094) (lf 1777815) (lf 1777815)) (lf 16980549861)) (node (node (lf 1187857) (lf 1080987068958376032) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 1080987063388209204) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315920) (lf 12617777232) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902398014)) (node (node (lf 1279072873654468620) (lf 9371846788543219826704) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13758931077) (lf 8855337980866691924032) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642281) (lf 12617121840) (lf 66528037642281) (lf 66528037642281)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 1008919572671741980) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 8560027915313891016712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194319)) (node (node (lf 11476787339) (lf 136352529055796) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 2040025) (lf 6789140490831622602772) (lf 2040025) (lf 2040025)) (lf 13872496543863466033208)) (node (node (lf 88520417976457) (lf 900799095143366672) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564735) (lf 139650460008506) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1044925280483147812) (lf 1990887) (lf 1990887)) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 927828389891653660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 9298239982621621616704) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 846777896961245234) (lf 136904835899561) (lf 136904835899561)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 11544018974) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843418129) (lf 7010402336126691033100) (lf 62127843418129) (lf 62127843418129)) (lf 62129722499121)) (node (node (lf 95117487743115) (lf 16644333688) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864357) (lf 16644407416) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 9002839851673342902292) (lf 1810587) (lf 1810587)) (lf 8523849851)) (node (node (lf 10182836931262867980292) (lf 8855193839290336739344) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 17114325151) (lf 136353133035596) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 107763145932836) (lf 7315693637) (lf 7315693637)) (lf 3440913)) (node (node (lf 352291) (lf 1409052) (lf 352291) (lf 352291)) (node (lf 1044953874296258756) (lf 8855446073854818779212) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 104465953177656) (lf 16040960235) (lf 16040960235)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 107213927727134) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154915709076) (lf 103363488907276) (lf 134154915709076) (lf 134154915709076)) (lf 16577880243)) (node (node (lf 9961593097067841052682) (lf 1135014321366990912) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16644571321) (lf 17046683700) (lf 16644571321) (lf 16644571321)) (node (lf 16980386013) (lf 1044925284241702948) (lf 16980386013) (lf 16980386013)) (lf 1711436586065756252)) (node (node (lf 1269787) (lf 136349106503696) (lf 1269787) (lf 1269787)) (node (lf 106115490054304) (lf 139654889193596) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047274535) (lf 129753513033766) (lf 7047274535) (lf 7047274535)) (lf 3473695)) (node (node (lf 1026913085091496068) (lf 13825064988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 14966587472) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 15570796648) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 918844280247222300) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 846753704886501384) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 130857453863016) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7379454313395251101828) (lf 1597612) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635782286) (lf 11544100904) (lf 130854635782286) (lf 130854635782286)) (node (lf 1630359) (lf 9530114062) (lf 1630359) (lf 1630359)) (lf 8523800691)) (node (node (lf 26939175854089) (lf 1144037463741677664) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227824150620029082) (lf 1135039055815114804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095008) (lf 134151156957264) (lf 123709958095008) (lf 123709958095008)) (lf 140204578824383)) (node (node (lf 10551960965571011592206) (lf 8265069165716397735952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 9150503900445091135552) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 13153894448) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1080987063388209180) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 91268592222216) (lf 44535523155985) (lf 44535523155985)) (lf 17114718439)) (node (node (lf 7453250302387237781643) (lf 13087752250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266595197074) (lf 8855446054063609479208) (lf 102266595197074) (lf 102266595197074)) (node (lf 761931) (lf 90169885884436) (lf 761931) (lf 761931)) (lf 136905775554745)) (node (node (lf 87970662170760) (lf 1080943082922541072) (lf 87970662170760) (lf 87970662170760)) (node (lf 69823216705567) (lf 123158187999296) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925315) (lf 801730898994544676) (lf 1925315) (lf 1925315)) (lf 3227913)) (node (node (lf 106113677910161) (lf 1134993975837704220) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 8855355999663247949896) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 855787295239290930) (lf 132506789159081) (lf 132506789159081)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 1335324) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 900806791724957726) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 87970326118412) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488242360368)) (node (node (lf 112709673787525) (lf 17046683683) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 1144016571477246010) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 12617678868) (lf 2056395) (lf 2056395)) (lf 17114833147)) (node (node (lf 253975) (lf 9664102416) (lf 253975) (lf 253975)) (node (lf 1441187619047669808) (lf 131955220676686) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 130852890460196) (lf 15906709733) (lf 15906709733)) (lf 3408153)) (node (node (lf 1400995) (lf 131952938975260) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 9150666047623862812768) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846282987) (lf 12348686392) (lf 16846282987) (lf 16846282987)) (lf 3457359))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 7527136360068471586846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729111) (lf 127552744914956) (lf 729111) (lf 729111)) (lf 68727597867123)) (node (node (lf 87420906365063) (lf 1080973874818842696) (lf 87420906365063) (lf 87420906365063)) (node (lf 1531963) (lf 1116994970222805044) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 11409817642) (lf 794719) (lf 794719)) (lf 139105067245757)) (node (node (lf 3959660571) (lf 9150422809263519252496) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 9150485882748046737466) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 101166478721066) (lf 15638257863) (lf 15638257863)) (lf 3195173)) (node (node (lf 10847144904496058220550) (lf 16912449564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 1004403882979688484) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 12751339582) (lf 130307900154029) (lf 130307900154029)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 1135017065582231580) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 846754804398145544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503521126143666995278)) (node (node (lf 1138699) (lf 548916) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 123156577386536) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288969) (lf 738678309751390228) (lf 6510288969) (lf 6510288969)) (lf 16712130791)) (node (node (lf 44531361882121) (lf 1135043458626453624) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115557187757) (lf 1144052852273938484) (lf 106115557187757) (lf 106115557187757)) (node (lf 876647) (lf 15973220462) (lf 876647) (lf 876647)) (lf 1148553160883421374)) (node (node (lf 88521357615255) (lf 9298167898639304491024) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217785703672605851654) (lf 8855365002464456196160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 655408) (lf 132506789404841) (lf 132506789404841)) (lf 3227955))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1117024657037197340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192783) (lf 9127198728) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281)) (node (node (lf 15944059559941) (lf 13691805772) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 139649520484404) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007699) (lf 9932505108) (lf 1007699) (lf 1007699)) (lf 136904835801273)) (node (node (lf 12013707411) (lf 86871082516496) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 139650862661696) (lf 106115691405471) (lf 106115691405471)) (node (lf 1597603) (lf 828752496758816804) (lf 1597603) (lf 1597603)) (lf 3195149)) (node (node (lf 105563922088080) (lf 918826688060915740) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135754527527676485861384) (lf 9298086864632337252424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 11946033202) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 109964249595932) (lf 4764803079) (lf 4764803079)) (node (lf 103915460059301) (lf 105563719991326) (lf 103915460059301) (lf 103915460059301)) (node (lf 16443449493) (lf 93467883945996) (lf 16443449493) (lf 16443449493)) (lf 16175186156)) (node (node (lf 918828891648401546) (lf 918841538850160698) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639465) (lf 12885426228) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 9932767252) (lf 6510321741) (lf 6510321741)) (lf 17114816755)) (node (node (lf 86871553228934) (lf 1008885487811067920) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421881) (lf 136354475212896) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443613413) (lf 1044926379994775590) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 10773348921001831055364) (lf 123151745187868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181279307) (lf 9298276037806919712880) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 129754720993336) (lf 15772246187) (lf 15772246187)) (lf 3391835))) (node (node (node (lf 2751602697) (lf 1008913529518686238) (lf 2751602697) (lf 2751602697)) (node (lf 11476983951) (lf 7600959365160463040542) (lf 11476983951) (lf 11476983951)) (node (lf 778263) (lf 87970460336142) (lf 778263) (lf 778263)) (lf 68727329300533)) (node (node (lf 13892722831) (lf 1135017070347386952) (lf 13892722831) (lf 13892722831)) (node (lf 11585104749883086422042) (lf 1117002666804314164) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843423) (lf 127554087092272) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 10671579275) (lf 7600923328666862616592) (lf 10671579275) (lf 10671579275)) (node (lf 11953940559313576148996) (lf 9150593969139103825978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 127554758180906) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 1035920284480454790) (lf 1008908577555300380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 1826864) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 127556503011396) (lf 139104396091597) (lf 139104396091597)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 1080976068271767580) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071978770998051014) (lf 87970057682952) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 132507192058063)) (node (node (lf 9597722763) (lf 109964249595956) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862660448272) (lf 7379562412976084877352) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 729161) (lf 828750302298963988) (lf 729161) (lf 729161)) (lf 2039929)) (node (node (lf 10035389090457605750792) (lf 79168327090192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105565801365676) (lf 123157785346106) (lf 105565801365676) (lf 105565801365676)) (node (lf 1990885) (lf 8560036937906308562980) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 105014166282391) (lf 837756396002066460) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503843527) (lf 8855446067257749012544) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 1071986461069115440) (lf 136905372803301) (lf 136905372803301)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 1342104577679573002) (lf 1144052852273938460) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62127843418185) (lf 12617580552) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913457)) (node (node (lf 9887797105876965343236) (lf 16107044899) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 13691617356) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 9002812830075578630164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9187586568371679461560)) (node (node (lf 1220629) (lf 7600770206279531741200) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 139651399532616) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852597349) (lf 855787294299766820) (lf 7852597349) (lf 7852597349)) (lf 3162383)) (node (node (lf 1008911880453079184) (lf 1116985074618007580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 9372026963314640552008) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 855787295641944120) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 131954482479132) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884139) (lf 123155906297886) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443285653) (lf 9395634188) (lf 16443285653) (lf 16443285653)) (lf 7852679219)) (node (node (lf 43432789811215) (lf 900827140743299136) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705081) (lf 15033172020) (lf 8120705081) (lf 8120705081)) (node (lf 6241755165) (lf 90170691289124) (lf 6241755165) (lf 6241755165)) (lf 16846250171)) (node (node (lf 1261056275651919880) (lf 105562780467216) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 869299194305118368) (lf 138554572243056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547813) (lf 12617826342) (lf 16443547813) (lf 16443547813)) (lf 3522845)) (node (node (lf 125905692565637) (lf 12482723868) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772262603) (lf 1004403881100640264) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 12752224318) (lf 68727060930637) (lf 68727060930637)) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 1144021518340046878) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040419471) (lf 8265060166213724373022) (lf 16040419471) (lf 16040419471)) (node (lf 103367511432038938879508502) (lf 103363622862862) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549875)) (node (node (lf 10671480967) (lf 1117004870861127756) (lf 10671480967) (lf 10671480967)) (node (lf 103916399648939) (lf 1144026463994478644) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 103366442352696) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 837756402512576650) (lf 7600959357463881646096) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 9372080998813587701818) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 101160438923312) (lf 1908841) (lf 1908841)) (lf 3326247)) (node (node (lf 22542605918217) (lf 900825483422728220) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 13154017348) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1071984262045827152) (lf 139104127590573) (lf 139104127590573)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p28701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e46225807918813e3e36886fa9f1b11e41da4f8b8b3e3e0c29c4f8986323db27c3c14503093e1603c815e9f07179c36986f69e3b15540f14ef582d21b1c19781851dea3c727bfc4fd1efd3e0624b844b0a053dfe19b8e289efb13ac2324f7b89b63cba7a1c0f303811d863d487af106e1f9c3b087e51e8606427bccf2f029e1fa40c8876b8f661daa7bbc4d30df53dd626d849b1e5e05847b9c7e11ee320743a84f6f8d2e1a4c29c4f6d8daa1bea7b5c7a90f5e20dc3f387610fca064425985049e033c040c84efd9dfa20d27a9c4f309b63d4a7b4c4fb067e069c26987129ecf1b6436b85389ecb01140a4801b01b13d8e36b866a9ec313ec36d83450e313d7e07a84209ebb13a42324f5b86f611827acc0b1030d3d5e3f387e49dc7171c3288ee29eab04dc1574f5389363cdc2824f5182de06127a7c1851e9b3c243a74ef982d2053c77c81909c6f38dc0b04f4b829e3c827a4c4fb068e025631287168127024c00480949e8f13ec1a387129e1f167c7874f458ec220dc3d483529d7b15ac2a78ebc9e8711bc2824f418cfa1a1479fc6291e7b18bc29c4f3b80f20eca30ec6cb0dcd186630c861d0a713ce62798f389e3b13cc78e4f398a0a1f7441b8f1d8ec220d478e4f2789e63c9a286c4f70a193cde1a88f358fca1f9c3d74f338fba3cc641b88349e5f126c282450d894e138c2864f2d8e0e20d441b8f2b8f520d42794c32d09ea3c9e26c8efb1e3e20a4236882b0fbe141278ac4f71e293c961cc83ce9e4720ac4144f2189ea0ca40b881909e3f13cc3638efb0e0e20a441588389e3b064423e87069e370d0c3894f198db61a5478bc4fb06721c4a78ac4ab1e0d3c4e2b587109e231b9c2828e519ca220a2787c69509f6164c29c86d90c321c42786c6851e17396429c46818cf61a0429c47698fce1da2784c82b0ead3c1e273850c9e0b1b243744f038fca1f9c4104f0186a23bfe3b08efd906e1ea277dc6c70dcd3be60c28ef78ec23bd641b87549ceb13dc73a4ef3894e1af2778c3910765075e01d81d69ddf13a41bd84629ddb0b7c25081628af315ec2bc849280d707342bd806a9dd720843a9c7e70ea53ba62a785b49dcf15442da4ee58aa60ee42dc4ee38a9e182212ec1cf0146097412a4ee18b9a028c13082549dbf0a6c76ece770edd036e37985570c15035e06b800b01b53b560e88ed49db715743444ed98b8a3b4a76bc06309253b5609b82b49da702741214ed189c611923bdc36b0ef53b3e206876c9d9b074433282b28f7b1f6c3de4ecb826e3b2602281489d8f170c2f24ec58136030a1bbc36b06ed3b0e1948a4c9c37074470d4ec18132042c05d4ebf877216da75ec6510b6d01ae03581f68d871e2c322829c8d771aec24286c28feb20543fa4ebb82fa05ec0124eb9866a0c2a39bc8250e6d18ae31585389d6f13b437d471b8e36001a75ac10b05353ace0bd830e8eef1ddc4118eb18f160a6a757c55b0c0d3ab62b2863f0b193aae74982a29d53072c02581e887fb0ff41fb84d48f2b208c3ca4797899e1022380c797102a1e1237cc6f9098a1c02409c56b0b691eee3dd880710253a9e2f0829d1d4b39dc3fe4ea38396011c13181e08e3b170c0e3871c9cfb1cdc73bc8250f191c7604d83ef0e39200e0e58e7c8f03072c73b471d8bc61fec38e878104851ca639488029d43208c3bb424581360fbc73d82449d3f072c027856103cd3a762a2836b006a1dee1f783788e431c843bd47ef8a321ca43f74e9b8b86090274cc6051d2f17242e584d49d2b0a74749c77710461e2a748c6650d113a3e04d823e9d1b072c332855f03d2003415947798ef23a2e41287829d13103439a4e8786da013c2b0838c8e97129c23341ed838a07b2392c7250e9510364118780880f103426184069d0b17940618e8390021cee3ed873a9d031ce43dcc8150f710ad633282b49cff072c027856103c91dc640a8770815b175c05682549cfb157c33282b5001a07a273dc5e31cf31e0441187fa9cef0abc158800d0a3e07a273ac4e30946142a0f7c1c700b207ba739c8370ec139c62a985b29cdb156437b497f92fe39c4736843f085226424bfce731cda260c216897e9ce739cc5d7842f176539ce223843b175539c62268441086a2f0a737c95b00f22bda736c989131a10cc4be43d180aa0f42735c239046615542d94e69815a13523e3c5390c3e18222dec80d0f8d16ee2de851b0b75309e10381fb184d399e27b84ab0a19392e27b8e4a9ccb13e472243b9877e0ee42494dd19cca19243238dd09ccb36043218d829cc739643194e618626397e36f86dd0a71397671781ad1cb705dc01243d18ace07c21e5c3d109060f2a72cc5d10b9e135272bc177015d395626d81830a06394e3ab8e5190561f7a727c3d507e511de23e84770e0d393627c83991c970f742104e4984920a3a723c6d504920c6c1884e4587321092721c3991c8313dc2104e3f8db61c5271ec4f709ca142271dc6d50dfd38e60b18e378ec220dc3a64e358e0e38ce3b487e7107938c60b782f2861b175c26a430b861a134c1854e2f82a605d40d64e2d8aa216ca2fec2d506a117ae2f585fd0a7138ae2f685ff0a7138a60bc81a69c4f2ccc1698ae29c4b135c22283f29c4713bc227849b0a0d388626b84ef088a387e24d85009c3b028405284d49c3704dc1594e198386075a70bc04501a9) (ReplayFast.packedGroup 6 0x3cc094504f868e40a2826c55d0719412e1ee841e9dbb386476e82a4a09312ec20b50478a863862822c1530279410e2a190418ee2386281fc7230fa940de270861ca06b1f6481a903706e619b4234503d8f220a6a81dc04f0ac207a281ccf030a0d40de2c286aaa06b1f143ec8585076211e435450338d9e1c4280dd01b0e213e661ea84149f0f3c244024f8189b640ba7bac3f109721ba27b5c04d07193b4e76980be9e1b0f742104ef98bb2102277ac5b107953b4e38f87389d371dcc39d80c48f8f1f1c32c4e8f87320f1a72ec13f1eb9395601f804308c5309e0308492906f0e14230482b827e119a412c4e30a11208e33e8f0c8f8f171c3e342458a8e091240ec4e11de9206e2778f74902b13bc7b544f589ea3be23b0c4ef0ec1203627e8e5c900f13bc72a480589c23e1a3fec4ef1f01075e2a681d68ff313bc7cc47ed838a3b4a3bdc5470ef51fae1028c2687a3082c1e847e7838e3a3a383c1c71d35064e27a819283d707140f5450789de141a155c1c90555090e0e38242847f071c11f4241838e0902123c1c7048d0dd61b5837486f30dac1bc441789e2105a279c4f30e0d063e27a818e832b13d40ca470989e61c22382c4f30e09106e278841a882b13c420a441989e210620ecc1c303b107560e181d4897f1f9c25f475d8fce1d7238fc8150e3d1cbe40a872e8f6f20943db476f904a1dba3edc8250ff91f2e40687ca8fb3207440d472790561c9a3e4c82b0f911e6e415879a8f8320dc3e0479d906e1e723d3c7a70ff11efe3d387be872f1f6c1cb47458fb61d12398c7db0e611e9640387a48a33208c28c471b90461c6a3ebc82310091e8e41187a28e7f208c39f45198fd614623eac7ed0a3112fe3ec84be8f831f5425f47278fae12fa1cbc7c1072d001e39380068e3f1c7c0034fc58d9a05c47e250318ace07c60e281f08a0313bc280419189ea0642817c49b0a0713bc281502d8cca04e41594f5b894a13a47ad470b89e61c2a7e8c4eb1fa13c4e27d8f12a0571b3c7ec4f5583a23d5276cc1c71db10ad60e882b49c7f13ec71f41e9839607a20f3c1cb03cd078e0e581e283cb072c0f241e1839607820fbc1cd03ed143e27b850e8a1713dc28543e586e20f921c6c36d0719108627c84208a2313dc28843a386de0e8a12ac1cf04a9108e27c8422883f13e420f442589f21092213c4f9084d1c6627d87188e2313ec388471589f61c5215bc1d1056d0ace0e882b2855f074415742b183a20ac20d5c4fd0355069627e81a49c5313f471441a789fa069a0d4c4fd03511c4e27d87128e2f13ec38b50298d9e3f3a7b1c6991ec53b860e78ee0815b073c0565027895238f2717c4fd1c5d4096021808a9f171af435d8fd50d263e2a0d6c4fd0359025627d83270129408e1cd84929c3f126c27781631ee6387a810c4ad0b561ae280fc03d0115407629385b49fa31a1c7e84f138d363c4a80dc6870cfe186280cc5e71f49405e27c83990925405616482cb1a693fde2708f509ef705a40c24f2f8aaa16da78dc6950ea13c4636384e10dcd1f962778f108ea313ec36d8f1a8b1713bc79787e50fc21f9c40e88210ea2162a077c4ef1ef503a607480ef0049162e25082e100f6162c7fb450589de1412809c6cb1f5140467a7815c84a7094c30548298d1a1b1c27086750d4e206441588290dcd403e27a814f032140362188ff29e3b072c78e500b827e1192804c6d30da214e23e2c81d0f89401e7b9815ca00b17c480247b38f5a0d423afc7b30ebd3fde7fb8162a00b179c29c50038c4e39127d6c4f30d9a3eb241ac6a9102e20dc27988350e0d3c1e27b8f069ff713ec3128ffaa0033c0c3544fff89b61b347fec16f065e3ce679c846f08da38d27afc4fd07323d7a7fdc3470e29391627e8e44819f033c0124e45820639127fcc4e70946142627b85089fef11f43544ff58b8e3e927f9c39107693ef626f8fbc9efb129c7be4ff1865a3fb27f7c6950d791c8e00387db0e453f9e36a8fe69fdb136c0b48f7989ea3de27f5c14f02c13fa619683509fcf0d0c7ec4abf929202e455f47578fbe20ac3ab81868e931ecc3a447479ee21d1a3e6c8370f993f9672c856b0c65059603b8c3a82bb0594237815c9fb313ec7ec4fe3897a12c40c24fe1858606127efc1611fbb3dc43d64fdb89de3e6479a85fc9fb3189438a480b901a202a7ebc48709221af27eac6970b261ae27e9c4ed0ded3f461c084609f9f13ec34a87129efb1a0c7be4fcd8fca1f9c3d783549e0313d47804fcb8212061a7dbc6a71e433edc4144eff8652053c1a88eff1e413f2627081451f0e3f1e7a681609f8b0cbc71ac4f31c693bae2508eea9e5b13cc7964fc38d8e3f0633a8fa89f7f05bc7c34fbd8172060a7ddc3dd09a93ee633f85389f2f13bc26c86c71f2d3bae0b08eeb0d4d3ede41588189f6b1d743f388309f671b2c7d8c6750dcd39de7c686a29c6b38d40c847838f0639dc14d4f9f89f63e7a7d7c4c5098e0c3a7d6c68d06563cb277ecefd06a53eae09f81849f5313bc24c84d91e211e7e415879e9f4f18a47d247d39e62205a23fc8370fa611fa7d2c6990d3614e27d1c66d0d4d3e8627b84a90a111ec63d987b08f9f20343e74e259c4a12ec0c34f9f8d9e1c4a7cec07902c53e6e33a86a69f33126426d85049f2f1c1c79985049f2b12747c9c5850d51140624b84490a01)) (q (ReplayFast.packedGroup 6 0x47748f05165a2ca1f7a2c1c583016947c61718ae2a3df13642814e8f8b5e129474751ed894205828f1c4a309c647843328e1b23c547ae33291e98aae1a228efc46123be11928f3ce2b0df9479615886690cce1c4a8f1c6890aba118a8f0c46508c204dc8efc04d0291477626284c7062117760d785dc8fa71a9c3e98704a3b7402487351d98c4a1c5c38a84850d36131423184650aba3d9a2eec5dd01d1475e05c84410239475671791d5035a203426883a10841475624781550842474e1f18024a3231094211848f09a206b28afc4a51ddd42ce25283cea03714942d945dd867603cc8c881a90bba121c2639019808a012423140e9a37a03a27d3d0090df93c1636790192035396e18890b306151f562a7823681d303a4392d1bd035606a40aa8e5a8bbb46f48c880f302aa06a40948177010a0092277cfa50e2d01fe042807f004912d6023915e87af3d9c1cbc71300af3e9c38a402b80563c8c3e484d909de177c221805707e20ddc3da8f050a31015e25a83d507ae11fc3ea8057072d114624d8504874f184c28c40b5887a136424d84ef1c3e058401583a700e60eb423f84b508a20fcc1f885dd0faa1c9405a4f178db63c5a8e8c58f239f1e9c3ba51cd835e46428e5c1af066e0d8a8e4c4cf0805471e0bc81a8a38b121c24783cca3871f847c05175811245d28e0c35b1a1146fe1ae8db2a37b05d40a981a6a37743ec1ba504582ea41128dcc1531efd46de0a79146a36b092413851b389da180c37e47f78e621fda8d8c7df01dd3f1e0a284db1f8d46be0ba84d49f8f3f1c7df51ad87aa10628d5c4a121253bae3368eeaa35317e437e51a784920c2a8d2c4cf0e29468e0bd82b2a343053c526519f8cd20aca8cec63b0e0941660aa9058a33703cc0d4519989ca143a8cbc33506c546560a7899ca3271a344f85191867603cc0d550ada15a142c7b4c485090e3da2856c4c7098a0cfc856918f867e1c4a8c6c1451945462e31286528a2312a42885151862e45428c4c169201d46162ef9184a30f02e426f8186a30b1b2c37451838a5a18228c0c3e509a945fe19e8716a2fb19d4809517b89b21c8a8bcce091b6e0b046a451778ee21ce28bac5af07951c8e33a8722a2e704cc0ab5171809645be2af81e8a2db17e41364e37829e38dc807516b896214128b4c56f0ada124a8b3c633051945963e483f4a25315448945163838e075a8b0cded1b660b046a1515f8ab6099c0f4515d8d4e456e7818502a2b31a345ad515789421f647b886a908fa05828aac14f14c5454e04e823ea2a30cd48a7c24906213a2e124826a849f093c29c47239f6e3eca0a3ce8b0f1902d60a380b50e4545360b784e1030d452e227902e9ef7136c7bd5149902a0d42890c4db22421fe28a3c1451035451639485e2a287178c73cce79048545063068652a27f1d743d0513d80ee057289dc4ed0bee100a89cc1031c9944de25685ab078d44d61be85f3080544ce14b8d8ca263051416d881aa25f0dd4003c7bf000d44b602380d2a257029c01251298a9e1be2893c103084d1fbe3f78071000d3abe2e68eaea24b3fdc891ce5301dd44863ef8f091ef5447e3138658a23b0dc426a50bb8cea42ea88dc6250e2d44663d38006a22f0c9c1b051158672189471f51138cda3e22888c33d0c621c5a887c56b1ecd3fbe38987171fde1b0436c86d70ad6154429c510d9ece1c42885c171065e1b3479c5109808e07a2883c68d0d4d16a62ce85a90a71441619e8712a2073a041ba50c381be430c20c51018b621b0287fc0df031d42de0b890b6a1fb083c6c250fb8f7e1dd287cc5ad0d7543de2ac838ca1eb05a40c850f38746124a878c5511c5a43be2938688a1db0c9c71450eb9ca61412874cf570a09439e3318688a1cb027c06950e38db61c62870c399083d437e3ef90539e123c8c82950dd90623d5c81750198be2406286dc3d50f8143662fb865aa1af0e447cc50d5835a434e07c80ff004943461ee905ea19f0ea41d68c4080db07cc03650cd8d9e432e34a8710a193169c29c50c78f9e1f8a862c42b1f31430e25d818ea1830a5c6cb50bf8b8e182285ec48d084d423605c908ca1770b6c3534e8f86f63a3a85cc4cf0dfd42de197900ea16b01241c650b38cd2386a858ce55047542be23e8e1ea15b12440d350798f8a0eca1dbc49f0cda11a41b983b720f20eca855c4cf081542a6058840aa14f0fd43e5875a9e8f1b3c7a350a58b62169c1c650a380b60232850c6c7211f1a34847509f811a427600a8148a1370d1c84cc6db0e25425e3e78766a12b402426a509385b60584848c47d0d4d423e3088704a11b137c78487c9030612ec1f945eb808a034a1efc5eb07be100a845c4b90e09422625e84f2a10f0944188482589462092414c4a105b620a2842c5c10a7a163c2f187db0fe5420e36390818d1a1c1283fc179035941f601f808ca0f7006c0a4507988f61a840b15077894e3df4341813f08c2057c1b9907588f60eca839c6cd20e31a34279500b8cda402a20ece59083a0f92837c39908413f567ea90090df541b63468f96a0d70e4420b4e778b0a39da834c3df09a9419e04485af026204bc1e58049013e0362832c4ab0a11418e07b8422a0c3053c0b4818ea0bf189c211505d89b614140b487dd1ce6063a82dc7df0a0541660a98024a0af1a3482ac6c709e5414e7f186e6a0a3) (ReplayFast.packedGroup 6 0x487e7678242a43b0b146a0521b997a022a05ec03506ea3a0405e5219805a38628e8c56523a1485e04d9212a3a3150c8e8921580663862909c5c5053e466e0a382429b5301642b38d37853e3a4c0f847bf8a26145c2f1473380fa1efc3994d2f8136090a65ec33b197933161c88431082d32f60d7919a995732ac6628d37057e36a2015c03d024200aa5d9cbb3175e10c45e14cab995632f41628d2e99570ae415d8caa9757110c5d55211885a10cc5d64bab886e11245d54bb3885610f45d9520f8b8e1812906cca319d20b14682520b99ae35241628dcea413129c275868308c1187e30f839f083d17ce27483dd0be6481e1c2840281f703ec72b509589da4252902c4970862140a8f7c49723dd480e24b8506a3b310dc30891d70e0a11b423c8503218e10528ebc83b107a1f3c7ab841508d6140a800c4db1e6e14126e5c0430aa60f0c1c64d7f9b9a35fc3228dca9feb17342ad825b0c113e7e12c804701b139b642f858510ad309612d91a08fa71a343e9488d90161f8a0c5c88d1cda3e7c01186990566062c8008db2911b22340e781cb001e00748008c25039e40040e581cd06c609ac091828898570e942d94c2584da09ac30180d4984715642ae86f88417082c1088207043a308a105c20b042e0804615420b84163092736c4eb1fe90ade09b82b68c531b3c38a86291f3e3e943678f9f090a39b28aec499088645727e3c6511dd123b6485858511d9240e2ad81e491fb240c47e88ef088623a247ec449087a23f2481c90711da10cc4814883910623147e388c8831713ac0c54abf957e271a65cc2f11ae1062e80086cf0e2a1bf42e3818b039e32e47cf418ba0023e7c36787150dfa171c65c90010d9e1bf4446860320023e7c24286cf0e2a1bf42e38e6d031622340e5801d23ae035413551d7854e40041858f9f0d9e1c5437e85c7090a39b48eb84fb2406180c1b181af1972073400e817f23b20a22901c6cf0e2a400437e85c71f3e223465c52018abe078a7fad0011f3e121436787150dfa39b47fa51ff800e0ba28fec2f11add32e624286cf09d639b465c45eb9c3a17aa808cd7d1b0a0af415d82b91b4a32dc8b88d289cdb13ac3438e6d08c1400618e86cf0e2a3e7c447888d202132e6800801f197147ee3ab8502a0b73c2482d51f9863a2ac28fbc2f119dd47d668291f1857233a28adcd6f0572348a857d15b0d514046314900189d61b3c7d2868723e21bda105c20b1a353f1e24c8587200214126d5c4db22463efa698c49b1f8d34ae26d8145202132e6242818b23ae3e9400c90ae994b32e46958d3105923292695c2c7058a32fa65ccdab19720b2c69551f1890a477c230855923ad476620e84d4a3af00840118fa4a343156c0f1418b801e00447d24181830212cc0c550af829200941b684629f4712642824f7f89d617c434386f69e4b106425785029d1f04fc8af4007800e274205ac4d70a05001e05a8007129d00ae04f80d4800f209456f80ef0fbe1f2478484db1f4600ac17182cf15c6293474791a115b602e479284db01de1f7c3f08893112e468456d8007027e1fa43a487d9215e131c2758ae51efe2b6403c91d71c3e03740a581a49eff03bc3f08f710fb2126c25284670cda1aac35390130afe11f456a81631efe01bc8e2400781723c24003908ca34303bc3f08f710f8a1f6426d849b23413e8e015882515be0b8c167835b15c629340d7894f13a23e8c747c44f088a112c21c8ae115b62b647478adc9f4703bc3f08f710f8a1f6426d849b1f462b6c8d0c4e9234242bc09f91ed02ba11f403c86a715b219b47ad51a189360dcc1bd8ad900f241d470f50af8936118c23484a50cda2b643538079215d3e8e07787e90e921f843ec87df1e12136c44b8893093602e47128373000e04fc7d1866d0d4e1a2c3468ae721321c4c3678ad5229a2b92003cf7123da060c8ab815d029a05440b6854100ea01e40034fa388d2119c2638487094a06b456c80dd00f2475a712c0b901de1f7c3e48f0909b638927acc0a301a93c961b98e24800f001c1bb4f0583ea397a777c04b08d11776025804f08c51606291800f0a6a05243448464816b02d40158899112a293419f85dc816b209456f849b00560b8c1678ae31126225c44c8895149a274457381af01de1a343ee87df0fc23cc43e487d91ee21a9c354866d0a7e4734243814b103604fc7ae846708ca2b6c2758ae50d8e3e5c3378705064e159407480b507062b621d3c6230cb1015e37e8f050df500ae8f8818d104a2b7c16781f923423d6456c802b1dde2b6a015cad9094a06348d088971126126416784d700ae2b9428287dd0fbe1f8479887d91ee247b40b1806f23ea1604573868d0d8e1a9c35487050ce619bc2bf85650056163c79287f1074e2b722c0c13f09ae126428287e10fb21f7c79187dd15b2129444a8899112e224c7d18ad50db638fc389868b0d321a9c354866d0ce619bc23383810c322b842c0802a9f47225444c91d9230a2b8202bc4d7094a0b3c2758fd11f462b9c19e86cf112a226402b8f9e9f471264346910b0a0a2b543f08f890fb23e8a7acc9d1104a2b7c0c691a123e2126416784db02d203bc3ee87df0fc239cc7848f71031e058c06e806f00f2253c7ac812aa3eb0c9c7f689d0a0730c9c7f64eef894a3bbc09f881b13a13e4e24c844920723e4a8f9c2490616))) (q (q (ReplayFast.packedGroup 6 0x3740a7818e9eeb13747ba5317a66e4cf426e86751e3e4c5c24c85051f521f7c25e8f230dca4d044f85343849233ba9a0c4990a0a1f7c784818707da344298bd33d262e4cdc73a931ca67f33e4610820f19d14cde99e867505aa137499f84990a0a1f843ec93370d4d4cfe99e82d51cea4cfc4f45329849209ba98bc67505aa4c5c9948350a67f05a40a784a11f914ca63d6846f26514cf6572933d13de44860a29120a67b39d45ac50a78172429c8c3533b9e9e49ca99cc32915a94cde3458750a66b0b540b88329266a11bc7805335865205c416a85fd1e024ca43d653338e421ce2998c2d51f594cbe3ec932d8b0e1a922ebc5d707c9393e2178e4ea657397c26a5057865a415a994c7d921214c9e21784169da3128c768532585b62b5a79dc4411e754c8e1738d048e6f1cdc396530589421a341969304a5574aac40c46558c4e1952990c66d198d4c7e2a785b2a63b0cb45ad531b885a3e6202bc6cf00ad4c6619391a6a62f137495652a59ce63cc4952531581120f3a3e0c3d50f9a1f042388f988a6b148c29a8688a627011c96850ef8a3643ba988c2df1dfd4c3e29085330d114c362bc81f6a5df146c977469d8a5214cc34e929ea2cf07348b3530b8a4214a42d953099e621c2a3a3c747023d4c1e02581e6a60b1a9c40b8e731e624224807530380964b62980c4a31da241348b951838a3e460a97fc5cd04a94bf60e581cf04d54bee58f832f16b54be607881f30519375697b855909aa1b7c3024dcd826e0c3a6c1cd831baa19046e652f78ab2172c30252f58ab6079a979c5cd0c094bc62a785b325df149430252ed81be105a975d2dd23d14ba64b5832f12b94b9e02d808a8dc71b1c37152e5829e43fa971cd851bb218fc6e946e38dc6415a970c48109a94b7e2ab855908d14b7628f852d0c09424e33a9092a5b710ac05a52d98ab607a296bc2491cb54b5607b8e64a5a703dc09652d18abe079a967c2cf06c12db603c8b6ca59b1b3c37e52cb8d1a4aba964c24905154b1e6ed835d1a3104060808024a58b2c6c03c895ca587394430e528fa51e446a960c61b05214afe2f48538a57b0cf488d52bb864e062a95cc42b172d424e24c85050fc21f647b8909281db0e6407652b78abe1a2295ac079076d4ace21e89829ee70b6c57044519fd63dcc22852b19e421a92957c14f1f8949361948b269ba349346e88a6ca55b0d4478087ab097a4aae7918fb09e570cb479592a79ce63cc49534f2b85be3caa954c5df0dc94a9e19692a5a0e212f480752a389420b7c35452a18b2e168c7b351678a56073c2989166a53f0dbc249529ba53610ac508529d818e0334012529b885210f451352659a7a36149328dd2a53337246eb83ef18c937461948dd0a52f016c01e808e931f111c221842d131d1aae428884f00491a96352846d0d554a56435886f0049471e1a091c69e8f12147a34f1f8d1a0cb478f529381ee41ba948c69905654a3619589f09ba30cac5334da9840e36a26bfcdd11afd461626e9184883b130c20e4bb397562eca908c4372421487601f808a9f8f083c90c4f9f859248721f1c56b1f8d03ee1f180fa83af028c7cf41c38386075a3bdc0350ef545ce2519172a15b06cc8564fd189ce419279cc4a51fa11e86363832d1e711da617987a10f3e1da441c928ca3a7109421183a123a54a3e34d86991ece186438a515d88620e4420a441d81521072030c06107760e8a6ffc3d5198937f619e818a8dc720e479186e2998f128c2718460995b37f46c8863b1bfd30d66528cc7057232b2616c4d30df923b626b915c8fd723b4483420b841630d43f58d1f041e30b2946c17125170cbc944c4f3250f11f40c85285863a0d9a941c0771c3d4a06008801f22760362183c30709a949fe36a86fca4fb0b8c0f3527b8daa135247dd137227623ae47d842b087a23aa47dc8fb086223a289dc36d06e244ea93cc36d06e213b42fb840a986b082c61a8d2703fe355a89bc36d06de44da93bc4a708c549d67c08e531f7d49ce16f91ec81db03b41f18420a2e7138c23150c9a2e604cc00481489fdf166c86445cf8ad6173c29c46eb89561a547f746e58dca12c437552719ffe2b0a937c4f709fa06e269bc4b1097a3de2448c32f1571186e310861b0a71219e1418238909b21344338fed11210f4602c8d36838b07141e8526d801e03620dfc1bf17d549ae26b910aa4d3048c1464903808e240a933c555008e07920f6c1ed0f0949961088a8ea4c705c4807525b8aaa08bc02081e497e708a492d4bef8e621dca5f6c2890aee18ca5efc57703ed2f76907828e97b72f7c5ed8bed04262f725edc219041a2f6a5efcbf317de083c5ef52618ae207da92fc05f00b60a3292eca57166e0cbc58c471d8a8e1c7292dc57124b3017c0fb52578b86090a92ac5c10bc5494e0a382a0a4a3041c0dc524f83a207cc15b853300494936196832b14a9492e8bb80baa4931cec05d5247853a1e3c0f6c72103d93ff627086cb1ff9491602a9230a4871e3414f5241813a090a91fc05503e148f62e28242a477041c14f52398c7e15942c75237820e035291ac05903e148ce2b584f909f6171c3288632a46315a40f8522f8b8a488a916c5ef0a7140c602c9030830705a426d8182a4572a94551842b154148a603e92278e5e1e3a912c7a70efd488e04e919ba3360a6a910c03303a9) (ReplayFast.packedGroup 6 0x4ed69da8d9d0c7a365a9dac6410c7e38029d9c6650561416e26e80b920b645327dcc4eb1efe3ee437b53b18872425a1dac46f08f60ed20acc49f08f605641da45d58baa09529d7cdb11a820ae46e14be797ce1352792c7cd1e623c929afc755104e3fdc81b813f26bd34e693b86889a4b084490a4d03813202fa67bc05f04420242673cd251a72081c68e4cdf99be338c10d8ce6994f329c1618d3a99e333c4108820d1a0533c667b821519e14eae1a582df1c4d4e1e0a284f4a50f0c6c8da480f862e0d7a404c809101e1f347ab902f0a0e12bc2358414a1b713c426b90daa3ff13ac36786f699bb33746ed82c51aa1422e09a81488e4f112c9c34471a3fe0b9a209c47108261c9a792c41b083211e484547d18a9e16e23b3c4391e4a1f749d587d0832710e494387670fba064a9d6c3ad06e9018e03180670926129c1735379820e4e6c5c2844d173d4bde27586831f113f3614c8fcd229545ee24c917aa49b136c28250c3827e16960ad83b6832b16942cc8f66832706540c9846f26f13c963e68e7321851d9e3b38f250f9e11ac20d47d1a05e141c25787d0a12f13648175049a0921f7484b48378d0a129c41b4eff85a63bfa6e8d24d1ba11076268841c9fb30cf47ec43f787ee4bda94bc121252d41de2759076a06b127481a47a189b21e82927c137249d09160e38244a57b1a5495e50bda17a1c5a961c4d925864d1a976c4d927294a2e0b88f311ce61b34945470b865a1844385516b868640a284bc0df087245ac28384b3095e11ac0c9909725d91f4623787d0a75712cc81747d181be1f4420c5287887241228b5c439205e41243ee439b8b320e6c1e3448d895a16ac35c86bb091a0b9240ac34321c51c2e7398f310e121c2c25e928688ef0cb43d487af102a3cc47ab916b08ed4ea613892f504d54e9e36a8310a7470dc41b6840a99071b1c3744c499892045464153858c624e62128c251015d4dde9c29377170d4e162249384a54b129c7ae445189361142824c7cd1ce6037c0ca819308f6412279ac49b268d34de2278f350a0d205e24c88168d9334dc0a784990d1a4a9436445a18b424e8a9d2c4d91f654e8e2ca8538a7430f84057539f889e141a984d3090fb94e763b89214a7374e6c4b9844f170d4e6e225844912f53bee26c8efaa73303dc211c3dd08454e5e30186fea173101c204845f21714e5672886e8a727113c21c8b4e9f370b547cd53918b5e0f1a2f9c4f907ba187c2f94fbb89f23eea86bc38708c53f868af8f5b027e3baa080c4990b0a435c22487e11fc240d207ec0fd02014e3e3db87f2a187037c8614e7780f239da861d0c308f6106a77cc0b11df14e36318938b87ba43829c4c343072d4e1e03c811e8be717cc99553798966140a792c7671ce61f3c3ee8f24a40b16bc73f5079886241e4902537788924dda41cd37910714e1621b8b82873f0e7c249538388864ae2843cebb210e00929c0c61114054dfe05881308043003c0108148a55b39d49565375a3c23d8a956d375255a2cbc0a79131255a2b5a9bec08926a10f7e27680891eb60dec33f83cb0b3a0f7c2d4537b88ca11a42528e86872b0e5481f53798f3e0bd29bbc431172d4dd695689e085c30b8454a537399d207ec6755365a6ca0d429b8c31b234d435e2248506902f205c86b88209d273a4c0f5536f88c64134232536d8722480c3ee87cd218943a687487ae906b1a3441a536b89da03443019056a6d30924144536786363a2a7d5cfab08c9435e7988f5721ad4d963d58f091fc54d8e88589f0a49b0cb4926488d911a193a9b0cf370a0d3c060b48f00a6bf19b47685245840a4912956c2df25594d760e881cf06154d6e2fd8272a6b30a3c9abc06503ed4d362ac855708c14d2e09f8f7a8fa31f443b5818ea687177c59553379fee3d367a68fea891b123424293158b5e4c5299acfb50dd14c5e891914c9c73053c71c818e9daf019c76b4f7989b23de2982c5851671114626c8450a54f00b40ec50d7a2d641c2408c5191021415e1ee84089fc304fc8ab4f459c3a0f9271ad01901a91eb67a281908d4b10a486b45fd8bfa1a9457246e589320cb4346814f254e34dc364c7dd269638d2352c5fd0d4a39d482b883d1eae2b7c353c499268d1a9635385fd1cea2c2c26c933713b917f673a86c9065a1a949a6832d1a160b547d6868d16f228cc0b485fd1a124c1479687ab05f212c47848fe119f91b263538b670d4b19d4353834b1cea4c5c16a8d09266a0c8419287ad09324d1c7d487df0fc21fa43648f230fb21ec437286a506aa14f432285e30ff6103412093428f5b4c743d653558d4a3c84372534587ba3be437246a7a68a1a9c572535385be38da9a8c0d102611a9e9a286a726222b52353c6a70686342a353c6db268a4c5c19386a70cda2b6c44c889509d21d442428461070a0e5a353ce75268a2b7c24c93470ea21f8434587d905be1a9a9a7c22b1d4516060108580a0f341e43f0534d9fb627ba9a5c4b30a094d263628fa8a68f1364282534585aa0d2c956c69f26451eb633a82d506a21eb43ec9091255a12cc780509188de4242380c2ab0e02090a99ec34b26794d061948b249db7118c76d8464a62f0d2c98b933d8642342299bc16915be1e845735317a66e4c5c4e85337a62e4cf426e81691cea2b7c24c85050fba1f7c7398f09030e02c405c894f025a)) (q (ReplayFast.packedGroup 6 0xf6c530866d0d42409c5a246a193d602e426f8169029e331c7688373027e42347de87630eb63bc40c787cb169e03741f983d31c850e8620d89eb07b629840b4814f0cda25941d08b4509be02e43508cc71da20dcc09f908d1f7a1d8c3e1875b1de2063c3e58b4f01ba0fcc79d83d31c811a864b289eb07422d1405c84df08360f6c530816916aa1d5c7c043a192ca0f6c530841b029e19b44f58f5b1676127c1d0815f027e3b448dc8b550f8a470a1d0c96507b6298420d866d1eb627ac0b4814f0e9a3dc473987e121fe063c7c08b4f01ba2d547258ed1074241f4620441b92ca19b420d853f904a2d52038c11d100e01d403c807102d605b489743db8d420374783810307b5106e2258445284d0f6e5aa849b0cda27ac4b288c3117e2d3c9c98f810fba1f843f487cd0f8a3dc43a49283027e4ad45a28f5b09d22cec03c8cc507223fcc393811d02ba057c1db83db0836086c29f85650b1a02dc0a6815122314ad64f58f810fd21d243ef87c90fba1f3405c83d51c9e4c9c6ff811d06e60e3c59d806f094a0f22941c9eb27263e043f08f710f8a1f7c3e487dd0f9a2d3c24d866d23722d147278dff06e62cec2528466a37319b47ad84e9254a2cec5ae8079076d3c1e3368cc71da204fc1b986a113d6259478381811de2040c5a74f078cda3b4409f84e3094627ac4b280b9168a3d6c59d80791e0e1d647b8815d0a162b840d990b985a62cc2783c66d12ca27ac05c8b451eb62cec768813f09461a8485c8b2102de3fdc0c28b5f095e3c1c5989283256a0b7c5ae4f0783663c1a85cc9650cda27ac6638ed1009a04fc27186a109fa2304462817921722d7c2708185097650a459881b32372434aa14c9650cda3b444f580b9168a3d6c59d813f0d424ad4a10c2d315c14ad64b2807901ba05743a687cd02062d3c21a906a8d43209435050b98daa27ac05880b9158a2d1418d83fd21714a0e4f58ed1027e3fdc7e88b5e9e770e3c1cc8b3b093e3cea778c75b0f961d643e289eb1c9e2d147ad8b3b093e01e421a8ef09c9f137c05c8e4ea0ef1a5484d46a196aa2594a1089eb09b6126c28187e11ee21f143ef8f090cda4a0c59092b528522d147ad8b3b00f20edc5ae92a520ee04fc7fb8b5e876f0edc09f815d02be1a840ac542993d6136c24d85030fbe3c240b79186a56b126c4f584eb09d22d7c82d8b44a5072d544f592b516620cdc83f814b25062d748988ae0a84f2d147ad8b3aa84b13ac26a528396aa052c4b2942113d6136c33692831fad4ad65aa8965284227ac26d849b0a061f847b887c50fbe3c241a581c1256a471c59052b58cda27ac0b78f51230e04fc5a28f5b254a13a459d92b516b91e860b487a0a8471d547848f310fbe13cc2368504a84350842258b3a9f6b505c59041899f6a0622a10c445272639345a2541f86160c44a0ec17b1d993be677c86e8a83718c438a54199cb23fba2e8c5d107c9505e07991c6a82705c47bc5283859e4a0ca09541582d2403c7f592cf864e4b3aa09cb3105c62a62a08c55f260d4eb62a093aca81f05e436d834506214f462b485c527a11fb6750840d03de145c3f6522583e248942c6540d8a9e1812a05c37b281610142e382690c0d502e274837b0805109e1a381030e32133c2698427091e06b2a04d0d304f646f2803d0070a093cde79b80eea43f170c9ff809b243d501e7448242a80b07440e783149e8b3d1426a52a78a964a9aa01c1cd039e0a321dcc56d22d20ee425385baa02b05dc0d24d35a02a330a696cd35057a0b1c6964d359a6a0b046d35015a02a370aa00c33903154ffe2a49214a7fb1f347988f9908f21c12728c49b1f2d02d672880b48ed31b340b8832f0ed144960a29124a7f713849c353f5863a0d82718c6cb1c6143a60bc93f4a0db12648364811a1d20d4a33cc2d3102219e29fcc66d1e214fde8348538a7eb0d0472350898206108a787cf0f0dae432a3b0c23d04dd11de3d484770ec23cc42369088a7e71bec35d86bd0ada40229f8c68d05be3cb29b0c2d309364d829f7c2df1f594fb636a831b0df941e624b839120f14fae2a786baa7d310ac05a90db0fb94f9e0d38f4303594f9634a8716a7c74b7c234846507fe129485a52418b8649029f0c3e907560dd23ddc5bb0aa240b42da84a522d1197632e83770f7619e29efc48700d14f7604d85c3048d4f6e2b88068a7b317ec203406980d607dc0348492a79f0f0c9e753d78c76345a6d8c56903f60f426a0c25b24b50b0e6d88ca91a820b0c6964db19b6232ec1608ccc9b630b2c15f8db0a7ab33e463c810b18a14f4e31d925499ab18e492a4bef806e00ec66a465f8cbe0aaa0ecc54b059600dc0ec4789805e2fbc03e477f8efe1e249e8c1f1000a090a886c6231f4a44329e7c5530b713e7624f8f9ca79b0cfc0c551f782ea0692685cd0b23ee33f2660ccc1058a0afc6d64cc199920ae466041ff83fe083c6ac53cb99460afc67e53c99a86333c15f8db2875b30fc1d68de0a78f15443568688930719241d78982a32f0c5c8cb53c59d3e09aa9e1c13502fd203e19a880ea783184479253bf9bfa27c25f7cbef03852f2626f84e1179142be24c90aea77b3c243ef902ea2cb126482e4cf187aa10ac2ef9165205d337e6788cdea5eb4bd413881e09e07394c7fb46a3893216142808f030d454eee02093b98aaa079a9dbc33b06c9) (ReplayFast.packedGroup 6 0xbbc008802302920c8423184c51a12067c389520186da0044011814922e53d3e0b48f4f1fd534ee0dd85fc986b329461a82bb057e34ea8e5c22f2775470e2658492a01b125c8064c2d898e30b28dcc4db24e946a625082db1c953d367a68180a34b13ac23051838bea4afa8abc73b0e8a02fc00080e2a25f0b1c953512389561ae286fc0ef028a437a88ec27b06c141c611592d09f47170c6974f338d9a41c47998fa29e2b3c5488cc36d24113c562538f14a21f073c0e680f306760a2287dc20d1ab13e5618c91ca904304540c0481f828a0c3a2dec10321a10ed603c8585089a3e5440f88210b7a1d4c1da4d8183fa3602780c2d31e013bf63668efca1db05147bd50bd8bb242a2813d0271c4142e605c8e211ca6060284fc42d0bbe1b1c641861127fa209a77ecefd0e11424e0d8850c9f0b127c7c2503f8bba45ba77bc02300220524980419182d23dec77b8190a04f394c8c34ff38cca386a720c4eb24121a0c7be86bb1de60db42a9804d0042122434b8693211614e48048e409fbb1b4475b91829fab06bc1b24fd1807e427a7e5c32f270d3ef601793ac9f6b00640118157253d3e7625386c09ab71a5425681950d8135566ad82111aa93e0634a93e5221e1c4a79dd1cd029634c22f9c4e90be53c56904868309d6308c7ea4f07803e008c0bf911c9df3149c2dc4ef186b6062a777d1a124021be2725c169029e3f2271bc1691c6d1d1e03c87471f39015e27580569c833a5c37b4cc586b639d2303c54f0ca2181a5b0c2f9056107be02c81ef01c61d143be4b5f8aa642d25aec05d01152d562b3805924492d3e36a86f6968b159c9124b3b808643da598cecd06292c8648f867512652b861d2808c8f67455c3d943b5876a3e72562c2d3228d2a66253846494c30cac80049eb8a9a0ddc3f7d0fb038501d603a87ee92cb013c77748c1863a46a21edd05909250586276860327d905460dd92ac80e727ac1ed815102c22d540398b31100f06d473a407382c22d540a8807314c21d960d88e7480e701cc3b28b611182231440383270c51201e4f5816902c22d5403984e71f422cec24f94211c6d1d964f5816116aa01cc4038a61029e05a419681910eca3dc49398fd116b9201e039816116aa05440d88f1516ba0b7c7d68fb482c327ac27f880716622594590816116c23fc4530817915c20b4c8a38f5302961d5e19393e682c3201c4b28b210eae1f847b887df1e122cc424d89eb09b613fc57082d31fd605840c28a610296059c1a293e692cb27ac26d88c3a2463d42403c9eb224627ac4038b21117f136c7a8480782a2201c53081af282d201e4f580730632053c7f692cf1035175e98480ee80e701cc2718b5f02a227ac2eb81b503622cc4530814f02d23e8459d849f15c21f0e1698fc88baf01cc2718e670bad1ed607980e92032395409445d796ba01cc5af8e75094227ac0a881b503622cc453082df029e05a47e48ae080e72d7c5aa85d700e51d6e0d7835e8baf131c4f5849b268e1f7c784815115c205148928f7b164229841a080f3035a06a40a581af2172451a039cb5513d62d7c0398b5d06262b821d0ce8721ee09ca189c4e1028a424a039c9eb16aa2d7c24d93470fbe3c8c78484a700e62c847fb900b206d01ce4f58b5516be126c9a387df1e1201cc5308169100a2b82039c4a713d62d545af849b268e1f7c791807309c2054427e817906820c4c26a86c50dce19b4232846101e6013471781488627129c267817913d6126c9a387df1e463c245a284e102a22b840a281811fc61b9c3748ac50cda0fb48f0846508c201340a4801b02660c4c2eb80f5035a0c9c19b83a086270c4c18a8317064e0e869b08b3080e72d5424d89eb16be138446188bf07420f4c1ee8b4f15c205143ab87dd0fbe1f843e68f091e461f1440281811fc605ac0b68fc116ba129c37386e90cda19dc3388f5b08c22cec1b984310722457483c83b10b8201cc0148565207d1d5e07789ea8e37448c7bd46a180de04aa29fc4d327cd0e861d08b5e88371ae435e83b39fde0b921d0c9eb15c205145aa849b09c24d1c3ef8f091e4606047f18ef882a327ac0a888211eae0eca0a8c15115c1057616f909124e505460a889eb12ca051420d81810172045c5a2815d1ee21f841d9415d93d605140a883a112ca46ac0ae8b5d05ae2a644128b5508964e4c59d8399095a16c41e3c37b078d106e4f58f090fbe0ece077853e869f0514169834f03021d647848f710f56057408d8354869f046408b830f86aa3f740ae4159a34a42f20a8c82500e30e844f58965118622fc5aa84db1f021f7c7848f2308362d14350834f15c2051493a8b2102f20cdc0388b3b1eb6457c7f18ac5062e05343738b5e829b19fc36a8e1b061d01c67c087e90e921f847b887c5093601e40af815d029611ec0a6815102b241fc1d9854101ba01c405b80b30e361ed41bc434f8d422d544b28b3103822b844f58f810fd21ec43f08f710fbe3c2424d84db028a49d40c08b2105a605840ae8115029643b41a746a188362d144f58b551f021f847b887dd1ce6126c4b28a61029e05a487f818f169e03747268b3b00f20f6c0af441b93d62d547c087df12ca02e4784818113d60f6e0a28ae0874327ac4b283db14c2053c0b4841b07421a845aa84db1f021f743ef8e731e123f2c0c746a192ca0e8403c8b3b0836)))) (q (q (q (ReplayFast.packedGroup 6 0xd0c36d85330046034a30acfed1ef2218a28cc0d10c064a1a23acf870fbd0bce36d834502f214cc011824901a70acc18a408b91ea49cc45c82ef05e64a9c24c84db011610dc28187dd0fbe3cc4784847501a63efc27584811155034e45c92a70116136c24c84370a061f7c79180d30a32461430a451989b6126421b85030fbe3c247df88a881a7136c24c84370a061f7c784816f01a6061427484db093210dc28187e10f8a3a3c47b8585201a056c08040d389d205bc36580d2890313ec28c44758d9a423a045c08b00e5034e07780d30fbd118e09f866d0fd5034e270836d06e23c247918187217a1ba2045c08b05e622e424c927308c611d489d80d303160c9c24092631ce61f7496d88b681a7235489d88b70d9a05bc24c93e917d206bc069447581de1f7c26d876b08ea18523b5cf0902de0db41b88187016213a4202461589b61f7c7848fbf114111d626d87df1e123efc1b6849911523c8c78484db02de1b2c8a693e90dd20fbc5ff4463908e49cc17988b908c611d2240c0110046007c00c93cd252911d626d84990872140c3ef8f090fba39cc177836d24ea1dac23a88cd2026416c7fb866d027e119c2348485098a13a4480918f10e911d627584a9090211d49e688aa88eb11d443f4519a79a11d2231c8b90d1a49cc26d84990872140c3ee8f310d9a1c1430a86130c6a118c46684db0932140c3ef8f231e120db41b4901320b63fdc339866f0cda1ba409f85e308d21fec27488430a31118e45c84391146004400c808d08c512a6275836d00222172231c8fb1881034e0088023003e00647ff9294811722f417988070116034c77b42f391ea0bcc25292a724e605bc3fc84db0fbe3c240c2813f06da118c23384eb0cda404c466408b86da00441b780190952245404548a3802212941b684eb10bb22fc23147eb89c23fdc239c75f10661872179c2f3117211cc90088a50fd6242c21b886109b649d445347eb85e622cc239920110ba13ac98582ef06da228c3f588fd09f61b3c78388ef1e8e118a477c011117f008c0a448a39172229424c84370a0e22e445284370fbe3c24451813f09d60b7c08088bf10ad228e3f084eb06da11a433682df206a1f847b887d909d6057442b81451145229647789070862217c26d9275114923f62978529120e22e448786330c22383a47ac2f3119121769008473116601cc17988b906da0dc442e890b11ea245c21b91ef0d9613643ef8f23230a1ba447f85d909d2100a42ec2f310ba23f42748bf50d96329c45148fd82de0bcc98588b911fa300470087eb0b0a23dc47486cb12312176179930b10b9329e9858675261e38447d487ea97eb0b7c486810111ed228e16f88a30202227a42ec8b910ba215c73684311c01160e16f8dc488e7209423944758d9e3c1a069c36d00220dc400f80d288e722d445982f3117222f424b8ca724e605bc67d88d5092e4b6c21884d70fba1f7c784816f1192061c3f08f710f8a3c8c3e4839106da0da44208f3b064e40ac46686cb20263f04337867312321ba423a847307de2fd41d8834d0b053cee24b82df200133ee96d87dd1e621b3419584f308e64fa2653c8b7117222f4218849724e605bc26d85070fbe3c247918187016249e446684db0d961ba42ec84e927450f2606893d88117022c1e44ca58362466261ac4ff0375034e272840301a6101248ac36d06de12a49c840d38bf6034a47dc079116923e625682e32201239e90488cc90cb18446f542f39172480417988650022008c4618149117a10e481787df1e460db494f861c90cb480445e88b924020bcc21c91191152230c93a88628ed705c497242f3a40222e43b588c305e6243c43288e724ea22aa473c431086e23e489b891485e70bcc42ac0110046052442a489d867e3f5242ac69509f60db42538463098a463c7da4849986a329415e82c1194d0bce179920111c222e442a88c31092237c25680ef0fbe3c24791889d2232239a44ec36d1fee40dc09f866d08cd2126218927511391dae179876b116520fe3ee92da8ed74a9c3b580110046007c00c884719f60044011801f00324a540088023003e00647ea82cf0d563cec44c476ba40222f4197817109363de48078e730ed61f7441f88b90e02141c47d8848a56b0cf41b04d2d9a5a4eba67dc33b2529244e1628cfa9187244c42e84e111854a9e90088bc92271364489522589a61bda86dc66d206d425e36584e1229a3fdc3748031013602fc71ece8924ad29860088023003e006494a49198856436c3ee90969227136c96748fb917210c447d913711ed21261b6920912250bce42482f290ef12ac71e47018d9a184438442f3a4e621dc0b787010d9a4804461849b14c203bc26d82d30fbe3c247a8818702820bca380c36d24122462179c7dd1e621e740b7832b05e60bd438484f301361714347870091870db49804877a4020044011801f00321aac1b684e1118622f446a813f06564a7c7934849a44a4ad4424911910fa4a9c3ef80ef240221da953c36d1e123c8c95352b586da0ca495a92bf259e3fb4980d20912194b3e1b6920910c54afe34a84fb09563ed295ad20102e20ca47bc8f4b0ec63c8c784836d10ba4a9e7fb9037027e4a7e336874aa5071a547a448c38022008c00f8019117a230c35552738022008c00f80190d55489634a84a709f64a7c1b692090696) (ReplayFast.packedGroup 6 0x39da339c44920691936250935289e313c43e0464b894242ea30ac4ff253509162e182448c2703449ad42e185be0b82305c04b0291175e01d83788b231a5c2cd8f9c8a5f341467c82190a5e2fcc610452f99f234141018cea87eb137c1fa84bb09724cd48c343f589be02e41fa90a70f9612f441786e886a70a643d6835308de34da294c03d21c9139e11692d089cb15348dd81c289af01241ff90b321ed12de2e28783048111fe2a48e1888f70c0409d82b4884f13a486b4215842a109c67382030412349a10ac47b1aaa083410a8d5688f7347468d821b1a3d109e0fd82011b01104e2e680da87e310ac4c843cd8a9248621bbc0591d263ad2179c2bf1225057670c85132469038628f901c81a718c4213408b868e18c4081815880f702640708ed280eb01ec045807501a6063461a92ac8117022c46680d3116601ec03a927309c2022c06982f302d20db48b98cc7027e19b40c287590fb23dc40ae42f3831a34ec47040d380f601d4452808b24e6034c17988bd029e05a430a832711aa1fe43ee8f3122ca0374466837721050bce17988a48727136c86f436982821c7a179c08b00f61a7c0468163890a3c5a069c5330116148403d869f0d120db4663408b914a022c06988b3111e0c6436a85f9185a4542069c82501a622f403d80750dca2352069c8a51fce022e953808b114a235444783430ea2008c94893708117022c03a807b093222e446284370a0e1f7438588b28117229403a807b117214bc29494010c66022c069831902c6219442f4163893249343ef8f0909b61a3418c869f0d9243b41938361059e001c44140d3914a500446a408b8a5e14a445294010c66034c0459201121d034e90089068117229445c8611063237aa03ac08b115e01d403d8a6101a639d4248817902c6067c1b49099119a235416f84a106da0044011801f00321aac99083cc81a729840bc816305e642b41a2907f1c7e034c13f8325281d0da60d988b285e701ec34f8a6109fa128c34e4075917a298403a88a510a60cdc0bc888f00f61a7c124836d002214cc011930f0566052418a84c508d107de987814908d102361b6801100460524987846680eb298445288b305e6235442982f300f622e404684a500ea1f7435387f910c501d6798807506da14a400c88cd20da42848418073064e18348ba80f303ed01d6798868d09fe1a7c24c84fd09e207045f4869d029611fc4668393093213c41b480110046007c00c84d90d8e4d1c84187df0fc2184c355884710823c8c2098f711e223bb40b5816d0cde19cc03a408d89fe004400c83f1108e070404688fb18410fc645a88b900f610c490187dd0722126427f8f310d1a05e4278834101e64f9c0a5847f096e0ddc38242f385e6223a1eac34502f21d4424893e6879b1a347db8f1083ef07dc148416389ee0dc4273927a80f701ec953411f89ca06c4733407b919201ec08f88a520ee235208fc08b115e2324421811f00f622dc45c83cd068203cc428837702c6175a1e6c32708560db4079837711ea1b1c47343778c1a21720b1c42b09ae11b423c8503218e3e6203dc843116e022c45788c9023e01ec039860b0d2a22e478c916b102a183446685df0856135c1b6836f205e4db440487dd0fc2193432587cd1ee215fc862847b08d60ddc46f84ad079a01bc04481630436221a1bbc5df0856202432583d509ae40bc3ef87c907e2150467880350fba1f3486283930c9a4db414a85910fe61edc1bb460b80e614bc294863311aa22e430888b90856381a03dc0110046007c00c92951172022c4648843226e23ac3b3807b115e23fc45988d51086232489b88b5065a44dc475836d24061f74798860b08fa4154473460ba4061f7473980110046007c00c90f50d5501ee89b807b0d4a23a203dc8af092e20fc96d87dd0fbe1f843e68f090f8a37fc06e852f0a420cd4148828f0492215c18c860b0ca615fc2d6900d00f62224425888102d2201242bc3350a5200644558360907f125c41f46a589ae1a923b3d13711d622e4306876710ea4db44394767a26e1d9c474849711d620fe27f88c310b6228428187df1e1243b23b3c60d226e23ac45c84d726da1a9644f902f0fbe3c2487688568327125c35287cd107d047e42188c9011622e400f8019108e047c082911911ee23f430681930ece21c20c9c60d117210e443f869521320c9c0c9887510fa46b486393b090ff183445c84390ece21d443e887f0d8e23d247fc695102923f621c8a6120920c9c447828f049222ba47bc0df14c123d626b83d523ae4ff438287dd08da140a46bc4ff037122fe8a88ac8914f07048e3411f914a047c429d0e9111d047e4648843119a1b84290852f023e181445c884708720db4008801f1bea381406a8c6d07de22da08fc8bf116622e4045884710a641dc45b88d50872136481783d50fd21d243ee87cd06da0dbc29480190d8e4ff4447860d04920d04147828b01ba07dc6ff93270b5a22d423d8479095a39441e6806f023e0d3470f485389b2235c45387df1e123c8c429836d0172461c0c084bd027e4a7c37348bf811622fc45748ef862e46d245fc33706da0044299802302920acc93b8faf062e223a455c2e303ed22a626391509087210c46448a786da4ec490488dc914b022c457485d851e0924447484386da004401181490ed713a493b40d38492)) (q (ReplayFast.packedGroup 6 0x41ea46cc8d9077205640ca8329166613847d988310eba3efa46cc32915ad11ce2398184832b245c46c819500e5236695e88d88a7f129c29f48d991b205641dc88fb122113be36c84c5067a189438784ee91b324440ac86db0d8a3f0495e8b22832b244448b88f7098a419447b83b9122605a40ac86db032a23642538915918a46c20cac8f70d2a06548888074832b0ee447b8159122618d4270814509ea0c9c0ca93e49227244c48a86db163d06567a08194922b245c36d90ad14a914fe29f86850d71244e19489151225245e1948912922b23dc1dc8159098a0e4c336891500422a6248ac159077223dc31a84e121be19b40ca48f7865223dc489c6db163123de47b89118db62b5247bc159077223dc47dc4e10d8a23ec3a9c6750dce20c441687530fb205148d548fb8db6133c5bb8145215a29a40b4814f100a1d543ac8e731ee2063c06e880712de037c7c28b711c862dba47bc6db11ee2c8a42ac9ed22fa27a21dcc32911f627820cac695098a13ec42a84a71de6119423086b923be0b8c0ca853f02660ee42db48fb91f61a54888833d27ca213c411c4a70c5e01d434a86d709a6131427d8f3f104623fc23248fb91f6243e41289e892074b1c6f649019b8e0d746ef48fb93a205644f688f78cea4d22474c4d3098a069c8de88e1890e477a45cc48711d23f5a387d34d0a7e194a0acc6cf02b227ba29fc5530aa211820acc15911ee1c3c29f88b909b60514367832709ea299245cc6cf27ca23ec36786db09b60514077881b0fbe053c7848fbf14d50566367890316b239d438788f70a7e05140ac93e506b60d644708cce82b306d40a286cf16c6128416d833d117205a40a78feb0e9a39cc0c780dd02b22d4487f896891ef0ca448090ad0a7e23dc36786db120f136c8d88f091f7e2c92482d1bf1b591ff672987fc92070ca4480c6cf16691c3e387882511ed13c60b784df09e21d547df48ff8a3613148ef8461002a04cc1c090f291fb041414448fb85b62d8a47bc6cf16b123ae16d91ec8e1f14fc47586250c621c3c36786db11ee2c9403a86cf237234c447d82cf05b62f344888bd70862356c5de48f78d9e1b6c269814b029e06b45448a6b11f646e2475c6cf0db623dc47588fb0c4a01ca47dc49b09b61b3c36d843711fa2dca47bc8f70936136c36786db11f623f68758fbe91f7037424d897101ea29ac0a7905c91ef18c436b86cf099e131403a88f7089610e4222844f179a2edc4828bc5226a186247bc6cf0db623ae8dc8b24916b4e3458147fd89b61ff229fc6cf15c90ca6367832915ca14fc36d83290696134c56a8adf13a203bc0b787dd0fbe39cc7a58a4d068e4f9c24388c48a7f1b6c367834b064222d416f869f0a7d22d6284832915c519360dd8d0886531b3c36d834b06420ca46ef834b116a19341a384c520ca06ea474c5510d81239e15d8cce91c31a5436b86d9098a13ec01084a711ce3bcc34285390d8245a47c0819f2191193636786db06960c8429f834b0c9a389a3e5cff7227e38c2326c6cf0db60d2c19082d50a7d0ece2518eda831313840b78189206d0ca619486cf0db60d2c19082e727563712194c32707660ca447084c5094e1f2c232834b0c9a134c8ef813327ce26748928a5e91c31b3c36d834b06421b5c15883b311c2073c4278021028a32ec1788cb091c31a1426288e111cf008c008836d029249da470c3270dae3cfc9f248df80424f223e5c46508c21f2c1b6855300423e02457c14b228d1bae1428d5e8767193436d86c50766129c2518b231f822c7a1d9c6db064e0ca452a86db0d9e0d2c19083b30db622b445786d70db21bac3428f3d27c91bae169834b0a7f0b9c6e243b38db61b3c1a583210c9a0b4c45688af0a7e0ecc59182e70cea370a1d9c6d70db21bac1d987ca8a7f13141a591df08ca04cc29f432985a60ca432648c589c21b142628f091e46061480586e691573cfc38b43298db60ca44ef84c51c96126c24f8b1f1f422c6a326c8ab069622d40dd864d0a1312ac262850891873a7c2af8d38914b012c9dc464d91561b3c3268a650d9e1b6c9a0464d8d9e2d8c45288ab117205a432648b98d9e2992326c1450c991f562ad87d4916f0774135826d0c020352455c3470db61b5c45286cf06960c8436c84d3116e232c46688b905ce0b947f788c311562d62461c6cf119a232c3e58f4127c922e61698dc491570d2c27f88ab27cd22de36d86cf164922d636d86cf267922ae0a582d31a61229636789ee91430d0486a489f9cfa0a7a447c2072061222628b8242834306840dd48878eda103411f48839d1202fa440d38f0b1d21fe398903c90fb08b49dc48758a8608042b3858e90e7190414f487180a6043c03e48658896113c5d7486390c6111c221898090c725f42278bac90bf217c6358df507da37e242fc85f1c0a0fac638485f87d20fbc636485d9a6a3e7c65482c719991de639485e4861307ac3bc8706860f0c2418348578052045c03e4853875200ea283d2ed0a0d11de1968476909712449ef48478db64e22421c11b13051396222905a807700ec2724481a8021202420c18d186920fe01d89ea906f151c9f045d78a9a175a417c25b1d5d2026109912e8f971a5489146078b8e181a3e0c04119ed1eb633093c68f07136c5e447678dc217f2385c04120e11c1613389028d4b13a441b469d893a) (ReplayFast.packedGroup 6 0xc6418e82550ba616fc1ae897f10921bcc37786f5015a261c448880303f21e7c1a586e108be240c26a908b278617ac01381af081640444e48abf18a527264c8854908fe3a9c3b9863b0f7a31cc3bd8dfa9323375c15c8db8920713f427b89029093212447b84eb25fe175437b4903959649c4523489186320c7455c48038632240c549890310060c6456a480386ba0c6418e8803132206bc0da890306320c74448820d041e27245668a4902d234aa448c991035e29f448188909323240c1ae8319063a264410681fb041e27240a28d5d1876332402f921c93230d744c8489186b20c6418e8a491122351253ec9030f3e0c6418e8ace94c31e7c18e8aca90072a3c69490111b0a200c76a8a8892070c745588a6106ba0c745478a7d1606240c69e8d850582083c6d68c3b16df04dc54c4b0390462a246948d33043204dc6148a99807e0522544c2c7041a369253ec31d151e29841ae835906321bd43778ed5202229f4480820d1a8929f676a8a8f14fa34f45fd8905041e0bc461d80ad007e422c26a4a6186ba0c6418e8a6114fa34f49d98cc094fb0b5c5474a6186ba27ae66e89eb058e0b2465749eb99920b2c69e499185ae34f24c3c31d138d260e6f98901057a36d22f5c5eb035e4f0a4c0c55f221125fe15882af0a5a006c12a497188f61352401ccb720220b141648d29100636924b7c2db028a12847a6495b8236043c624495391ee422c8c0462f8c5e1a6c40a49198616467c188491789da4e5a489cdbf1a7e244c16382c51bba3b5466549139b7e34fc15c8dae870b1a541c28712921313a4253846091ff180c20348fd89b2461422190dc91d31a5400791049157138499d482385720af46a8479f86b2062a38bce591edd1c361718fef0d751b6627090528daf0d7467c466b8c6e4952291c547006a0dd2269c637210911ce5ab89ed15c646e459144098812044c08d8c12881330740888c7487af33d460f8115189d0ee64c38bb901be29f21c5c543042e38621c0c72f10ad0ca633d866a864713b420441df89d23eea0cac4a70925062603a83d70c6505662ad82651d51051e0879241028e0a7a045c4db277a060200bc02b187d003e362815907720624412800f011606547e08016832b06241dc8159032a44941c2882516ad003e1c28825031206541dc8159001e44940d3cb57002f46a452f400f80ea077c00786d70d9e0e148f4801706520cf426281f70e2e15642428460801f077c2698329197a01d41c28189002e0cf400783b902b2065436b86cf0db6131415881f70e2e121424881a71db605bc27084c5027e06143af88330c3a19b423083230ac20e048b0897f06ba373c1638d4883bf0ca423981df04fe065419e86d70db60ac417a4323899e131490341df8db611cc13f80f90dae005c03a8f3f0e1a134c1948cbd070a20940c4833d001e06541dc81590d9e133c26284fb0646148c0ce835d05621b6476d92df027a129486a838b03be100c4bf8caa8db305bc27084cf0d8a131409f81851e121d7c3ef883321b623fc24a84a508aa1ba42ec840312fe373c28185a585b62d5a291c385002e0ca419e86d70d9e134c26281a711d23da482c92b70aae3b6c022826e88e7134c194833d1c5e06b424386d7070a0ee40ac819502de138436784c51db6477c09f866d08e50e16194833d002e0e120c4c01706520cf40c483858d2a4f94888882283ef1b5c36c85a483130ca400781950772056436b86cf098a148c57184a103122c1c85683b314a204fc7b993368313148c1dc8159032a1b5c36784c503122b6c8c288310eba3fdc09f83b315bd0626291818909462b7a0c4c1590772065436b86cf099e131476d813f03ee19b4344855708be42a40c441f78dae131436781f7002e0ca419e86d908c20e142d2cfa51155148e00783b902b2065403984e101de1f7c791816f1e123fdc09f861d0fc23dc43e28915094a131457185a515b1005e44a83b902b206548928159032a0ca401083b9067a073c29181d10dae1b3c2628145002e1a241d989130cea242200bc329067a1a5488881cf003a073400b88bb215a201c47e4761827e256c4a985a58892169408046198892430c080458199f20d646c642f185e2456a277c58711b10bd66ef8cb91b6502560e681cf0515003e194800f1e9212140458075122e2462007c329257a0bd40078329077206540b78159012a05142c091a9100a2d5c3aa8759093639cc7b89414812b29340b78adf122a3de42428094801f0ca41dc81590d9e131448b81f7001e0bd42c091a927f6231c193911b090a13ba2c0ca630626297a17ac4c50d9e07dc19484a30b01003e26286cf122e003c0fbc02300220db40fb400f922e0ca436786db06460ee40ac819509c21b5c262896f090a129452687610d12025427a82f5027e17ec234838d001e18648bf42f582de1b5c36284c509ea498c09f876308d23c243cf818705ea02c411e826f03963a7c30c92a10cb11d8627085f512e217d404a816f0d8a131427a9263027e1d8c2348f090f3e15840c382f501621d824b8c551231525be48b832912331b3c26285818b0213ba48bd2bd0651244e6688cb305e232fa488c009213923669589036918734f415d8d32816b110c05a91848a135044461432986522b5c1948509165e05641dc91250329142628488d891f74d3430248f78016))) (q (q (ReplayFast.packedGroup 6 0x2aea309c3c91d3e184a2fbc3270bee0612378c4371e491bb62f7824d04e10da63ef924c8287050c1b440cf81e604ac06480ce8d23123c83f468f8492503a33cc103051d17de0b393e68be30d2c1ea45e78d8e4fc426c849b1e4e4d1c7cb87dd0fbe1fa434786911e623c8c3d8870919060d442a285c10cf1175e2ee90b08b430cbc38044bf897e20c47d945818fde175a2b9c1cf03a23ae220ec04727710b0e0e881cb0585104e097803d02590b861698a94846b189c8c842178936401a0f4c2e11c4d04a67aa80db81b636b469982c71b79029e5ef8288803b147c77c400980120c74053916d039617e4138801d13061be42af812303c6402427588c0815b239c6d9401d80120c74053916d0bf21be42af81cb04e2033494284e7082500260538009063202b400e8ab1025233a467e93b31eaa068e68c82cb194504a605691f5054e02b418c83571a162ae206dc8231a7a0b046ed40858be217dc9048f6f009a408487b401d801202b400e8f1d234204a432982850e49007600e800906321e0481d80ad014e18d4042822d06ae436406d8d0b02af34546288cef048a343206dc4eb0bce4b6406d8964810b00240428041009602b46518c2102b63412042c1e925b2155432d401da07644244c0855521b23d943cf40098012007402392d922de1be200ec01d001202140ab417f89ae0f2a0abca8f02fe068c6ce8201042e35640ab8c368347084410781fb1886055c6b2417f9a9634a410e8207185234840abc127083a0d8a09dceab2061021600e808512fe001c00490d91eca4f2440182b2810b08d41b04009803a05fc09d897f138a160470d85a1000e222c47b91610d0e115c25480090dda476c2b98653026615dc03f8236801305fc09d801d12fe160470d85a1000e2ff48b0845709521a1c47b888b09d6436437e85e70f8e40141f2895309aa00240068085046e15e40ab81af03460d8a2b9c6ed23b6194c2ba85732385168600e817f14921602182d30d041504ee7be80a702fe00744bf8305027616061b0823524ca2a3c16b8ab0846b08d420ec2830cb104ee1ad847127920acc158813b274d0c160bf801d21b21074445897f09d63df42f385f106ce0d8c23882e92792419c15982b1060a006c00680230daa4dbc3e383e525c1107600e865a82ff00740e585810abe05fc209c4130ca505fe2c0855f03d20104098801d21b216042af81e90016010420e86f10dda003474680a7035e168475c817e883b132432c841d02551686970903e8b0340ec37c93030f3d104e4bf88c283c70dc4481401d803a16040d781cb22522094275897f0b420d84193884d03c6104c2cb90050df916861168eee8b03496c1b385a10261007600e8581149327141744a458ae24d5a4e2c88b1e2900762c080a7003a44a4113823112fe04c41ad888b11bf230c1454581814e2094083836706c206bc193884d09d625fc1098a8f11be04945f9834b0b0218d4152878b081a32346b88ed924821fb46b486511acd084e4e2821317e629146c281fb1ab929160fe90fa938b34f46948219040630a45f98d20803b00741b39281024e13ac4bf88df151e26461098d3d1a5208646144213842630ec1068c368427084c87e48dfa252165c11981cd200a3e9a38dc0e50e8a1e422eac5150c2d00764bf85d50bee179c32888df003a2a3c20f9129014e14e42b892690e35237e20f91290b2e25fc00e8538883f0dbc1b8841f00e9175637c86b505d2001c275897f148a1bf415884cf2792117c2018f648b4308b49334413839622440f1425da5f6297a053c807014e271456140a7938a271c4e2825d0bee029c18c841311be4bfa053c9c504ba179c2f881cf13223b8497f801f014e1684096835b12fe17522d0c25d132227141b0827d25fe004c053801f00163b8409586590bce073c2d080910b2e25fc80245a192fe16824c8cf9509b6126c4e281cf1e2a14145238fed0fbe0c9c784836121da11c22eac53911860a442b8865884bb073c12e86f912fe1a1c524425d938a13ac52280ad13221b4c2ea825d014e04b24c8c4eb0dee19fc7bf89909493230c32b4a45863249fa4e4c1af276d271618e85f90df21a1c4bf89918cae073c46149879186194a4c1c65b0ad6195a4bfc4eb0da219fc37d490386de108403a48df91ee006c00584eb23be1e7c25290f69117074446f888a9187189c03a861a803b007493648918b2e4022424c12b04fe195a401c01b001a0362392ca8f19f233ac38d82071e3a344a38dd37319f1078655a8ab7138a2acc7ff8a4482533a8c0f0804102511bce86987248c3f0f7430f40ad863a02b41ac831923f22094530880322e23aa438d8983130e3ce455e86f315862ae422591b89007261c530831d104a47e4056903b06ba0c643c08ac3157240447ff8a47035e1e7c0a291b91292260408c8c4a8f3f13ac234471b9d52147c15b46f38de6261c8fc871b035e06cc6d589628e371bcc197898723f224dc0da8dab14bd1bce4c391f9063225740da81af163e2954178c1450e3502b618e8ab1015a0c647aa8319015a0d749d989ea815b02b4448880303f20d741ac831d06961b8480882f11a6624146b682c71b7a1bcc4c885c30a923a9c3238db685e30bc46a282f105722402056c319063a0d744bf80ad11ee17aa056c31d06320d744bf80ad0bd733044618cae815b) (ReplayFast.packedGroup 6 0x3ac0698071069607045eb814b0526471c081807501ba0d048de80f9094e05e482c8027158a1b1c56e849b01de10e428387dd0fbe1f343e48f2315623c44124866d0a8a477c26284e9062a2b6c1598dff0cba393a149cac5129d01c60bc834b0382258c45e88bb15be0514169834f0c360c9c4538e29237a03e406e814b09224164038830f103e1d1c54b806f167216c41c191c480e322ec45e8299052601c45618a97049216b40d5867d0d0a3b3446f8f05062906ae25386b881a703ac1a5838f01a60d140d5920906e61a0c253896b1c4a2c9c1e98b4a83570d2c1a28b5a81a70e3c07580d30356129c4b5838702de409c5b38b4b07a619b43f592c3027e125c8af8b3e87a7136c7ae8f5b027e2cfc3fe8f50870f0e3c0698b2683570e3c5ad80d381d60f4c1a581c10d2a4a0c069807303564e4c14c8cf483571a540698075250601cc1a384a712ba25a4422816f11fa06ac48a8961070e1c621e9c0eb07a64a0c1a581c106422f2467943d381d6258a1c7c25301d641dc3ab838f07a6111405c84db094e388485c87df027e3c243e48f23230e12ec25e83f306e6119c33686e716cd0f4e83b896a871f136c83b84a702f213f41a581c111aa2d9c4b588d1169603bc27487dd0fbe1f341e987650be6471c5a980dd0872105c835838f09e62cfa3b2c07316e63f323abd07716b51b7e35284e91cbe4fda279c5ab078d11e634b8f6f1cbe41a21e9c4bb07a6231426a439f9f761b7c72f8f6f073d0f861c1846681d71d94075411f8656136c36694231ea103ae075811f0326224c16ec0ef0fbe3c2426d8f7d027e3d447f1920906e6129c341862b095213ac1a583e10eae22b407787e10f8a1f74798849b09b63d4c408870909e60b3c16e868b08f23e2c35f8a9300e615fc2d8864107622c6a1f0c8ad1efa4824026813f094e12a434184fd0296124482c881b059e0b7435f8a930b36169c85283e12129224e0c9882381de1f7c78484db1046051416981851ea6059c45c482395aa225c449882315c922e61a58327186a2fa49f3462b898e059c7d5419398ea2c7c56f86cd1171047e075811f094e0d2c0c984eb0d0632fc7be419381de1f7c79187c91e12126c253834b01e60d045eb8e2f02962b14572889511323bec33691df09d22b6c559819300e5047e08f80ea8c374d9430d411f894e0d2c079834117ae38bc08f84eb0d06477a08fc15509220d0407988bb117a129c5ac84e115860924147828917be033c5a1811f0aee2d6445d88bd094e01cc84f8ccd169a19f4342862a91730514169861b9e5a0d4423e846d1fbd03ae84980ea89e34d3474c40eb89e203ac5ad82531efa04fc65842539efa1a0c27584a7069632fa0c9c4a701e60d045eb849102aa047c1728fd70d8222e433e92612581047e25385ad0d7219f4342861b1c920a3c129865281d713c4075811f19762d6c5a584a7069603cc1a08bd70296123c0aa8ac5156e0924147828917be4c5455b8afb1c92183431381931609047e07584f116b61e0c5a584a7023d33362488fd7044e1ae208fcb6700e603bc22187df1e121f24791811e89e3413c278434589d61a0c7be920906da0d12278d28320ee03ac34a834701a6129c66684f101de126c3ef8f090f923c8c0398ab3120f241c5724ab3956620aa278c695001e1c640398b590c1a2b7c5a68b1f085a1b2c2784ccd96862b6c6d58b1c823f4aa433685df023e1ba2415c4430bbe141c08fcf751fc60dcc41540eb823e03aa1a2c021001e1a5484d8f550e22129c27e8ef30d72477c7b182e502ea5062075c345250603aa231d15f08c63d6a075c0eb1975332e6d58ae681d7129c067c4e901e603ac1a081e320fe38bc0aa8cc1004a39540674cc1839a073c1444cb189b603bc3ef8f09196132fe8ef813317ad2ad609f866d25490d161a28ab519772d6c65cc4db01de1f7c7848cb3996205145734cb19ea22c9a5b9c2d315cd2ad61a38384868b0d14079834106962f5c0aa8153091e2ad4565807501d60924068828f0512459c5ef807f02550d161a58bd7091e2ad403a815302aa0d0407580f302f21b6c1a29405004a0e1e1c38f411211142e5b9850a99570d2c5718e27115f22bc5eb4ca9898e3dda534c16902de29a2653c6970d26460a63ac32b163d31ae0818e2e86e3230c1b8912700e9310e7238a46861f0b7403b830e986b0cac56a4c1382f20d048a74c018c222d325ffc74501c52fd60e681cb04652fa60a58ac497af05e41a093e6979b18049164bc9853201ca5e2cddf069a37125dec559079506ae1a381ab237a01d437941ab868e034c081849103550d161a28f60977340cc2f68fa4868b0d14248907e883b09b420e8270976f09b49898270975f18c403a8f3e975b10dc52e4b73898e06925b8d31b16852c0e65b8f551af92b3e25686b8959b180c7e94abd81ea108a55ac0f51e192ace33692a89513110c0394a7d87ce00aa3a9c4e10ea529862c08df494933d6413649c5863a34224c0c33d2835254e16b913c87eb177c22383f49207130c26786fa91cf0cec1b0488b8ad61b021afc33b06bd213694587dd273e11bc2368fc490470cac2f3480389b6452a3f7c4c5099e10123e3c00f1fb11e7e03c90788cbf197c17b478189da0c7430192cc8e4b0c741b14251801e432a0bec213042903ae06483e102fa03ac1284701a1d2)) (q (ReplayFast.packedGroup 6 0x1af447c866d1fa21fac5b68c3a87ab129c2d690f90d8219b4342845d0fd6175c46d908b194e1c5c3294165820e0f4c6648911243a059454b438f828a0cdc0bc838e87a70b5c54b438f862e4b5c6674387a0ea3e121b5c82506d32d6416fc31f16ad034e16f80d303910d5609991de866701bc56b431f8cea051436c88190e9e46aa16fc06f15ae01bc08f8b3310522cd2154c06f163107260378b2e82a3472c61f411f966e01be08f806f0696050e412818d02a101be0e4806f093a050c558406f904a0d2c0dd811f00de18ba0e4c82515be05141b487030696050c1aa831f023e0b7c412806f05ce0f4c1f98cc303820d1c7aa810701e6071c6df8da7190e2a640a481c91872009c022804d00a6318c6e0809906d6038c3a087430e3e1e94154833286d30d54412865d0bba2d6a1aac3550286209452588250be10d564128adf028a0d5408f82df104a0d2c8ac84eb14be2f5c243814b02a63bac8ef43558286047c16f806f06960b9c1c7425383f6350a0a1c143023e128416f82531b5640041aa83691d86225444c829286d3050c12985dd19950d560a182ef070d094e4128143023e4c441b48a5f0bba2d6c45d88bd0525071e0a9817527cd050e0a181c706aa2b54129849d14a9071e0a1882506aa2c7a0a1c143023e20940e383d5164a0c4c56a43d580de0d2c41283d5037618bc08f41c786962c7c1ea85fc8287047c0a181c706aa2c9c3728a5515aa127624e87df1e12136c08f82df104a0d2c8a3853f028a052c2fb4355863643a41f941c7823e20945ad8b1f21d23cac52f4143823e0b7c1b484db093a1f743ef87e10fd23cc479187d90f62050c5928b2706aa1d4c34692a282870da4124849d0fc23dc403788250696047c16f82e70c5e35bc0e081bb038e03cc5eb8c89029602748a9913110363bb43c2889700a6050a1b4c82516b20da456f45fd869606ec2fe47538afe320c84185d90c8a18343a3c65300e51bc647e80728d7f47ac2f5469d9952391a2fec5fd14bd1a460bc88a08cd713ac329870f112119764128b1e8c9f184437843f3904a0d2c0dd83f2870f047c037834b070d18be1a582df264518ae72f862983ea237a25fc6cb097d186e21588f48c2f15a430b441f883e474a2f9c4871999179e29e866a86df034447f42dd86de0b721c5c02d0715148e1f785228a53048429445dda7de047a2d0c02f106d160e2a18d248a7f3f6c08f449d8ff2047a037c69f00dd0ede24e83b68a6713a4a054521a6ba421a283c44d0d3913ce35a87ba83df02740f744d39fba1be225ec1cf281111ae2b284d287e7047c1e9c69f06960b9c16f8cfe872f387471a4235868208d21c7c3251b890e1e19082e70b050dc63228de686d3047c16f86750ea6051425e86d9115620648484353868e07da1a7c0f319821ed208fc825023d0d1671985a0846b040c11a434386e641e2194d0190bba09ba187cdab16290b76290853306e10a4e1a3862883ef07dc1cb411f823e0a4c0379155158a2b8a149c11f05ba01bc14942dd80de32aa149cb231b562b8a08fc06f16ad02163418f7d09d63e0c36a80850ded01be412806e80e30aec67e406f80e201bc16e82931efa4824026813f2116047c7f88386823f299c08f8a4d05a63cdc52a832718850b761498f7d14be2d6c98e813f0c360b4c56f4293a4120db47be868309d6129c34a9029219a1b3c8ff853f0d721bec2e38f1305260ca4010853885270be47aa40eb8cda3972037c07100de03ac149834320720e12149c3430d2a1d441a740eb8526297c26d8251149a299453390df0cda03aa149c30f05261c0c1a14293894e0c3c0b482dd09b601cc1c78695001e0d141a9914b089e3f3414c83270fc60b3c38c880b0c1a193c2bf86bf0cfa1a1434a82d305260da21a2c16912d2253c0a7849b0f850b761878b59069e0b745ad430f94be136c49b8073149a0b4c7e640eb894e1c0c52f84db01de21bc436886910d624dc3ef85e701d63c246e88a5b0c563d6c48485f314b20dcc3cf8a5c80df01c4187825100de0d0e1c7834280df0d2c0dd806f14bd0946312825086230c2c8d18310861f01c41a581bb061e0d14037838f871e3fc40a78ac5162d0e3e3d08387829e2b14573406f81de1f7c784849b09b629340a282d3200e0604037937e868b297c1a1c14f06862f54584832d1e010d0e56f931d27f50c3e038834506860c3c1b4c14f1fda2b1499c430f86d2053c187436980e61a54253849b029e03bc56287df1e121f247918f7b156604fc56d86a5254a19f4149c89505250d0e1a28a6506860da21c1cdab14a10da652a912514990d0e03984a70d2a13ec7da8815068621ac7a043438c5e0d0c253869509f63ed426d800f093603bc3ef8f090f923c8c415862b280a296c27d84a709d24dd436f434594be0d141a7cadf1dfe2c7a1a2cb5914be0b760b4869509f6129c7da88bb00e6053c40a8f410c62183456f8b4d100a0b4c7e4875508d6127c3e68b391eb62dc2149cbaf102906467bd81911e1211bc1b44253829e2b12038c82500e1064e1a081030d221082069c4e320c901c6069807104a60b740c9425380e2034c41180710326034a038c25300e103ae7108e2521721f7c1b9813f1e464fe4233407181a603ac038829306962f5c0a5830f958a2b92149c0eb0696034c0388bd702960a4c56288948527) (q (ReplayFast.packedGroup 6 0x8341f18dc50d621e822fec62f074a372c6f0803b08861e6a047c641011e0e943cd81fb0bf91e865ae84928f37458c01d876f088a490a047c03d0f1207e40fd808f00be357a3c4d1630eda3a8420693d11db2357c6468229252d1d6661f8de1075a00bc2a088710fee48e2304c54f1bca1d7c30490bf0b9637ac87086410eb11d96107878900a617723afc3a5041e00b431a86510b5e37ac54782611ae2484c14f800524511d761f4803a8c5f18bc3adc44510c91cce74385f71bc200bc39985a08eb32b442158ad287e30fc44c647578ace163c3d3877e8eab36346f48de50bee16844388de1191a2d7c6848de70cb6048c4214737853e1e3c3c587f5081a090c28a85170b1d1ab6014873b0e621ab405d449f8052127c39b88708ea736346348de507d6046401a874d018a14542a087351bce10346a0874f9a5e35c23a6c03502320fac88180c48e870154375c6eb1919148e1d28c3f022a148c6f4803506e637941e583eb018a1ce439a87b9081a0dd428a8d2f1ae23fd42d78c248a4700d41f785231d0203123a0cc691b1a045401a8d43041e070c3c48773000a492238fc27f1bd51b9601a85d70dca1ce439a87b9081a1c7c6f3854107520dd238fc6511a8237ac38bcd71013648f2308cd430386160c3084703813600d408c86e5017a1cd46f3840d0db248f46f546e58232175c06246d98ad608bc79746ad800a215a335c32d1bbd18be3178443256502f61d480bc8cbb03147418cd4817b0fac2a080bc8c5f2634224897c8c2307ec6f385fd97e6357a2f8cde51bd2196c1f485f08bef0ebc1d58de70be32d7c6f045dd991a048c68445d787da0fac6f48b3b1bc116c614a89b68b53049c68445a58c0a50345de453f87da191c50f44f58d6201a2270c27f1919127e04c8109017512766d48d5e88db4e0450643b593c24a344ef43b38c2227c21c7d211176210fc5e040178232044c08d801682a3081c0fd82051bce05446a14387935626b42c289a2863313746414017991a005c63442f59d1248f2166c6450a7a2d12153c079093e1f147b8838683a705248458dcc8393117474b4187840a34820c2c06f1529034e06988251585053618c82f481a7074c06981c9093a2b7c0a68185030e0a9c5728e4115aa0cbc1da42a7863a2b920c3d2f715c906160a681851ff22c4c9658af0830b169418b84f7027e138c25188071da245cc19a8249061619941d986d502c20d841cb8007278905360c28187029a2b520c3c4ab062e138c0c3813f071d061e403816909c23b443368f11104e20c4739875d20c2061c6c6810b129d06160c282a7103a2b52153c14f02d204fc403814d1da22544577866d1e22209c4188e731e621d7483090ff2106461c06e8aeb0c1a108c574418582d21384153818509ea1d541938e731e62418406e8249051e18348418ae2854f0c5c370813f09c63b441d9866d0cca3c444138e73263246220e9c53f01a6072424e846d03a616a45ac41d38a7e034c0e4849d08da074c5ab92cb163d074e2d88b59066a09249b882a716ae05140a782db12de23ac058874f04d61e6c0e982cc8b630c7418b8bd325962de229fc0d303921274236816927f620148d483270ebe20cc788866d16ae129c97d831723e511b629f814509c6128c23685a9071e2c947e584df10ee2d22236c807028a175c2ee8d8d0b62053c4b38b23255e4a2c236874d0eaa20840af45b1900e0b6c96585b112b917760a285a48baf0c7418b8b6325962c9229fc14502d220148d4881d0ebe138c25188331e2219b466391e10a7e175c6d99161057a3a7c1718dc48baf05142d28b228a7f0c5c8328b22893b2b9c06981c916b6127429f8b670b530c7417a453f900e12740a2853f0b4a16a49748b67063a36345b285b182d212844b7810b022a38e22d4ce3707e6128418e8bd88b4b128c271838f866a0e3a29fc2db16c912760a2814f02d24fec40283270eb2138c25188071ee20e3c9748f851f422cfa1c7c31704920e3c66740a78496029c14743f39b8a0ed68e08dde85eb390497b8f7d24121a0c1718f551d3e45820a6d28b26bd034e4128adf104a297c06981c9104a2b0c18e8145029a0fcc667414d8b4a0c745ad8b571b8a0ba4684831d1b1a05340a28ccf1eaa37144bf868d117606bc1ad8963117a2c7c17a824d093a01cc1da8b390b52379c3248de4893b0c744bf84eb0bf2230437c868708ae230c335414d89d60c740a2833702f2333c0a68f8887e74bdc1b5d2090d0639047aa804d184649f48b041c9904a0722069c82501a62b7a0b2c13f2549034e4128b5906d6034c412816514bd0e3e1858ff323c105965618165071d0f5619d875a871f258c19d81af237a0e3c0a48045007e41421c7c1af094e32f4263834f06da49da0b2cb5b071e05140b283d505c6041c6678911243a30fc03b8a9687ab0e3c6e28145163e1fac15e91170f9505960b2835d05c60d5c8c691bd0c16052401f933f152d05960a281651a0a2c7c3f582bd058e1f2c19391bd055e32743058ce082cb1b1c25384e1028a0d640b283d5163e3fdc3f587550ebe19b415e8f3110661af487c8b030dd21a2c8ce807287ab22ec25384fd19920f5403983f309221a5c24e84c702ea422c8ef86ad0bad12766c284fd035a040c24e85b10d764b8c22e8e62893b041c7e88c3b0236373a1f9ccc9020e) (ReplayFast.packedGroup 6 0x8741d78857093e1d0a076c017011e025c6c68c3f005e31a401483e71bca046c06287390e421cd420680d701da35c4697851703ae357c02a820503e1075e328856b0b8e156c0e5828504463af40bfce4d028f0a0c0c440ed812e005c0478d8d187e00bc634802907ce379408d80c50e721c8439a840d01ae1cfc12d827f191a04ac13c80530132357c4128205129a127c21880e481af31a461f8d8d1bd649146af87171bd6363461f8de50236096c13b8c8d0256108c208894a805f30fc6f2811b002e0f9c1ff82670e0a37841d5802f0796272a017c02f03f2088c6af805500fa1cac3968ea10f6e0dd428981f0812f023c61f8d8d1bd2025c6348029002e0f9c08a80c50e7a1ca439a87390e4210347d18d7107ce035c6f5827f191a014c13c8d5f040a07aa06bd3d3248a179c2a385451abe379c6f08ded0446013c96840979bd236346f28647012e273c32d80d7011d025e6c68c3f1bca046c6f48647011e005c0688259125e35c432b865b012e32340299241013a051c3c3840d040a1d143c586251abe038c1508935050619aa04bc08f187e36341428d5f040a24741168287012d035e2aa9108814b36345e283611575025e6c68bc506c22492047cc3f1b1a005c1f38d43005a083c047809718d2045406287390e6a1cec6f287710e4210343c892190a2614540528deb0e9e09fc13c8c8d246a357a052c11510e5025e6c68d43041e0f9c1ff8de51bc20eac01d408f802e0f9c6c68de91a86152461f802d041e11fc3ba872927a637ac3b6840d1d42025c64680532482023c6b840979a86363461f820f005a11fc3b68ea1050a357c02a81ea811f09e40f58d5e802f029404b890f1b1a023c2ad804101da379c6f280170c9205fc06b81e5011224a4497842b0cb2189c49540d7811e035c052809702fe0e946348d8d01da379c6f28649002e010412d8d7101361cdc0fc93a882ff035c6348de501da379c04780a51d0e175c6f083a9141d035e076808f014a025c133870502fe022406b40ed811e363405280971a82496c6e58d7104ce37846348de50ea60e943728702811f363405280971a8637940478c69006603b46f08dcb1676379c1d286490b0608448e887730eea37ac39d87a71d8221d437540ed9a8600cc00b80a507d6031439c87710c21023e6c68de5002e350c0528097121e00ac01e8c8d011e379c2a18649042205fc1d281d701ae036404480ed09e5075e1308d71013a0a7c3c7878b0fea1034444858e82ff36346f28de70c92029404b890f167637841d48a0f142a447c30a408f814a37946a18d8d012e243c2d4808f01ad029661f8d8d014a05fc6348de503ae379c10e86490bba0e9408a86ad03b1075e6f28d8d012e075c7718deb0c8230fc052817f18d2177429189cf240a37820ebcc3f014a05fc6348de50bba363408a8029012e156c0e5825b03ae148c6b887351bc2026c206836d247a37ac328856b241e25fc71545dd9d0e37841f583ab141d14fe22f8cce83af096c05d809b1ae105fe05284b5012d02966c68c3f012e2ff46a1820f014a041c0bf83a51bca075c63487410d5a37843b9836d0ab2160c90a92211bce152c1df8ded08be4f240e88665205a45a422c853905664ecc0bd8e9683af30fc052817f074a350c6c681d71bce083c016853f0715075e6c6809703ae243a279c9b7085626e20ebc3a5020e350c107802d17fa1d7c30481d71bc20db429f921903aa152c6f6845f199e4f2416281d10cca371427986b50b3a38ac975453f8ee61cc43d041d7820e1d920bfc0a5020e30fc6c68d43041e37940bf8c690256075c6f383af0b061ab43b941d798d2041c6c68d43041e243c0eb8a0f0d5a110c0ecc791053d075e04b854f020e083c016890f087a10c422483ab10b2216c4db80c5139a286c50f8de10e721cec2f485f901ea165c2d68f6b0ee21e448868a23134a288466781d9054a289426c8f1e82ff379461f85f713c5029661f8d8d1a86083c48780a518d20454494891d02fe0e946f286ad08861dcc49785830b5e379a0bfc90f1252249c21e8de4814b350c6c68c3f012e243c0528de5002e24a42158443125624bc1cc875f02fd02966c68c3f1bca005c2fb8926812f025c6348de9121e36346f283ed0a7e195c32d80a51b9637842a3874d0862189c50d40a5812e31a46f48d8d1bca0fb44e682730a7e196c2aa8657014a041c61f812b00520a140628d5f0e7208143dc89b70b42076c2d7838d1bc102966c6809718d237a46f2801707da24a204bc0970b52025c015803d1b1a37a448780d5014a379400b8647125224bc215905f1255025e6c68de9187e1d540eb80471ae2025c6f286470e66379c10e81470bb91cce3aa80470e6607e49dc47339bd2363461f875503ae35c402380971bca191c0838147191a1e6c1428d5f00aa1ccc14f83a50f1e1e2c397840d00fa000c92b479b9bd236346f28647121e195c50f842b01ee28a204bc90f01aa025c04f8c8d021e014c92089290f0e1d14072842b1bc91d5661f8d8d1bd2350c016820f079a1dcc3de87310f3636343aa83a50f4321c42ee479b987e37a46c68d43041e0f343b987bd01ae09b405180d5009237842d08de48277192409d45fd8a86159c43a87f10fe63a843b781f100023862047c2611ae200f45fe8dcb1bc2023c6f586510c5e0ef41e285fd03f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x363400b806f1abe37a40a881f9000a379c32281c502ba025c61f40059ae236346af8de902a213842e1801700de07e414e86110f1e1e2c3c68c8d0ee21c8420687db0a52027c1218c3f000a0f340f88d430f7e011c1f380d8814b357c6f4815103f202946f385671b1a191400b806f248d0c1e2eb8c8d002e01bc61f83070e3d07166f48d8d0c8a005c03781c4814b37a46c684e1014903b66c6801700de37a46b885c307d102966c68151014a169c2d6801700de357c0fc88e511c603b455d827304e208bc1168c3f060e37ac2e98fef1ede0fea052c01700de05440fc8d8d0c2e31a455d8273045e30fc08a80a50f1e0a6a052c01700de36346af8de90c2e31a40a881f9157609cc1178c3f03ae37ac2b58055045a09c40528e6b1a1221240e046179b1a37a40a884e101db357c076822f187e01546c6801700de07e4749829c81db37a46af8d8d0c22323400b806f03f2350c55d826d0c2a30fc01583e704fe37ac0768de48c2b005c03781d70e3d184600b806f03f201643088d43045e30fc0878e930545184600b806f0a920a743c7878d0ee21c843ed9219038648d461f8de10f7e0f9c6e54609845644722fbceab248917c63f68eb08b430dec73842598146096489644f589ea361a0a8cd5f02a236346f4807309c3191c6f243e9821e488a101cdeb03af18ec183415182a2196c6c68de9002e01bc2d58203151e0fa461f86571bca1684634827107da075c27045a19bca36346f49297191a075c1f385f087d316ac10186351bca046c152878f0f1a1dc439087b90fb60f342d08d431bc23a1c1f387bf247d080e5fe81fb040a080c6a18c3f1b8a010435b86b10122017602e8c2682a3054432d415d9d2a223a0a8cd8d1bd2005c037815102ba30fc32b856b279e37946f083e903ae32342fb8de50ad64f3c6f0860900824b9a304ca8f1bd2350c139875d074a4a5a0aeca8f0c6a01541838deb1bca046c152878f0f161dc4397840d079a350c0ae83a5014a01f4634800304b2495c6b8415182a236320e2ce950389179e26287968bbb131485545b980de2e322d4cb9f00de28ba2c7c44d10c516362b385430b1a473c90a455584fa07da291c5670b1911fe110821f08fd13d60888c7e87f719f477943d187f60f4224fc1cb0b510f6e27e83da893b41640d6447f90ce0d821fdc11b022a319a0aec56b0aaa16e2062c15d187a044c60b40c18182000c06243d1981e046462043ad89061ae2183ce95248907962b886b709e905fe1d2838c82bb046c0878c8a81af178c7418ec4814b0e9439788571bc9023e2b28c3f07ce0ffc6f28de1075a18f42a088811f7900be029811101c900a60149177242900a60198ec4802f36346f280d71bce1924052802f011e00a400b83e702ba31a408c817f1ae2026c060873b0f220a7c0fc82071abe017c5ef417f8ab6010412d827f03ca3234110849c82bb363432483e707fe1c146f081f9044215041d48d5f0ace163c3f887f31d421edc0f8800106e9035e24f80a59a8636340528de704223794047801707ce035a052cd431b1a005c014808f005e05746af81fb1bca0f9c0528d7102fe31a40198119018a1ce439a8771081a386428a8d2e82ff36340ae8d5f03f60f9c1ff803d1bc2070c01d876d074a1fb4646812121450576328856b0a9e171c0e682291d7a0a140bf40a5805e379404780291b1a005c1f380a518d200cc08c80c50e721dc4390827f191a09e46af81fb02b902960e786510ad6153c2e38bfd07f610047708261060e09fc0c480a51c9a08c475e42f58c8201ca017cde51b1a37ac320808f0052005c1f3802f07a2379c23f8d710b8a0bd41ff87051bc207e411083a90a821d5c6af447f9bd600bc1e88659011e37946c6864104b6273a1e8cde5011e00a46c6801707ce350492d8d7104ce0bd62e28c691a5e046404d85dd0f0d00be6f2808f1b1a005c1f38d43005e379c10880d788fe31a41ff88531bc100be6a18de51b1a37ac32080d7191a044c0178db11abd035e6f28d8d1bd619040478029002e0f9c0178d5f03f60bd463483ff01ae37846b8803b074a1e2217ac0330232227c06240d784c22a3c13d82310149030e04d82f50185023e6c6801707ce37a42918de70c8a14f46f2808f18d204642f38deb01ae357c10385671b520f422fbc1251a11179e29e85e70cba200400185dd8e760302047cde51bd2148c6f3853d1b1a191400b83e7011e035c6af82070ace075c1e8446b84fe35c206bc0d71bd1025e2948c8c811f37a46f585c10a46196c6f28d8d1bce19140148097002e0f9c04785e702421fec39487d70f2617746af82070c2e11ac21a829e8bbb010411092e68baf042c6d445a98abe230a291c097093f472c014447f823200cc74d858287a3323413f8d7106db170c0ecd1450efd025e6f48d8d1bca191c00b8d430a920f9c04b8d5f03f603b46f581d7191a09fc6b885c30bc61fec3ff840d0ee2495c001847e83af191c08983d1053e3a943df40ed83f6152466a87fb0ffe3a843b89231000211fa04bcde91b1a37943238d430a92005c1f3809701af0a1413c8c8d1ae2170c73d9240812f37a46c68de50c8e195c047827704da273a047cdeb1bca005c6468423082228a2017cbf30053025c0478c3f1b1a005c1f38de5023600bc6348029018a1ce439a87210e5e103406b80ed1bce) (ReplayFast.packedGroup 6 0x350c6c68c3f002e01bc76f802d038607544048de1058a14fc6f640e59bca01a40fc8d8d005e30fc00b806f1abe09546f58abb08d6015400b806f000a0a6c0f8878f0f16144c28b8771081a3f1c6978d4304ce31a2034cd8d005e30fc00b806f000a323408780691bce379432483af173e25ec5c3812b07960ffc26b8b8d07324ae206cc56703e101a66c680691bd60bd46f240c59b1a32346f58c3f021e014c00b806f1abe15a40f84069987e32340fc80691abe088c13c808f9a863634087801700de35c4911829b0a2a0312034c56b000a171c2a78d8d187e3234087805303f2078c03e81cf00d214e43038ee309a607147168e4d07d218ca03ec5551b1901a600b806f000a098412d81f1053631a46a18513273a1e3a017c02f187e005c03780051b1a01a431a808f00fa083c10e8d431bce1c143288c691bd6379412c80d9191a09dc6b885c524a634ba06cc63500de014c04c841101ca1cfc3c582a080fb023c034802f00fa32341428a450cb101f604780690c6a363461f801700de001408782a51bd60364151878f0f161dc4397873f00fa379c3ac838b04b639fa03ec053000a153c6f2841100fa03941d283ab0132378463483ff21690a9608780530c6a005c03780050ca237941528de6811f363461f84f5005e023c0348635187e0e042ea8de6811f01a46c6802f187e3234087808f0cb232346c6810f08fe023e0fc80050ca20b0c6f540699b1a00bc61f801700d2379c10e8565011e037414285351bd618fc55783ad128e13d608d8de4875b06bc521814f09364172047c5651b1a30fc0348de7043a00bc00b806f000a323408783ad1bd618fc4a382a30f1e1dc406c84f5011e04aa27ac5f700090eb66c6810f00a6087400b806f0aee09e41418d71013a13d46c6801700de001438283ad18d2103c2be45659b1a30fc0348de7005e15941428deb0c7e379408d85d59b1a087400b806f05020a8c1b0878f043e1dc41c545659b1a30fc0348de7043a005c0378c8d021e17c46f585650c7e0a8c3c7878b0fea1f5c6f283af0822175491c45f79fea0e2e1c58d428be3363461f8c8d021e01a423f802e8b6702642bec71b1d6911fe6c68de7043a005c037847f09eb350c76f838a80d336340178c3f17fa00142b8854f00d207e410c85b5084307946e24069805e15c46c68c3f00d2379408d842126ae0e061c0802e884336346f58de50c8200142a78571191a10441618aad1cca16da1c0c22705020d82161c22706c209d406ccd8d002e01bc9178d7080d3001406c8068805f357c61f802f1b1a0b0c6f38567040a015400b806f1bca046c0f842c3840a005c03780050ca20b0a017cd5f187e005c0378d8d040a00bc161cdeb04aa3792017cd5f005e30fc6c6820500aa005c03782c31bce379408d8649054b0ebc152922700f907c63bb81f0858736341028055002e01bc0028ebd1bca0e9408d887f00fb001442b807d18d200b43828d42847339341cc8421241e1a0c481402f805e07e461f8d5f00aa005c03780051b1a379408d82551bd608e46f382370c920ebc25a82a518d20e043c742558236095211cc0050ad6171c14382c306c618cc07b8103037104ee19383f2805f005c0378d5f03f232346c68c3f021e379409d8de704aa37ac00287d5047200ba12ac6410bed00be08785c7058615ac31985b3081e0e9414d878f0f161cbc39f8871000600ba11ccc8d187e363408781f91abe0014171823317ea08e41b0859b066a15542e6825b04aa007c27a882e8aab005c03785f11ae114d614083628a53121438744e187e2264a034d261003215c4774854f0b6e12b40e685c7246601a20a8c5c70a9e138427c8577039a0f8c75e8151109614a20a8d06f095a078c26181508a533ba475e86b10d6e405a101c203087a10ac5c141478aee0734318814689eb0714340870c89c3171ca0680d10c0d10a65d2806f146d0fa63188075039e15521e8cbb317762f1c2148bca879b1a5456742c3867a0d8431880751bfa153c0fb88e907c6001c29a802105850eb62e381cb0ab606221c7cbab071d0dde02081e686e3129c33e86b8860f054c8fb425987a230c462c81171b0d080e5c284291729075e1d6857c838b19ec269415d8aae4faa0a8c68127e502962ff8bb8800b001405282791bd236346f5863b0cae01ca034cf6f00d102966f480a509c2363206cc22705060d82062c78f0ee23f1a052c0731b1a35c400b806f1bd2001432b8285191a4904206878b0542044c6f24097818a13d4618400582a207e400b8de91abe01bc0528d8d000a025c63480d91bce19140ae8c8d038a182418340d99b1a31a40fc80d9191a0714116911c838b37a46c68c69002e01bc6a193ff04fe1dbc6f5878d0c760a7206cc01700de07e41bb40979b1a005c0378d5f1bd207e404b8de70c8a036464681c504b2048413f8203187d07166f38d5f03f2350c11b8121007a17f4076c3a52145036600b806f02b9025e6c68de909c236340fc8611191a185461f8231223900166c6801700de37a40a881f91ae2170c0028c69013634bc90f919b081a350c08a878b187e0a741178370800b35c46c6801700de357c6f4815103f200146f385670a7a19140e2815d06da30fc53e8c8c800b00141368d5f1b1a029400b806f1bd205440fc822f045a30fc1b080ed03ae32341438dea800b)) (q (ReplayFast.packedGroup 6 0xc12059c07902f20cec07787df1e463c243ee80cf09b602cc0a88145072620140c090b91fc61ba433686770ce212ec0b6816b016202dc2ec8073089e176c1b5814720fe38bc470414780e61f3406e81030686051c20c841711a6233c307839486d713142749151157d0d0e5a08ac10bce0c5c609415180f203bc0a887dc82cb0c5c1b0415182f20cec0398ab1062e092448c8e2f01ba040c2c740b381de1f7c7918f09019e136c07f814503023f8c37480b10bb223bc4a44079920e03bc3f08f710fbe3c8c78484db00f2054405981451b56254c2d98cb30bbe2a4a059c07902a2126c0b285d50c0e2b540a0813f0d8e18d407787df1e463c243ee8f310f3a126c26d816f09ca453481b80b30cda320c2a28343210617042f187fb081a1e5492b865e8687033c57e834308c639ba1a1c4db15fa16f423184e916022bdc1a1846882cb054424d8ad5075a14ba0a8c5c501ff033c4a7407982ca01e40a28dab072642e433685b3067603bc3ef8f090fba033c26d84a700e62c7495284e91eb6477c71780ff196501e60b280ef0fbe3c8c3f0849b02a22bcc1b58b1109ca40dc58a844f00f22bfa0a8c5fd00e603bc3ef8f2302a22b5456d8463023d17f624d85fd0c0f14bc56a45fd82ca0eb607787df1e46126c56a84e5206e2ad456d4165819e0eb407787e11ee21f143ef8f23093625444ac852f206e4614336895502ca118c274876080f313a47b887c50cda3d6c03c8afa8be3112c15342478b8639ec12345df85c64fe487c45d58baa36ac1898b7c8bab03bc3ef8f231e12126c26d8af309ca14bc8a6903715fe04fc55b80b10cda13a423184690bf6415c57d83730f3e2c122e2c0cf075b36ac4ae436b81de1f7c791849b15e62c5c272852f206e2ad457f423586d63df2067c2350b8a13fc03780cf04aa052e6d5914702962f5c58c40cf846a1714067806f1b560eb211ac5c50665059e9e68ae502ce118c56a416781de0cfc1c2811f8fc23dc43e287df1e122b8c56a8ad920263fdc2748618819f059c27f806f0be236ac58c80cf04aa22ba067c1670be236ac0378b19116222cc06780850ba9033e0b385d500de177c2f8811f166a0c4c3638b33094e08d459680cf1656186c55d860d049217de0798341051d17c60b383328bbf01bc1998dab1631059e2ea81af0012505c0b345d58b8a01bc08f8073066636ac2ea8b190e022cd22eac0ef028a1f7c7918f0909b601bc40286c702a212ec0c08c831656476405885d909d2415c59645c5835e0cec074c0f3221e03a22d9cdab16460c4c592459181de1f7c7848dab100a2dea2c7cae70c9e2b720b3ccbd02ce03bc3ef8f0909b6163c7df88051649163e44c834e8b1b16ac1b891830cb511de0688476869f06bc19d91cd069e32f227ac4d909e90806100858c83cb089c0f2441183c647521e8c06f082109569d58254871f0e3c1e8457d820e163a1cdc4ad07350dc6349837087f71a4c1fd45378916212a16ec53705b90e7e27c839e80f7037c03d45698132455a2b2c20716a9156e2c890ee81ff037407f8103028e41f47c88b6a8827040c03a90d281d3078c20980e888ef2f34139432d865a11da2aacfff164914fe9658b568a5314a45974535936201bc53a417d82fa49644c844b394e201bc4d444778f5211dc7398f31096612c4944452f9e064d1a294c06f13d10ede26c87e4869f131c243834e80f301e41db451790821d9a28ac06f121d144e22584451701141e6828cf90a5e086c68943e1894a0f8227ad3950d4d135e312833d012a134e3128fd9067a446c0fb84c50a5111b622680790fb21f147b8846c82b718640ad8f8d0d4511fe3539013089601e43f087c51ee20eda236c3b70a0d11ae10989b2884334341f78d1488230b4c4e84403945601bc5cd43e3974e01bc51c43cb8136501a1d7cdd124b90eb683b8b1886570cac77e43ab89fe034a1c5c46d140d0e065f6828e868b02244e142f582a227d2161c02f1665029e66080a700490a968b483bd07450a8e201826908090a8603789de853724e4037891a850b25cc037892684cf08144ce4255a64a389a11cc51d2035087604d8e3c84331b3441c4205865e277a0f8d1bd0de507561a290b6838b01bc4f1418980de27420a8c5df0631051e21d93c081cb01bc4f240d98d8e1a349558f9a818b01bc490408f80de27c203ec11302323022034c117188900be03789ec805b01bc4f74017888625d2002cc3f1b1a13d40168d8d005e30fc00b806f000a01a46af82851bd601f46f3821d0c7e2a9a03ec005005a01a45228d5e80d300bc00b806f005a30fc6c68205128a2a9455380051bca10dc07b8aa2800b00b46c6802f187e005c0378005191a014c034807d1bce0874553863f1bd6171c13c8577011e156c382814718d218cc20785b280fb01a40168d8d187e2ff400285711dd201f46f28069005a3634017801700de00145538aa5128a190421b812b1bd60544551407d84321082034cc3f191a014c6c6801700de357c102806901b2379a034cc3f1b1a357c102802f002e01bc0168c8d110a00142a780c50b8e15ac1f18ebd00fa09f411c8188805b363461f84f5005a37946c68de70c9200bc00b806f187e0ebc5c383cb12f62e7c03480e5172e10ac1bd8b8c81cb37946c68de70c92005c03780f514e62104684402d83f2039411182271b8a) (ReplayFast.packedGroup 6 0x3f0c4f840efa22a03bc0a3899c81df03bc18b833926ba1b6c0a382e304922184188851f03ed03be18b83390db6051c167824902b647740778495094a27a40c18451268e04fc03989e30ce61f820c1ca390202285a0b7c15b01dd051e0a3816f0672034a0b7c14702be034a0b1d1e3234d057e36d88a90db60c5c0ad86db02c603ba0adc31704924544a0e830a828f03ac00382e3059e051c24d807909b614143f087d9228e11f48aa864b14c9051e178800681df478475991de81d70cd427583171f121b5433f839481bf0e4c01840b7849247745db85091d1603440918bdc8063037c01880b709b62d8c3fc87df1e120cfa05bcb25006303ac05b8079006245f4526403181d602dc06f803100f22a0c47e8a87016e01e406f887b10f215142698a8a81d701e452a80b7816e3ff406f803101d645f40a38adb113223f426b807281d73ff407588c9118e134c5b240eb8de22d1a06fc8e900f701ec592807b016f12ec16e407b82be3ffc665403180622c9401884bb00f500c601887c702b500c60ad80eb016e01ec0188dab09d22c3c589814f01de459457c80df1169056e07580b700f63ffc0a38bd88283338415d8ce281d702dc03d88e9070502de075807b006202dc7fe87c70ba902de6d580eb016e01ca075c07b0062129c7fe8169020e01e423180eb028211bc24b87630fbe43d40c78803064e03741c28bbf21a20ee203dc2dd00f201ec53241419e123c8c7fb8ab5206d01ee01884e900f2118c23a807b22fa11fc52740ef900611b43f0407b80f236ac529403180f2056c018807b14d623742aa84d716fd01ee03d80310ff21f740ad831305ba105c44d84d715e500c60ad803101de3ffc5b388cd1196134a077c343006303bc3ef8f231e121f743ce8e731b5605bc03d849907ce1b2c80993170a5e19bc018814102be0aac830415f9b560daa0adc30500f60bdc4ae87f90fc23dc43e287df1e1213a426d815f1636056c039415f8ff21f74739906101ba053c3f08f710fbe3c2424c915f027e060c0af80b10d410c1603c8a5505ef01ec24c8305249a1f7c3f08f090f8a3dc417b807306622cf49a5915e866313a426d815b82b63dea17bc30500f6126492687dd1ce61f7c7918f090f3a05bc1f386cb229a45f4809852f006219bc83081410557425c17b82ab0f321cec681430580f20c14532415b88921614080849902b50c1603d849909d201e418287f922fa118c809852f0fc2293c3e28f710c3101ee24287c7090a23a4591848511d20cc4272807b1b562c4a03dc46300f613fc224847280f701ec4c244e580f229a42c88b0c80f70f9c47988f1270a126c0a79317176a14bc82e8031028201ea075d2c301d614ba242c48516ca1514242c48509ca05a42c48b7f08d22bca2c4c4751b562c5a242c4850aaa3ffc25dc169097515161988fff1645139603c8a6d08ea2a3225dc46915a9121616e807914ca11d624d852f156a4b0a238c6c709360eda234c47501dd106636a9150882f4a2c56a43e180f20f8452643f5889e2a021f0cad51ffe2b9a1d6cacb1ffe2ae21cac24906210e4e19a816487073ffc5b3436b80f229321a1c07914c90cfe7df8ae4866711246f2433180f2298a182c07907050b7603c8a54830301bc5964017889e005a0b6c439172d05ae524827282cf14042248589111905462c3867511b1053614b86d71b19052e8f88cfc828f2b9c8be8b66819f18dc6ca40858d2e408a03cc08500f209540a384ff00de052a042c151028e033c0378079028a03bc6d587e1116222cc4af8b19010a2cd41c9866d217205320a8c4ff019e01e40e0815104aa4c8a0a8c147028a033c037807901de36ac3ef807312be2c642278abb02a22cd436a831b0d06482448b8373211a2caa0a8c0ef0fc20514037839307ea19b40a6cb2b12123d6c1b985f11651051e03c8332823f0f840f840ff984233e408a8c5080f301e400780ff02f24f3445f811f00f20cfc1c2800f01fe05e41899151158d047e03c80ff001e05e48a88ab081ff01e419f8385279a16cc03c800f1fb201e49e6807302ce03bc3ef8f2315aa2b948c28ada816f03bc56a8ae508c6047c57240b3890a1a6476d4079816601e487480ef0fc23dc405b81450fb202cc03c814d158e46ac33684eb1f1102de059807921d22ac2059c079019e136c07787df0fc21f647b880b3028a36ac4ae8ab9063a08d459182db2356085c33692c51eb6129458e91a506e6111484640b380f202cc05b847119722b8c56a84db1e662ac419393f4816f2ac444a831d1e2902ce03c80cf15620c74059800711cd02ce4a7807322662a4203cc0cf01de1f847b8833b00f205e405980b7028a03fc16e896912a62b2418b8c1304924d7436e8a9b1232006c00688b70c5503fe07780b300f205e419d87dd15920c5c1248b6700e6246471780dd0206193c5a840b795ca02ce03c80ef0fc23dc43ef8f231e12033c26d80b3016e05141898fe303021ba405885d911de25244a98acb158e177c54740b7816601e407f8ae7016e18d40bc82ef067603bc3f487490fba3cc40c684db00de2b8c8369083066218343d1878b15620c5c6098249098a1b7472d828f1db603742528ad90b160a7439340b781de1f7c79185df0676129c0bc84fd15222ac418b8c130492059426289191cb649dc2328015001a054c74f86b52436))) (q (q (ReplayFast.packedGroup 6 0x19b40a68077016611c44fe849b258505364f4806b011a02cc08f8007029a0c9c87c866d1e4e27c20a6c00703720d9208fc9e9016627b44f88fc313a102ce3e3808d93d20514046892109b23cd43ef87e11e4601cc4ef844f0c3a461433689e5254a24247ad813f06e60a9c4f1408d811a27a203ac075133902364f689d122fa277a03bc007066e0592035c82500d602340dc807700f22a5a03bc9b300d7023400380b3104a0c5c1ac81b900ee00c410b800f070a4794389806b0d3605f412b814d052e047c0a883d3120247f448241519ff62c1a0a6c99512ae0c7c4cb40778166209418b8007029a248403b89df13de27a4365849b076e274433682d70d7630ec8e58212829b02cc412831713be27bc4f489d122fa27b2035cd8500d62d5a0a2c007072502ce4128007011a239c0dc407593e201d426c89ee8127001c95a408d904a024c54b8007011a26cc049c0070a0d0236407803080eb442c4ef406b85b22b7a02bc44507e9001e035805702a20b8c00380750012023401887c701a50236004880703f501d602b8151100e001c03582cf011a06bc04980751de2034c6d580b28127001c171816303f502364e2808c80eb015c0b78057100e27a403a8093027737f44f289f124d62672046c2cf00d60544171800700ae201c03a814d0062051409d808d12160d3a09dc057100e24341a7408d80d6054402b8807059e0b8c0038075029a00c40a28b1f02761294046834e828b05143c18b5709423d3c52f41638062069c5ac414d80d6054402b880703fd01d602b80d100ea17ec0a6935106ba2124138414d80ea17ec0a882310cb501d60a8805701a2201c03a831d0c0609cc1158004816746dc16e407580ae0544403800705c601ac03a835d06b606bc0598217055502ce06892fd09d213ec00787130e2a3c1c34d8699016611dc47b93c303ba3c2a03ac06b00ea00c402b815126fa201c00382e3059e047c0188b5916ae04ee33a88d9260a01ca03ac05702a201ac27480d125a6201c4ef8075029a0d3c09d414d80ea0b8c16789df000e003c15d83570e261a2c059813f13de058c403814d13d21c8c228834f13590aee8e0836282c7201c26c89e882a3015c40382bb02a1021618e808482a301ac0a88163042f00c4069416380d605440188a9702a2058c035803116b1058e007806b02a200c416788e91fb22c7c56f816316ad054602b815102df21441a74151812605bc09dc9ef13d204064ce84d926c5024e03589de80af2094049810102a204ec54b88bb117a085c5ac831d00ae034a10bc2e316ae0c7c003413b82a201ac167803100f20c740dc813b0e4905464f4810100d60b3c24d821705c6001c4f6885113be213c8be89ef063a17e427580570df223044f8866d0d0e054210bc0931365054636291db0fa6165c8a0410180d60b3c10b831d05e20b8c003810102a2034c95d83f282a336ac03c8b2322422952080c07309d624844ef814d13da27a40808e2313c61f743f084a51e621f640a8899d279a27c4366908f220e0cec17489e682a337f40a842f18576085a174c66d18d6477a15dc31d010a0ba210bc09300d6085c01882bb05c60da4003411f823e2de215dc031152d085e0358093136607fe171800703f7277c42a89ee830f15c405b414d89361284518409381260c740a68085894e13ac34192091efa25fc254808483070c7437092cf094e13ac34192091efa25fc042c6fb0df2477c010804d1c56132c30190f7026602120adc07901a5054649089f1109a01ca049c825012505360fc82e8823f2bb418f8b768127047c0a688e90126034a0a6c093023e034c08f809300d6003c7ec8151132e05345e84151801e3f64167815102b605345e7415b801e3f640ad82cf02c6053458341638cea13bc039415b829a2dd20a8c96d12ae264c0a88994823f27a4049c06b00620b3c0c1835706ba056c4ef892113de07e426c86cb10a2213c4f8849b00ee442c1db821718422674336813f023e024a0adc8e9001e26047ec803102b6277c4f689ef02c627544ec84392181060e0c1803113be24844f789d10d9613640fc82cf093601dc1db82170cda04fc16584a708ce3a7c6a14183830600c416789ef0062061c4f6919322f627420c3c03113bd060e0fc816f91d20ba20b1d3a50cea20b4997807282b724cc498892f12462c8448f84d91f663c84996406b866a01ac0b186d502b5058e19a806b062e1a7208ec0cd02924f8a06ec04d074102de06e80b703fe061a077c62f12c501ae0b18317066a09248ee906500d5037605b8c2903f630ba05bcc3703fe34a2035c0b700d6057c06940b793d201ae035833702f203bc18b8079049232f448c800d1c5e4ea406e8103016227bc24d93470fd21d2449089e70872047403b89b280d70c5c19a8249061647742b980ef02c6129c8f0815b176e155c33e86af06c640b48e181b9016e01ac46f416381de0ba20afc33902bd051e21b844f125503be18b80ef0946138c66281470daa05ba0a3c0ef198a0b8c18b816281df03bc874814705c627b40a389e901de051c0038183062e1a3a077c14705c627b4077814713d213ac36a88c12802051c1679193057626ac0b089a5222623b215dc4eb0daa2304a008147062e0b3c03989f102021b244f18327094a05ba077c147000e0b8c07782ab93da063e4f4818393de) (ReplayFast.packedGroup 6 0x85a10cc52703f2085e1fd8ee884130c841928315098e134422f82a283ab34a46c282b91af906d60da8d3d1ade31946e4809b047e3b3c8b141b5840a041c0ea82b91b6a36ec0da8d6c840b06f40a541fb83224b742938007064a099406d86671de63d6c98f41e382b6278201dcd3d007637220eacd231a8a06d46a74191800e0c941328e1b03aa036c0088007064a05945e6856d0ae204fc132825f064219b42ad881504260a2c193834103c601bc06981911481078e4128999136a270c4e08f29137507560088e1b0a9e001c192826504be0c840b292ef1cbe075418a84c702f2036c8f486b30367001c41281bb0365078623084a704a9075670d800706420c9413282fd01b647a4359845d09e2074e5fd8bf105722fe20dcc4d517e20b1c60341b5869a12da010cd05004233a20d9c007064a09941908beb1a0a33a427882b9060233f20d7c1f926b208520d3cd291a9619246a4418ba37a0be482241838316060c0d3842f08722f1a0d3c4e10317263c0c584370876262a0c5c98f1312113c5e0418397960fc42228bc282fb00440b2841a82f717e400440d989b2126406c416f99d233f41608d1882cb059400388b082cb01bc4274163a5fa00220afc26d0011054626291c8804700440e7912a80230044003c0070011007e1248008803309c400440118022008c00f8019116601bc3554145865a3fa2074d3cb19d100260a88ac3138e01bc55d814501d24bdc5648079001103a64e3806f15760514474807902a207841d680e880132ac40048a4682a305144e3806f157623a41d589c6828b209456189c700f2291c4e38ac722422ac209dc32f043241ca03ac07500ed0476104852282032e2c0378a1c81d701bc50d40df95ea0b6455240cf839e093a05aca4100de2662046d3b51b46383c3248e0680ff01fc6c88d990c72366a03fc07f0c8618f46cf407f819e364a03bccad0c82191c70540758c7e1924701406b85a20b544df4031824a078c03f4021858e3462004c16908d1001e018882515be00c40358021001220945ac807500d6001c44e808c80eb00c4412814500ea097403b89e8811b02cc018c06b0042002406f89d1028a01ac0108009006227bc046800700d60084004814500622724080408d80d60084003808d070a0c9c44e8009028a00c40af408d80d600840048145006220940fd4077a7f6297a03ac7c7004301d46fe80770042034a03bc02100ea27a40358007036a4a12010c145004202341f08076811b01d401093cd03160c9c4e88fed149901de4e88021811a01dc074808d016a01dc0108075063a3ffc11a8b22816b01dc04680b501d336ac16e40b5a242023203bc0750daa0c7403580070a32106419a80b48043023403a80071c8203a403c8021023a36ac0754021863a001c1b0832712fe13ac27d86cf0f024b3424081b30bfe01dc01088f7278606e405294250c5a174208ec30f16f903ae03c912114d903a60758074816b09240bd941f0daa13ac71d81a7023a074c4b29366811b01d40c189ed00ea0c74035808d035e0a9a046c0b500e603a409d8267011904ee05a807301d21a3403a919505b63f8409d899f040a1b22074c0b50d1a03a416d8f9313c5023616d86c9070e02344d140e9816a1a3403a831d00d6001c074808917ea228c1ef82db02a219b447689e482a313ac7b640e980ea126405a868d063a001c4d982db0b0e1aa488b8816816b4efc03a408d8892085a03ac08d00d601d403c816e80eb01d4046c08d0167209406989e880eb01d418b803113de01d4046831700620402046c08d104a2d640468075062e058a046c8e900d60cf404681af01d1023641280b3011a27a2059c075062e209401881fb00ea0c5c158407580d6001c1ea8074812726dc22189bc80f727e422189f480eb02cc03a809300f502ce0598075016a3c6406940b581be01d603a806b02ca06d44f4407580ea051404980b513f626bc51f926b144502d624d80b509364d1c3ef8f230fba054494582f513f1054624d93470fbe3c8c5128a3b230a27f205ac99f016a26aa03ac06b01a205940da8093028a01ec03a89d702a227dc51a8a2f13521da419781d5251613a41f98a27104e0af49a240758126051403d8074820304040be82df040a267a16fc10113f9063e1bd839a80f701ec06940b5816a26920bec9ef02bf2674a0989de816701ac0038361064e0d9c0da815f012602cc4ed899b13ae1b244ee415f831e057c05989ec82bf063c035800706ce06d40af817d16ad063e04980b300d6001c1b381b5031d0ac601889d082fb00c40fd40df800e037a077c17d01dd06ce9d98f8f0561021634b888a80d701ac04281b28577132c8b490088557277403c8b0a83ff24a403c898a837340248f341b383fe01ac15581b909fe06cc4ce8dfd01a506e6035831d000e239c0dc81fe855701ac15581451bfa209458f853f16b50aae0c688d703fd0a9e003835e842f1a3424c90af096220d20ffc007250a01aa0bec75b02f9069e9bd885c82fb15f45dd8441178d0596003836680d720940a2806b16b2058e01889ee82a3034c519414d85b627b2035c82500d5047e3218d88815b34b47aa885c80ef02b41f9406b80d60514018807711d2034a059c145042d01de035807705be2b7a046c1a715bd01de01880790372465a035c9e9000e01ac046811f21f2)) (q (ReplayFast.packedGroup 6 0x87474f840b01860d7414a80c11ad636846c7873d0e520c9210ec1a5065a034415d816100de0c7c03984ed020e0f9c1af824318be368410e80c0848707e4037810706c231c4060809b0e6a1034121923d0b7e384c1ac863286c3041c31d85c30c8a0d8463983cb01810d8608380f306c231bc64880c11d1249021b0c0f309fa088c8e5856b051241440cd8e6286bf35ac6bc86471ae9030e06884fd07ce102c268835d018635ac6bc86450c7635dc7f28d7a818701bc08380c10e6a103404d80c324ae37e21aec4d118be31c4322863b18de3f9463940c389a2041c27e80c1006a1cd439e8729064a030c7098e6306b315dc0798d670fda324a192c5471d8d0586003816102b62812127c2bb0df105860038079141a093c366816113e5093e1278e9f0649093e18f8007034a01e41ac8337065a072c127868314110d6619680d10576072c36886d30bba158474f824f003228243778219094e0b6c35c424f89322834039838b1406420421b883b107a1f3c7ab8503095e093c8ae89fe834b03cc003831f03960aec068825704961be40398335185a157c2ee804f08be0a8c1798f7d08a6004413e825505ce4b8a03fc07f144e10cc509407f889210dc50840778546069203ac07f00ea191403b431f81e60c44068812b06b23a7c18f419585b606521adc27d05e50d66117865a82ef329429440c9819205dc9d0435785462f5a023c047008204aa1a9c0790a510d3e03780791745033e0dd812c8013033c00440dd81ba00220b5c16b00110d0e1d0800885ef0bdc00440a7814e002219fd36900110cf6994800886530ca400442e985d20022171c2e300110cee6098008814b02940044339883a002219bcacd00110cd68d9800886631bb4004432f8c260022196d36b00110c961b78008854f0a9c004431f879200220b0c16100110c7696480088493092400441b38366002218dc5ef00110c5e2f6800884cb099400441db83b60022134c2690011098e131800884c30984004425f84be002212dc25b0011095e12b8008849b0934004424b84960022065c0cb00110c4e2f48008862317ec004427384e60022137c26f00110c3e3008008860b17fc00441dd83ba002217ec5f5001109ae1358008818f031c00440cd819a002215dc60300110346068800882e34054012413b82e204ea008c0110575033e00880ce81fb004407e42f7802216320f8c01103e1029e00880a685eb00441ed42f380221272178c01106a50a4e008829285d3004465342e380222f32170c01108f10b7e00886de85bb00441cf40a58022029216dc0111edd0b5e00886908563004494741f7802207da153c01123050a8e008905884e3004425e426d80223c3a133c0110a4109760088fb8849f00441ef424980224a7211ac0110b9d08660088fee842f004475d420980224022102c0111f4907860088f668393004472f41b9802220320dac0111cc106ce0088e2a835f004429c4025802200920b4c16923f506b60a4804d2349069e18d800883230b64599418b80e64d0c59a415d85ae0b8207aca6f00de2692049c3a50b6d02169bb8b85172a10cc5cf4051810a129c0284085834e0574003832504ca1afa028c011034e155c0b2867d00a2171c042853880a30574003832504ca0c840c880070642014434a90e280a30574003832504ca0c842f58301060601443b583fd17f62fc41628be480a3001c0d3867d0aae0574192826504be09a419092ef0c0a172c0d78d39098201442f58825036607040494051864220942f583010366056c0da87ad00ce0144049c18b1d990146092805080cf38bc766405182ca209402889910372123c0d680f500ce0e8c77a920b012626ea0dcc01109260f6c0ce8e56836b1b042488bd6836706ec90641af800e0c840ae832504ca17ac18081a708b2375427e81b2828306bc1798140835f327464f82b9192d069e0ae8007064a09944f54185830a26ca0c8c2f90bd505760c881a7094e057424486c082bb00440d781a7094e0644003832105de0c94132825f04d205944128f9d0d261a5c70d8bcd01b6075422f845d09e205746e98d3d05fa05e49078211036906be00881a7094e0644003832105de0c94132825f04d2059441286bb06e20574360845f09123dbc70d85c70392075417e8179037206d20d3c007064a09940d392dd25d606ba0efc5830136221a0dcc20d0436352a0d3c007064a09940d391e9035f386c06d41a78022001c1928601064205944238007064a09a413288250bde0c8436e81df0a4e13a40c8825f0bb218cc0d7866d0cca117c0ea840509a20c5419381b903c24ed40d382b91b7507862d483e30852136416a86e3175106e69718dd31a7a35bc6328dd91b9e084408c9216835f149c00383250bde09a4132860106421b740ef863309d20f9c0c8825f02ca036c17c8301026e06bc0dc83f703c205246e98dc9007600fc86741b980221b74293932b03722fea0efc4e906420f740ef830101b6117c20241918022001c192826902ca153c0c8856b0b8e483c29c82050c660f7427483fb0b421012102c011032215ac0b2854f0b8e14e400383210d321d420fdd39b26f225e20c8c19103f6199496e800706421b74192825f04120d04003832504ca064496e81fb104a086433283e70a4e085c1fd8e2d08be0e9401d8205011206ec9a842178a4e) (ReplayFast.packedGroup 6 0x5c016807b000e015c05980a502ee24f41888942816701bc227843901660c4451440b3887203aa052c08500f620940ff8057002e01bc03d814700f60c4400b806f125d015e03d803b04be209400380571c8a040c1478423068203bc0bd832080af021400b802d00f600ec05281932716015c49e40a58166021600b802d00f600ec0038085014a11140678e450535033e052842b088a005c037807b1255029600b806f00f600bc0428017005a01bc4128447085e01cc51390031351021600b806f00f6209404280a50882284a052c07b002e2094042806f125902160038445087a0a1200bc085000e209401d807b002e0bf4189817b019e059441280a4819f001c222895e810b001c412803b00f6005c1888b8b12ea144c21c8b89200602ca00bc085002e07ea042c08512f2111c0394085888a110c4bd4017810a033c9c580171719033e0b0816d12f502160398b8b2716058203dc03b02ca2094003807b010a03640678b8b061e0c6c052ca050642029406940cf80f6021406c803b04be001c01680ce810b01ec01d8825000e0f9c042806f005a037c039842d087e038c0798a271cca284a071c825029e4b5453c40df810a00b403d803b04be001c0bd80cf904a0c842fb84b2810b01ec01d825f04d22094003808504062e1407b843f025601cc07b828d084a15ec067865904521f42067c165104a038c067408580f600ec4128007010a01cc21692d51729021603d803b0bb22094003817b1746021432c40cf81a62812042c0c9104a15fc2d585af174219d406f935480f701ec042807280f7097c01d800700f60c842fb8269104a02cc21580e701ee033a073c181140600b44d340b38622001c07a802d165502961028814810b001c03d803b04d20324412863500a202949cc8085016603cc4128295024a345c3208cf88167001c0d240a5819201ec31a8051000e0c8401d8269043a4bbc07b812b01ce089492c407b8076059400381a70576029412184430892087413680f71cca283a01dc269000e18340b3803b0c4e02cc0c780fb034e0aec121844f04da24a407b807b025509b6037807916d22e4c7ff80f480f7112403d8a0f1402289419580890b6103ee0c780b30076189c12f826902ca03244128007064201cc028844f089209b407b812d025606ec1a080fb1c5e00c4172426d8c4e2094003828504da0a6c0168975061e0f74299426da27207fa0c9c193089e112c53d4193927611244a1418f8166001c0b3803b01b2034c4128321020228141ee802d032612ca06cc825000e0aec08040b382ce02cc01d8627151100ee0b3803b031e090c412800700e61884294816505fa001c19081c904be1764136842b086210e406c8b9317222e0436384f505ee2e3a06cc32101922094037802d144628945078929134a03641a081791442071c598848c84db001c201826d01d62e22136c26d055701bc4f3426d82ca20940038203173a1b1c17b84f51731090e0bd8072831f001c0c7821d8c6a110c21b80eb0439063e412810101a610b4513403b862201cc0b385c7062218cc15d800704d2032401d828704da04ac155818f04850aae412808484db05dc03fc341064100ee0b38825000e00ec0b0806f00fe171c18886330aea15ac13684ad078d09b615d90ef1eb505de4128161005a05142278437127d00ee188825f02ce171c1c086330aee15d42b588250576001c1f3826504d203cc0bb818f04da00ec14ac1bb026100ee1d2800701120f041768255042a00ea136c0c904860f3a0b0c161172a10ec4bc4161889e10dc4bb414582c210ec0a24085810a01bc03f414f829e10b40b0421da70610dc5c441678c4a18c42e380c9104a001c10e830f060a155c2a78167071e060c1e6824381120bb4028421d8c4a18c4003821d00e62094597843716590876318862502ca0bc4412802d00e62eb452f41a5825602241724177904a02140168073104a05dc0b0843314f105de224843714ed059e18783050b4a0e3a0b0c825150a00b45ca414f904a29fc0168b8a828b20944a0802d12f1023e07480c8805b00b477f80c880d701bc035402f904a24b2016c2a10a2a00b406482d3028a023a016c02d0696145c0a783270db63f3c017402d834e00b20a7c0c90936053c169914881cf0a3417d829081c7188c13683a68193001c0c48ad68187256c624810918b901661e889e0808f011c03c8058808f0c7c03980470c1a2af41d989e6808f001c4f0804700b3001c0bb4047863e01cc07180590d8e03cc0e580c3086e011c79a87dd1e621c24193841113cd030e18f8073018603cc1f380d1020e06347038c8f18da365c09585690db21df40b08e00818703cc0688d9702560a5404489b280b303cc18f8073194a001c0618a3501ce28b421b8059143203446cb812b052a0d1202ccca5146a0c7c03980070186038c0738a2d086e13640798107039606341f383910a021f743e68415097203440d2805902ce368c19885d313860c8406481db06ad069651a84d90a021f843e287df1e46125c1558fb10dce1ba451e866d0c8a0ec41b9890882c31f044478d6281cf329451a83dd1ebe064c50c83210665038e65280c3000e0d3c4f7405998be368c64280c101321cd439f80e701c6103c02c86330aee3562061cca5063e01cc0d284ed0dc2041c27e83e702c201bc15d80d1065a)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc44d6404585a63eb44f6402984fe0d6a00ec0c9104a001c052801d034e04a476a82650192029400e81a702523b540e986ef0dea001c0b2882506a600a40228e1d03aa0a8c03581f90446117c22b81c304d245a41d28e2c80d72094003835308d500a6412800706a611ac014806b0192029400e81a702523b540e98007046600fc0a4882501920d4c09f857f026a062c11183b50486371a035c0c9014a00740948825000e0d4c2a881650ae201ac0fc867f08be06bc088823904460e9413441118192029400e81a702523b540ea81d30dde1bd400580070156088c0e1406b8ae21bbc00581651dce093412e4029904a0324003801d014a04a41a986e1001600a410381d700d60b6408842079bae35bc632809b0b86081c22f8dc88053002c0fc80a50252001c02c8d3d1bae35bc63285490052117c94c4129803a069c05281290191075e064882500d6044a0c5c6ef0dea15440b281d7061a081200ec07b0192007406d82ff014a002c765826e803b02942a8845f21ce3a44344845d04da03240e980a50016001c0c5801d03f202ac0ea8255038718d40058d3d1b9216040e183e725321dbc70b878d2475062e00380c9074a16bc0c5821304d109b600380a521de117c8788ee7074a07e412a82699a7a20fc6e44265837601c2052c0c913d602a42a880a51d21097e2a98ebe81573874055826e84870c9c064834902b6088c4f087b313d908fe0a991de84470b4c4f04207806a151c1f78e84821b2094086420380de00b44ce41ff805a27820fdc2ab1405018e03190f2837f13dc0df41df840a075e1f48710815702ac73441d1904a0d4a0d4c00705ce1a0c0d441b780e603860708da11b4618e46cb41a9800e069202accf91a2a344c6758055184106960d1807b0352002c0d2833c835320942af9307009600241a081c7029106960d1807b104a3b24172813317ae00220d1c00705cd06764f580c883272a9403789ba8323072c0e7815e81fb03f420f418f840a1c420c5c06b03222a52089c113154904ee5548aab148204ec54e418984fa432a0b3c5d30b8e057a062c0c5000e257a02ac05502cd014e920810f00a62ffc3c34181830204dc0c1cd2d0191060642e80c881df060c73280ee82ef060c5f3416d8312274a03fc07f0391059e10382cc82c31a5c0eb414fa5ea09aa03fc52b00fd01960e680648297074433281ae828f081c3ab40a789120b8203fc5270a3618a202dc05b004501f62048cf518ee043c60f406980d23104053807d182901a603f8068828b001c0db41418576101a089c0791369019604f8065004904465048079174101f64ad807c821b2cbc03c89e081f725e403c892481eb20940e040d9800e2cca052c1a72765002606c8073001202940058d131a2a03ae3228cf881cf20945028a0d08e2282a071c82500de00b4259853508e226ba06cc0090016059433e8685130d00262d686b50b3602940058165000e0024332847b1c820c846828beb1a2a0f4416f818a80e3052c68240098b5a166c35985a7014a002c0b2800700e2117c904867d08ba0c8410c80090652422c0398cf917d6345472c93d680e3001c35a80a503f2002c064814104ae472c1118f7d06420bbc06c80711a0903666508c1b1932036464d40e181c219043238e1281c3381406fc63b1c0d036602a8308814b001c05240cf874a0242061c1e10e3102ce08c80330a9a0fac0e18edd0ee601bc39d80c0815f0ea42a0874c815317ac06440a782260434606407f8222030a034cc49023601a202bd24b1c31005e4cc802d1369002e00582bb002e097c1328269000e0c8417780a9015e01fc053800b061e0aec18883e7002e099402b8d490d6a1a24070845f03f22982057c00b05760c441f3801704be0994134800706420bbc180830300e6300c6a48c6d1aea365c1fe803301361f9c6fa87850f0e1dc439d81c3052e02fa054cd4918da35d46cb81df1c0101fe00582bb062201fa053c00b06360c3c15d801704be09940b280c91a92300c66b82cb057e38246db902d0cca3a440ca82e316c215d42bd828a8017002c00b80071a22029641281ba810b072418a4057a2f20322028cdf31a8a0b046da403b8192004e0d18ce88017005c688805704be001c005801325de00ec042816501920c840288341062a41fc14481c905ca0b9c2ab85f2810b05e4190407f80a2032201dc0f3005f2094013c0070381004e02b800700fe0bf4005805704be001c0b28825064205e418a86dd118617dc0e0400b80ae209400383210682002c96e802e8017001c12f805700760c84181817909fa002c01384d480170d04042831302ca001c1f280130016006c0548ecd05ae0a2405385f305cd02163138678807700ec03c8017000e01646e7407b800e0c8202bc30502ca0bc40d3803b00f2005c0648007076a4d844f0403b904a00c60038528804f20941a08179000e4f9c0aa81c704be09a40b284c3098a0c547668027051e0a240d488a7015e2f7c018812a804f001c4128341038e05e49f382ef002e097c132826902ca03240ce8413004e343c6768c4f19ca152c04d823f058e1e14680877105ca07e470c402f838e0aca00bc825000e021402b8101005e015c00b802d00f600ec4128007062201cc226843b014a05149c58a78814b01bc4129089144d00be02b801700de01ec0174057810a) (ReplayFast.packedGroup 6 0x1e9c1ec81730bc2047426e84be806b00040168c650192314c16282b918962dbc630402d800e03240168045006a4d3c01d812701d100ee01d866516c200b402281270242041c0258d1118f233e41768225046233ac68986491b51011601d804500ab19945b0804b05cd011601680f5269e00d4047403b807603d40648035005a4d3c009403b805a4d3c01a8127007500b6003802c806b00d40d1403f824e03d201ac007035200fc01a802d1d9224440088133094e1a5435c8493077a018a016c2e5002e08ac016403589f60042000c01701620004016c00b04dd000605880412396002c00081e725a23a7c29d802d0136011401a810700d6015c42f805480d7041c04d8e0d1bf202f4702405780ae363a01ac00701ea00b48e580410016000474f81e70a76011401a40558b86002c06087390e7a1ee439485e300d608d201accf91a2a344c68685c30c8a00d41f780d6808b00b404d80410002079c29d8e9f25a202c400580072396011402a808b1a2a02440758084812300b4020800b00023a7c0f3853b008a022c68a85c3000e015404d86e11cf21792045c045005d0216037800b000e005c064882506420bbc12381571c2a0d3c03c82430cea2e8202ac06f104a02e407d81bd0841011601680410002079c29d8e9f0162002c8e58107008a217c04d800b00aa08d401a80bf0e721ee41bc406b8c8a3a7470840558136002c05880171b42363c11985c3006a0bbc05f807b0e7a1b843bc40458162472c003800b00023a7c037865b080e217c5c6402d80023a7c8e5802d002e35ac6bb800b1af219146b98007016235d432d84070b7202ba000c00b2396005c11080011aee35e46b58d530c8a175c63e8cef024a00ba016c017001635e41f68d74800302c41158045044207e400591cb000200b46ce8d591b42159c2e180550a7a01ac0ec402d8002472c6ce800b1b42190c6cb4001816208ac02281f92396002c042808b00ea000401686450c923812016c00b000e026c70685c32336041c07a8d128003002c04d806f005a0d3414c80911c1a3e8c3c287870e421cec0f580010175024632285671be207bc1438c928117002c8e5865b00e50216005809b016208ac0228221239635946b386450a7a170c02a914300d7170c1f383ed1d0e0e947008d63028e365a02ad1cb019207e4110871d1b1e37dc6b0853d1f461e1420687f50f16047416a829c808b005c6c28d6f001609bc6eb91cb1ba619140228e9f0e3a3722022cdd70a7a19142e181f9044235742b3814706da0e941f38e87253100861158376802f04d400b802102ca0a4a010c017000e043400b815b13e204d40d382a1002e056c06480070022011200bc135034e095c0058007002e13ac01081a90dee1b4415b8054804304d400b81a70042209400381bb04ae08f40648e41003a337c035813b04762a6409b8264804304d400581650d9e47fc343824d03bd005e0428135034e095c00393b3002e0b9c0104085800e20940dd8257011d015e01a877b1d0202ea019c03300ad019e0ad89b280c708c404840478376011c0e04055819220940dd816e80970e1400840218192036c4f582ff1ea9005e0038011070a003c0c440118012129c010807b1efa1a0c0d680111c5e0c9c275800b0dee1b4436986c51c820b3c00b806f02fa1a2c79689f08023008403d84eb0d06002c37b86d10da63df4904804d094e23dc72080110012059402580551c2e09c4172817d038609ba02ac0f30011012e4128f428043002441280211e860084004801700de243c0798103018a07ec21c8d1080430024005817902ca20945eb8341003e471c0aa88a702220cfc137828f17be15dc0ed85f303ba019c04240118012004403d800b0042011c068833c8043209400b8009002201ec25381650382012c010815307a234140d291c7084e104a025c82500220292010c01100f605e4352816509d2029c25384fd0d7a477c7ad81ab047e0b94183859b05ba018a008c6a509d2129c27e81650d0608fc19b86d3041200440ca85790aea058200bc1e30013022c0048017104a06ec064828900f60bbc0258ce90042328c16580e301cd012e0058d151d3e3a8c12b8d0d18a233bc67c81d7052e081a004c8250376032434f80d30096328c005800903b634643a592a50592429402a8d0481a720940dd80c901a6002400940d3904a06ec67481f9094e03241228d0d001600242c08d1502de0fbc7658c508117129c41281bb01920a1409f829503f2034c0258ce9048a34340058581107e345421e83ef0115012e41281bb0c1604dc67e800902b2032434f8d19057a34140258055843e08ac02a4295850a0084452941104d1008641281bb051203240108ff3034a0992010c8250376032417280208513129c064868309d648248f08e9f02dd0a1641281bb231a0322025c04b10f909b6293851f04123ada134c2e50d750976341807a848b117c22d91e102dd03ae0758d12848741dc0ad4157904a06f40ab423998e2191463742359bf219146fb42339b42317c6c78d6b040f00d404d93dd07de220a0ebcd0d048a34520eac3530769074e26392248387077416d418b8aa208d20a4c67f0d0e06ba08fc1490c8e047a0a4cde30c8a361a042c217010904d600f807a825341043ff41118246031c06682f2814b2f5c03d406b805a01bc064899f1362)) (q (ReplayFast.packedGroup 6 0x14c418980ef00e6003400d810d01ea131c2008077013201ec059828f01ee138c08441138a1a14449784099801a00540a98099000903d605285c90b9603d403d84fd235d03d605280bf062603bc086828f024603dc07980b300e6143c07a8109816a37ba03bc5310182049c147807700f5026607981b10131040618980a481eb034405f40ef814a172405f80ef01ea128c27b84e3072d03d618d80a481df029418d80a50626043407a80ef003903d605f80a506260014060c31b005502ee64a8c731ad248d499980c0816b02ec05a842d010b02140378a2681bf30cc62d8109190102ae24393da8123024432386390155024606f809081330c1c0b840339ac631b46478dcf1bea352404c854d03fa00ca071c0d325e602fa041c083006903761cc8034808f068c03a4007800e011a06ac00702d902ee003821c80b3001c02c40b5800e0402059c007075d02c60038254815f001c0d040a7800e0ed204ec007038d026e00381ba8117001c1724085800e2e5203fc00705d501ee003834880cf001c5974063829602a202bc20b046e04d2029c3111306052c22f805280ab04741ff80ec80a70354064404b8986133c057403b800e0b0a01cc00700ad00d60e28007165100b600389e113de0ed402c83510f561ebc7918f571e6a287418c8a34800709440168085000600ec41280f5006a00e4033403b8006167c0b28593005a00ec06980bf0b9a06bc2d580c90c6a00f401c808b003a029c05980bb01ba19f403f809c8077000c042802d0076012c01cc03d014e083401c404b800e01bc2d580b1153e2a84412800709be01bc0c98113087a125c0b480b48077021409a804b005a000c06482d1007300ec031807503ca00e2025c00713c1000e00380550622021401686350d3e026c01e8017014e08440c9807b0096000c0298627003a48ac03784f28137001c02a816505d2021425582e50d810156016869f00a902162d681f9005a059431a869f014e00f400b805505fa01ec025800300a60dc4461407f85960212001c5431d5a1fc43f9840d0ede48f4001904680f7150c130808b0b0608043ba80390f4e09e4756805280ab005c0538543007a18d4052865304f209fc01c856500f500b60168165094e01542d6859f0b26038c74f88a5049a119c33e81ae80ab0594016865306e2261c24f81dd028500b641282fd096a096c0168054806b001c01a4055827e0322016c00704a2059431a81f9007a022c01681210096041c03f80f303aa026c909829f00f60154029878b0fda0a0c01c4143800e09a203fc341003e01fc07d402d800e00b209fc00702ba0b9403a413b800e048209ac007030904ce0038b2a80830104002412998022d6a000c00104d9047e000811e82430004326411d80020642088c001030104360008166812f000404b40ad800202b2081c001066903ee000833a81eb000419740ed8002058a06ec00101b903ae000816a81d300041a140e780020962071c0010671036e000891281b300040a740198002006206bc00104cd035600093c881a7000413940bf800209aa05ec001036902ee0008de08173000437f40af80021bf2055c0011b15029e0008d42814b00040af409d8002333a048c0011b0d023e000830a811700046344085800237b203dc001191901d60008dc480e301d43a3406b8002341a031c00117f9015e15489de80ab00046ef4053800237aa025c0011ae10116000824e807f000415d815e807b00046c6403b8002094c6c640398002357a01bc0011bd100d60de8008805b0704004401d8002379200bc0011bcd004600086f8801700040c1400980023422002c00500030024003800100960d1c0084001805a001c064822300120634005801d0002005c0d18dd7187635bc0798d8519120274029402d800e0744004c007005a002401a8f1b064100d6003802d0012002c0d3825d23fd00b6003802d006a080c4d04035800e07fc016c06f000e295c0168007028500b603780d8803b001c07a8001184200746288cf9022a031200ec007104a070400e82630192004c906805501d1007641281c10002032447b8ecb1c2e098c1f3933f19d205bc2c0845f1a190006064802d000e000401a801d007e3b2c038401d806a000401680c9003a049c906401d803a001c01d401d819200d401685eb13d6002c0008017007235bc69e8dd71992170c01b801d056a01ec00a86ef008a07e480f401d801600b46eb8d85006a34f400b8d6f000e0bbc17c804b003a1c1c6e987850422410a01cc00b006a032401c8d4d058a336a01cc0c9006a00b42f58007002e015c6918d2900720c8417782f91a8a012c1a6801d0e0e352c206821b0d8500e601a8caf0002005c69180c9005a27ac2f5800b007a1b8437a86ef12e202ac06a83e707f2351c01c8547064a1fec3ff840d0f7249041ba80ed18f5015e01a80c9005a27ac00b82c5196e32d410685c300ae01ec377804480af03241628cb7041a005c65a8035005a17ac00382ef05f2334c025834d003a1c1c66c840d0d8501162a480c9006a00b42f589eb0016000401e86e10dea25c405580d507ce0fe42f28bef025100ee27e81be806b098c000c007005a000400b80c917c22f8c62b8c65006a01048e58c5f18de002c63882390076315411092d10d7607a201dc53d0b86086c2b381ed0efe0db492b82410e52) (ReplayFast.packedGroup 6 0x6c0fa81f3000e02fc02780c7104a494403e404f812207340d7802500ca0ab4027406580f607840c740398092010c05f827700d1004e0478007003604d40fa80750026007c1308071044e01b2009c09102820a3c04f8065246e048c01c814b0026032203ac007017e007c13b8069044a01b606d80c8805b02240454021811e07340488007003604d40fa81f3035e01b41408275068e0d0405280bf02821764024817f01ba0084063802d0cc601e2016c28104ea02fc0248091028205fc06e84fd010a00b403a4079839a07d40d78669001600b61128078804301240bf80e9000e006c0e684fd246e00941f280b902ea008404c845b09aa0824016409982fe03a423284eb0059008622f802080db0244003801b039a07d40d780b300da199404c8049008602c204cc1f3039a009422f904480db02cc0fa8091000e006c0e681af014e03ec050806d00860894927819c80db001c048801b039a07d40d780a7014202cc0f980af00da026402480b1817e09dc060808a813307340f88099016102ce07c824b051d02c60e682f301e609dc91b80be80db07340038141022a092c13b806c815f03ec0488007015e089c0ce804d249e05fc1258140815f03ec04884fd00e20abc006817507fa05fa053c0070cd2198c050c0510191023e0e68091000e006c193808f026a07d40508011039203ea047c08f03ea04d2047c327039a0244003801b035e028409a81f30166007c04781c9055a035c05f40a1840a030a048c5590aa601c2042c049246e02847a2407588b2116c0ce40018aba00040bf404f842e02f2003c825000d00a608c812e804305d40a9813d1c5e0d049d940078ac2001c010802900e9001e066804f01a215840e580c500d2001c05782b10009013e74f80cd009e15840bf8089000a043c32d84b5025d02066018bf70c823012037c069012e0342033c08301e6031c18381270102009202cc1210011012e0468072807f019c05d403380ce00ca016c067005900de033814c8053019c02c401180ce029a000c2bb0002012c08e40018022000430f82bb006e0424014403781a2209400c811a8053188403840018022209427682bb02ca00dc000833700de074c05885e702a203941c485610aa6032c080803f00e219540148045803249440354037857600dc32d8010806f05942a880e6803310d404240118576004403380450076035403982bb003204d416c80370aa2204c03f80908033019c02280d5029a006415d8037806e01ca00cc2bb003201cc081822d046200fc070827f012d040e03982bb02ca024408f81028033019c02280d500e60aec06880e5026201bc00c80d3024a013c034827f00e2139c0a680918122360a092c06701aa034c38591cb029a35fa08dc02700d5011634180448233009c07f40e78412040a066c0270011019e412806681730494095850b018e0334151408381e604aa036c2a31c5e06e4041806c80f3025c07380f9246d01be26184cf0171019e03380790275019e0378066810b112c04240d78092035a05ac06b023202d408d80c48027004c09b816e828715ac0494141814a0ffc05f4119981630740628119183d02d605a80c48147028c91b413f80ba033a03ec07d024d00e6685808f007104ce0438081037104c6068814081cb034408e40dd81ba1092036c2a3004a0394036412f81160314079809a820f041c5704105820e0412013c107004d04b60838144818b04c4062412b825a0312093c12f0189021e04380c481130224062408181020312068c0d10189048e09180c481ef03dc06240f381e60312092c1b1018903c607880c4818f031c06240cd819a0312090c125018900a60e78028823f198c0c5411d85760c8a08bc3a50b7500d61bd8034822b0dfc01a4113877e00d2043c0870069043e2d78034821b16ac01a4089811200d2085c59d006904262ca803482030df401a40f58b3200d2077c3c5006903ae1e180348103020401a40e9894a00d2072c39d0069037e07281328183037c060810f022a311a060cc1102163062058c209036602e201bc11f006d01a6034808b82560312017c02f1b96030407480b1024e04d40458cde816300bc05880d281d3030409a802f1b96409402f89111efa01fc10a40c1816200bc02180eb09d602c4017804301120e3482680e90a3e2d3c09380c902de0adc00940b196760eec275802f01821a0c07780b100e903be34181a2818303bc252846502ca05ec18283170346022c04480c106aa0652077c4a523c2002a060c4f70992132c26684f924de05da017ce870ac2010c060802f0011030604481e6816b30741eb8117189902660cb8199033606e200dc24d0035018e2cb85a300c6044200dc10d00360a3429285310a5a0294153807301322fcc0464099814a14c42968525054e2094002401b814a006c2e4810d017e030404c805705021c5204cc5250a6202fc07780f70246029429682a700e606cc171811300ed006e077810d0a6202fc00d809925f2092204cc0ef020201cc00d80a50b96043429685310a4a147405f8135104a02642db929305c6092405a925f1882365c1078d4881330434046401b814a14b42988525002a003418980730036085c04c8e9705c613dc27c80b51805026607780a50b96043483180bf014a1004189807309c602d400e4077816a344200dc0a5017e))) (q (q (ReplayFast.packedGroup 5 0x360068011800a209400081f9000e004408b83110026034a008c005000207e404880110b6a0c4432b401181d6001c0c38000800b20940038001000a004400a80b7012200040028011000e006c02a82db094e07e40758019035e164c09f808100e50066293800301250056003814103f209dc00a805f019e03aa00ac069002703340684011800a024400081f9000e006c0bf80f5021a00440e682db00e614dc040825e8023372c000800f800e02da002c001000e010c002400d8002001c6e58186800b00e405b40018122003c04a81f7002604d4003801b0122003c145809505220c7400f80010022114c22c8015001a2094002817f0216043c0a4807311f60382002c0530009005600f8013026a001c00d8091001e0a2c04a8291063a000412588250522025414580210826008c07e801501e2011401a4011802604d4003801b0122003c145809505220c7400f8001049600440148ed1004a044c0108413004603f404d801901e100a60268413004603f4078812d1cea005401a8019803201aa012c24b1eba3b4400a8021809200a200ac413004603c4928923701fd0046003801b0122004c007828b012a0a4418e8135003e0004125800d002200540bf8113021e119403984eb0c0a038200aced1002a13a42328483013a026c82580b5020a0342008c1370192004402840018086372c075823100b6000405680c88003008400080250b3643ba012c1af07f61682010c11108be018a00fc013001e0a2c0388261000e015c0488659005600bc071400f801e004c00381350042009400f814101a209ec04b401f80420094024800700ae02440bf810f003e0a34079809f246d007e039801f01c100860488007005a372c01780210cb2038a016c04309fa0244003801b02820154844824b054600ac118804f22d201840d782f50cc2199c005402b80e20c440254025800e034c00f80be801f004c0038135001e00940a0827b00dd0096003800f00ae0244012827b003e01a4024817f021e06da012c057012202fc1468049013e05fc91b810f024603dc0398e7500ed007e130827b00d1003e0488007008600ac05f827b001e05fc016812d27a9003e003802b017e007c12580ed01a6024400d831100e6023401293c300f613ec00783fc804b08c402784e90086119403d84fb040a017401280a9027245a40a5402b8122001c00d802102820ffc00f8071046200ac027c45308aa0672015c03500aa010c03d80d109f6081402e81068043010c048817f00560224051828c80270244003801b0072004c13a80a5028205fc01080eb005e19643024021800e00e40098021026a0a04003803904ea) (ReplayFast.packedGroup 3 0x3c05f824b104a03b400383110a9e04bc09d82a3001603cc13e81430265002e068800f017e092c0768011104a04d409d82a309fa04bc003854f06360b6c84482130d6e002c15282f4802304d40078825000e0c44068854f025e04ec04384fd01e6020c04981430ae20a440cf91690d6e084a007c007104a0c440208007001e034412d80d8801f0344412822f025d001e0688007080d003616d856d0b69002e02e8ed70115001e00380d2800b03cca018291033e019a000c00100961964000c00103f20244003801b000a00446e5800d001e07340d7800b0026122c055401383f23b9403f8bda8017199c330807f0015)) (q (ReplayFast.packedGroup 2 0x153c068831b062203b40398825001600040068ee9022e204c2b78571010204bc09d808701de0014249400183f220940038311001601cc068854f07ce04bc1178231011208a461585630ad615bc000904b0fde3c4c02c8033007e1124094400b80162094068812f0462001c076831b07f60862005c01101a2) (q (ReplayFast.packedGroup 1 0xa000c00101bd000e00180c90d3e00dc0234003800600ea000c8250001000e0018072800300240138001000e0c44039803d002e192400e4001800e) (ReplayFast.packedGroup 0 0x104a0004018801d0886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28701 : (runProg 6 (evenMask 217) (s28701,get4 s28701 0) p28701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h90 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s28701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R Z5149 u78 78),Z993,Z993⟩,⟨Z1989,(R (R (R Z6669 u64 64) u104 104) u128 128),Z1989,Z1989⟩,⟨Z2779,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z174,(R Z4264 u90 90),Z174,Z174⟩,⟨(R u87 Z1191 87),Z5288,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2227 107),(R Z7110 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2983⟩,⟨⟨(R u87 Z345 87),Z4648,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1498,(R Z5635 u90 90),Z1498,Z1498⟩,⟨(R Z2456 u64 64),(R (R Z7356 u16 16) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4871,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u106 Z1771 106),Z5753,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2633,(R Z7647 u88 88),Z2633,Z2633⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z5169 u78 78),Z1018,Z1018⟩,⟨(R Z2044 u104 104),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z225 65),(R Z4440 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1225 u22 22) u23 23),Z5374,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7184 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3067⟩,⟨⟨Z380,(R (R (R Z4756 u27 27) u78 78) u91 91),Z380,Z380⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R Z5659 u27 27) u91 91),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u113 Z2509 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩,⟨⟨Z758,(R Z5063 u78 78),Z758,Z758⟩,⟨(R u107 Z1828 107),Z5780,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2666,Z2666⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3926 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5198,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2062,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2062,Z2062⟩,Z2850⟩,⟨⟨(R Z271 u22 22),(R (R Z4498 u27 27) u91 91),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1316,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1316,Z1316⟩,⟨(R u109 Z2313 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u12 Z460 12),Z4779,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u87 Z1612 87),(R (R Z5680 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2525 49),(R Z7459 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3385⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z5086 u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1878,Z5818,Z1878,Z1878⟩,⟨(R u49 Z2682 49),(R Z7734 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4180 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,(R (R Z5254 u27 27) u91 91),Z1131,Z1131⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z6991 u64 64) u128 128),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z318,Z4572,Z318,Z318⟩,⟨(R u12 Z1433 12),(R (R (R Z5594 u27 27) u90 90) u91 91),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2339 45),(R Z7296 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3158⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4841 u27 27) u91 91),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z5704 u27 27) u91 91),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5128 u27 27) u78 78) u91 91),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1925 109),(R (R Z6097 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2756 u22 22),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z5154 u78 78),Z998,Z998⟩,⟨(R Z1993 u104 104),Z6713,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2783,(R (R (R Z7842 u64 64) u104 104) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z186,Z4308,Z186,Z186⟩,⟨(R (R u87 Z1195 87) u88 88),Z5308,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2236 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z354,Z4698,Z354,Z354⟩,⟨Z1507,(R Z5645 u90 90),Z1507,Z1507⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z696 u30 30),Z4876,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1776,Z5761,Z1776,Z1776⟩,⟨Z2647,(R (R Z7655 u30 30) u88 88),Z2647,Z2647⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5174 u78 78),Z1025,Z1025⟩,⟨Z2050,(R (R Z6792 u64 64) u128 128),Z2050,Z2050⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z233 65),(R Z4464 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,Z5379,Z1260,Z1260⟩,⟨(R u107 Z2273 107),(R Z7193 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z400 u88 88),(R Z4760 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1575,(R (R Z5663 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3328⟩,⟨⟨Z774,(R Z5068 u78 78),Z774,Z774⟩,⟨Z1849,Z5785,Z1849,Z1849⟩,⟨Z2670,(R Z7691 u104 104),Z2670,Z2670⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1070 87),(R Z5211 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2066,(R Z6895 u104 104),Z2066,Z2066⟩,Z2859⟩,⟨⟨Z277,(R (R Z4504 u27 27) u91 91),Z277,Z277⟩,⟨Z1323,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z4801 u22 22) u27 27) u91 91),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1621 u91 91),(R (R Z5685 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2529 49),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5091 u22 22) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1885 u104 104),Z5830,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2712 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4205 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,Z5265,Z1141,Z1141⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,Z4592,Z328,Z328⟩,⟨(R (R (R Z1463 u76 76) u90 90) u91 91),(R Z5600 u90 90),(R (R (R Z1463 u76 76) u90 90) u91 91),(R (R (R Z1463 u76 76) u90 90) u91 91)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4847 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1678,Z5709,Z1678,Z1678⟩,⟨(R u49 Z2588 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3465⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1955,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1955,Z1955⟩,⟨Z2764,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2764,Z2764⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5158 u78 78),Z1002,Z1002⟩,⟨Z2006,Z6723,Z2006,Z2006⟩,⟨Z2795,(R (R Z7848 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z191 u76 76),(R Z4352 u22 22),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5340 u27 27) u90 90) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2240 107),(R (R Z7166 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z360,Z4714,Z360,Z360⟩,⟨Z1516,(R Z5649 u90 90),Z1516,Z1516⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z747 u16 16),Z4885,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),Z5766,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2652,(R (R Z7673 u88 88) u104 104),Z2652,Z2652⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R Z5184 u78 78),Z1035,Z1035⟩,⟨Z2054,(R (R Z6820 u30 30) u88 88),Z2054,Z2054⟩,(R u87 Z2833 87)⟩,⟨⟨Z247,(R (R Z4474 u27 27) u91 91),Z247,Z247⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R (R Z5431 u22 22) u27 27) u90 90) u91 91),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u45 Z2300 45),(R Z7218 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3087⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4765 u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5668 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u113 Z2517 113),Z7442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨Z812,(R Z5072 u78 78),Z812,Z812⟩,⟨Z1858,Z5797,Z1858,Z1858⟩,⟨Z2674,(R Z7703 u30 30),Z2674,Z2674⟩,Z3619⟩⟩,⟨⟨⟨Z87,(R (R (R Z4144 u27 27) u78 78) u91 91),Z87,Z87⟩,⟨(R u87 Z1082 87),(R Z5243 u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2867⟩,⟨⟨Z289,(R (R Z4510 u27 27) u91 91),Z289,Z289⟩,⟨Z1424,(R Z5484 u22 22),Z1424,Z1424⟩,⟨(R u109 Z2326 109),Z7270,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4827 u90 90),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5691 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5115 u27 27) u78 78) u90 90) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1889 u104 104),Z5864,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2719 113),Z7759,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4212,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1145 u88 88),Z5272,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2216 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2953⟩,⟨⟨(R u87 Z332 87),Z4609,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1477,(R Z5606 u90 90),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7333 u16 16) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3201⟩,⟨⟨(R u45 Z634 45),Z4857,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5735,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1964,(R (R Z6348 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2771,(R (R Z7814 u64 64) u128 128),Z2771,Z2771⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R Z5164 u78 78),Z1006,Z1006⟩,⟨Z2020,Z6740,Z2020,Z2020⟩,Z2815⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4424 u27 27) u90 90) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1221,(R (R Z5359 u27 27) u91 91),Z1221,Z1221⟩,⟨(R u43 Z2248 43),(R Z7174 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z369,Z4732,Z369,Z369⟩,⟨Z1549,(R (R Z5653 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u49 Z2505 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨Z752,(R Z5057 u78 78),Z752,Z752⟩,⟨(R u107 Z1815 107),Z5771,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R Z7678 u88 88),Z2662,Z2662⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u88 88),(R Z5188 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2058,(R Z6839 u30 30),Z2058,Z2058⟩,Z2843⟩,⟨⟨Z262,(R (R Z4488 u27 27) u91 91),Z262,Z262⟩,⟨Z1309,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1309,Z1309⟩,⟨(R u45 Z2309 45),Z7238,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1602,(R (R Z5675 u27 27) u91 91),Z1602,Z1602⟩,⟨(R u113 Z2521 113),Z7448,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5081 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨Z2678,(R (R Z7729 u64 64) u128 128),Z2678,Z2678⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4158 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5249 u27 27) u91 91),Z1127,Z1127⟩,⟨(R u106 Z2198 106),(R (R Z6973 u30 30) u88 88),(R u106 Z2198 106),(R u106 Z2198 106)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z298 u78 78),Z4534,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1428,(R (R (R Z5589 u27 27) u90 90) u91 91),Z1428,Z1428⟩,⟨(R u45 Z2332 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u12 Z573 12),(R Z4834 u90 90),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1654,(R (R Z5700 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩,⟨⟨Z907,(R (R Z5123 u78 78) u90 90),Z907,Z907⟩,⟨(R u45 Z1899 45),Z5872,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2734,(R (R Z7767 u64 64) u128 128),Z2734,Z2734⟩,Z3739⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4242,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1187 87),Z5280,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2222 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2970 u42 42)⟩,⟨⟨(R u87 Z340 87),Z4620,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1493,(R Z5623 u90 90),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 Z660 109),Z4863,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1756 u42 42),Z5745,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2616 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩,⟨⟨Z989,(R Z5144 u78 78),Z989,Z989⟩,⟨Z1976,(R (R Z6532 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2775,(R (R Z7829 u64 64) u128 128),Z2775,Z2775⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,(R Z5150 u78 78),Z994,Z994⟩,⟨(R Z1990 u104 104),(R (R (R Z6672 u64 64) u104 104) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2780,(R Z7837 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z177,(R (R Z4268 u27 27) u91 91),Z177,Z177⟩,⟨(R u87 Z1192 87),Z5289,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2228 107),(R (R Z7112 u88 88) u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u87 Z346 87),Z4656,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1499,(R Z5636 u90 90),Z1499,Z1499⟩,⟨(R Z2457 u16 16),(R Z7357 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),Z4872,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u106 Z1772 106),Z5754,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2636,(R Z7648 u88 88),Z2636,Z2636⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z5170 u78 78),Z1019,Z1019⟩,⟨(R Z2046 u104 104),Z6779,(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2821⟩,⟨⟨(R u65 Z226 65),(R Z4452 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1226 u23 23),Z5375,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z381,(R Z4757 u78 78),Z381,Z381⟩,⟨(R (R Z1570 u78 78) u90 90),(R (R Z5660 u27 27) u91 91),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u113 Z2510 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3325⟩,⟨⟨Z762,(R Z5064 u78 78),Z762,Z762⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,⟨Z2667,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2667,Z2667⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3942,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5204,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2063,(R (R Z6877 u64 64) u128 128),Z2063,Z2063⟩,Z2852⟩,⟨⟨(R Z272 u22 22),(R (R Z4499 u27 27) u91 91),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1317,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z7248 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u12 Z470 12),Z4780,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u87 Z1613 87),(R (R Z5682 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2526 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3386⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5087 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,Z5819,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7739 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4184 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,(R (R Z5255 u27 27) u91 91),Z1138,Z1138⟩,⟨(R u106 (R Z2203 u105 105) 106),(R Z6992 u30 30),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z321 u23 23),Z4574,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1457,(R (R (R Z5595 u27 27) u90 90) u91 91),Z1457,Z1457⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7297 u16 16),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4844 u27 27) u91 91),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5705 u27 27) u91 91),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2575,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2575,Z2575⟩,Z3462⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1931 109),(R (R Z6099 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2757 u22 22),(R (R Z7782 u30 30) u104 104),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z5155 u78 78),Z999,Z999⟩,⟨Z1994,(R Z6715 u16 16),Z1994,Z1994⟩,⟨Z2785,Z7843,Z2785,Z2785⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4318 u22 22) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5311,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2237 107),(R (R Z7139 u30 30) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2999⟩,⟨⟨Z356,Z4700,Z356,Z356⟩,⟨Z1513,(R Z5646 u90 90),Z1513,Z1513⟩,⟨(R Z2483 u104 104),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4878,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u106 Z1777 106),Z5763,(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨Z2648,(R (R Z7657 u30 30) u88 88),Z2648,Z2648⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R Z5176 u78 78),Z1029,Z1029⟩,⟨Z2051,(R Z6794 u88 88),Z2051,Z2051⟩,(R u87 Z2829 87)⟩,⟨⟨(R u65 Z237 65),(R Z4468 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1278 u27 27),Z5381,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2274 107),(R Z7196 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4761 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1576,(R (R Z5664 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u113 Z2514 113),Z7434,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨Z775,(R Z5069 u78 78),Z775,Z775⟩,⟨Z1850,Z5789,Z1850,Z1850⟩,⟨Z2671,Z7695,Z2671,Z2671⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4128 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),(R Z5217 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2067,(R (R Z6916 u64 64) u128 128),Z2067,Z2067⟩,(R Z2861 u64 64)⟩,⟨⟨Z283,(R (R Z4506 u27 27) u91 91),Z283,Z283⟩,⟨Z1327,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z7257 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z512,(R Z4806 u22 22),Z512,Z512⟩,⟨Z1625,(R (R Z5686 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5093 u22 22) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1886 u104 104),Z5843,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7754 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4206 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),Z5266,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2212 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2942 u105 105)⟩,⟨⟨(R u87 Z329 87),Z4596,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1464 u76 76) u91 91),(R Z5601 u90 90),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),(R (R Z4848 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5718,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3467⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1956,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1956,Z1956⟩,⟨Z2768,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2768,Z2768⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z5160 u78 78),Z1003,Z1003⟩,⟨Z2008,(R Z6732 u16 16),Z2008,Z2008⟩,⟨Z2801,(R (R Z7850 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z192 u76 76),(R (R (R Z4421 u27 27) u90 90) u91 91),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1218,(R (R Z5352 u27 27) u91 91),Z1218,Z1218⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z7169 u64 64) u128 128),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z363,Z4716,Z363,Z363⟩,⟨Z1517,(R Z5650 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2490 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z748 u16 16),Z4894,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1801 43),Z5767,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2659,(R (R Z7674 u88 88) u104 104),Z2659,Z2659⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),(R Z5185 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2055,(R Z6821 u88 88),Z2055,Z2055⟩,Z2834⟩,⟨⟨Z249,(R (R Z4476 u27 27) u91 91),Z249,Z249⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5432 u22 22) u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2301 45),Z7225,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3092⟩,⟨⟨(R u65 Z434 65),(R Z4766 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5669 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2518 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3359⟩,⟨⟨Z813,(R (R (R Z5076 u27 27) u78 78) u91 91),Z813,Z813⟩,⟨Z1859,Z5798,Z1859,Z1859⟩,⟨Z2675,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2675,Z2675⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4148 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R Z5244 u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u106 Z2195 106),(R (R Z6945 u64 64) u128 128),(R u106 Z2195 106),(R u106 Z2195 106)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R Z294 u78 78),(R (R Z4511 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u12 Z1425 12),(R Z5490 u22 22),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2327 109),(R (R Z7271 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z551 107),(R Z4829 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5692 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3437⟩,⟨⟨Z883,(R (R Z5117 u78 78) u90 90),Z883,Z883⟩,⟨Z1890,Z5866,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4220,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1147 u88 88),Z5273,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2217 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2957⟩,⟨⟨(R u87 Z334 87),Z4611,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1489 u30 30),(R Z5607 u90 90),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3202⟩,⟨⟨(R u45 Z638 45),Z4859,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1731,Z5736,Z1731,Z1731⟩,⟨(R u113 Z2612 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩,⟨⟨(R u87 Z968 87),(R Z5138 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1965,(R Z6456 u88 88),Z1965,Z1965⟩,⟨Z2772,(R (R Z7817 u64 64) u128 128),Z2772,Z2772⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R Z5165 u78 78),Z1007,Z1007⟩,⟨Z2021,(R Z6748 u16 16),Z2021,Z2021⟩,(R u87 Z2817 87)⟩,⟨⟨(R u1 Z200 1),(R Z4428 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5361 u27 27) u91 91),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7175 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z372,(R Z4751 u78 78),Z372,Z372⟩,⟨Z1554,(R (R Z5654 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u113 Z2506 113),(R Z7399 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨Z753,(R (R Z5060 u78 78) u90 90),Z753,Z753⟩,⟨(R u107 Z1818 107),Z5772,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,(R Z7679 u88 88),Z2663,Z2663⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u88 88),(R Z5189 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2059,(R (R Z6847 u64 64) u128 128),Z2059,Z2059⟩,Z2844⟩,⟨⟨(R Z268 u22 22),(R (R Z4494 u27 27) u91 91),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1310,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1310,Z1310⟩,⟨(R u45 Z2310 45),(R Z7239 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4775,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1606 87),(R (R Z5676 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2522,Z7451,Z2522,Z2522⟩,Z3378⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5083 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1867,Z5807,Z1867,Z1867⟩,⟨Z2679,(R (R Z7731 u64 64) u128 128),Z2679,Z2679⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4160 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R (R Z5250 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u106 Z2199 106),(R Z6974 u88 88),(R u106 Z2199 106),(R u106 Z2199 106)⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z299 u78 78),Z4536,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u12 Z1429 12),(R (R (R Z5590 u27 27) u90 90) u91 91),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2333 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u12 Z579 12),(R Z4835 u90 90),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1657,(R (R Z5701 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u113 Z2555 113),Z7526,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3455⟩,⟨⟨Z921,(R (R Z5124 u78 78) u90 90),Z921,Z921⟩,⟨(R u45 Z1905 45),Z5972,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2736,(R (R Z7768 u64 64) u128 128),Z2736,Z2736⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4244,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1188 87),Z5281,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2223 43),(R (R Z7081 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2973⟩,⟨⟨Z341,Z4624,Z341,Z341⟩,⟨Z1494,(R Z5624 u90 90),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7343 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 Z663 109),Z4864,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u106 Z1768 106),Z5748,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2617 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩,⟨⟨Z990,(R Z5146 u78 78),Z990,Z990⟩,⟨Z1979,(R (R Z6568 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2776,(R (R Z7831 u64 64) u128 128),Z2776,Z2776⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3818,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z5152 u78 78),Z995,Z995⟩,⟨(R Z1991 u104 104),(R (R Z6708 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2781,(R (R (R Z7839 u64 64) u104 104) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z179,Z4274,Z179,Z179⟩,⟨(R u87 Z1193 87),Z5293,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u106 Z2986 106)⟩,⟨⟨Z348,Z4666,Z348,Z348⟩,⟨Z1504,(R Z5637 u90 90),Z1504,Z1504⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4873,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u106 Z1774 106),Z5756,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2645,(R (R (R Z7651 u64 64) u88 88) u128 128),Z2645,Z2645⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5171 u78 78),Z1023,Z1023⟩,⟨(R Z2047 u104 104),(R Z6781 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z227 65),(R Z4456 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1227 u22 22),Z5377,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z7191,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z384,(R Z4758 u78 78),Z384,Z384⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5661 u27 27) u91 91),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u113 Z2511 113),(R Z7424 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3326⟩,⟨⟨Z772,(R Z5065 u78 78),Z772,Z772⟩,⟨Z1837,Z5783,Z1837,Z1837⟩,⟨Z2668,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2668,Z2668⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4002 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1067 u22 22),(R (R Z5209 u22 22) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2064,(R Z6889 u88 88),Z2064,Z2064⟩,Z2853⟩,⟨⟨(R Z273 u22 22),(R (R Z4500 u27 27) u91 91),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1321,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z7251 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨(R u12 Z471 12),Z4789,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1614,(R (R Z5683 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u49 Z2527 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5089 u22 22) u78 78) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,Z5821,Z1883,Z1883⟩,⟨(R u49 Z2694 49),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4188 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R (R Z5256 u27 27) u91 91),Z1139,Z1139⟩,⟨(R u106 (R Z2204 u105 105) 106),(R (R Z7000 u64 64) u128 128),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z323 u23 23),Z4576,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u91 91),(R (R (R Z5596 u27 27) u90 90) u91 91),(R (R (R Z1460 u76 76) u90 90) u91 91),(R (R (R Z1460 u76 76) u90 90) u91 91)⟩,⟨(R u109 Z2357 109),(R (R Z7301 u16 16) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4845 u27 27) u91 91),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z5706 u27 27) u91 91),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩,⟨⟨Z932,(R (R (R Z5130 u27 27) u78 78) u91 91),Z932,Z932⟩,⟨Z1939,(R (R Z6232 u64 64) u128 128),Z1939,Z1939⟩,⟨(R Z2759 u22 22),(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z5156 u78 78),Z1000,Z1000⟩,⟨(R Z1995 u104 104),(R Z6719 u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2787,(R (R Z7845 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4322 u22 22) u27 27) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5312,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2238 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z357,Z4704,Z357,Z357⟩,⟨Z1514,(R Z5647 u90 90),Z1514,Z1514⟩,⟨(R Z2484 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3248⟩,⟨⟨Z724,Z4879,Z724,Z724⟩,⟨Z1780,Z5764,Z1780,Z1780⟩,⟨Z2650,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z5177 u78 78),Z1030,Z1030⟩,⟨Z2052,Z6801,Z2052,Z2052⟩,Z2830⟩,⟨⟨(R u65 Z239 65),(R (R Z4470 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,Z5399,Z1299,Z1299⟩,⟨(R u107 Z2276 107),Z7200,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3080⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4763 u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1582,(R (R Z5665 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z7435 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨Z776,(R Z5070 u78 78),Z776,Z776⟩,⟨Z1853,Z5791,Z1853,Z1853⟩,⟨Z2672,(R (R Z7696 u64 64) u128 128),Z2672,Z2672⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4132 u22 22) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),(R (R (R Z5235 u27 27) u90 90) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2068,(R (R Z6920 u16 16) u88 88),Z2068,Z2068⟩,(R Z2864 u64 64)⟩,⟨⟨Z285,(R (R Z4508 u27 27) u91 91),Z285,Z285⟩,⟨(R Z1328 u30 30),(R Z5459 u22 22),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2321 109),(R Z7263 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4808 u22 22),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1630,(R (R Z5688 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5094 u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,Z5848,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7755 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R (R Z4207 u27 27) u91 91),Z139,Z139⟩,⟨(R Z1143 u88 88),Z5267,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2213 43),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨Z330,Z4604,Z330,Z330⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5603 u90 90),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 Z2363 109),(R (R Z7326 u16 16) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3189⟩,⟨⟨(R u45 Z627 45),Z4854,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5720,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5135 u27 27) u78 78) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1959,(R Z6304 u88 88),Z1959,Z1959⟩,⟨Z2769,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2769,Z2769⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z5161 u78 78),Z1004,Z1004⟩,⟨Z2017,(R Z6736 u88 88),Z2017,Z2017⟩,⟨Z2804,(R (R Z7851 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z193 u76 76),(R (R (R Z4422 u27 27) u90 90) u91 91),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1219,(R (R Z5353 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2242,(R (R Z7171 u64 64) u128 128),Z2242,Z2242⟩,(R u107 Z3031 107)⟩,⟨⟨Z365,Z4720,Z365,Z365⟩,⟨Z1518,(R Z5651 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2491 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z749 u16 16),Z4895,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1802 43),Z5769,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2660,(R (R Z7675 u88 88) u104 104),Z2660,Z2660⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),(R Z5186 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2056,(R Z6824 u88 88),Z2056,Z2056⟩,Z2840⟩,⟨⟨Z256,(R (R Z4480 u27 27) u91 91),Z256,Z256⟩,⟨(R Z1305 u90 90),(R (R Z5438 u22 22) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2306 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3093⟩,⟨⟨(R u65 Z437 65),(R Z4767 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1600 87),(R (R Z5670 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2519 113),(R Z7444 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3372⟩,⟨⟨Z823,(R Z5078 u78 78),Z823,Z823⟩,⟨Z1862,Z5799,Z1862,Z1862⟩,⟨Z2676,(R (R Z7711 u64 64) u128 128),Z2676,Z2676⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4152 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R (R Z5247 u27 27) u91 91),Z1093,Z1093⟩,⟨(R u106 Z2196 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2196 106),(R u106 Z2196 106)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z295 u78 78),(R (R Z4512 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1426,(R (R (R Z5587 u27 27) u90 90) u91 91),Z1426,Z1426⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R Z7277 u64 64) u128 128),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z556 107),(R Z4830 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5698 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7502 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩,⟨⟨(R Z904 u22 22),(R (R Z5120 u78 78) u90 90),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u45 Z1892 45),Z5868,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z7763,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4224,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u87 Z1185 87),Z5276,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2218 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2959⟩,⟨⟨Z335,Z4612,Z335,Z335⟩,⟨(R Z1490 u30 30),(R Z5612 u90 90),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3203⟩,⟨⟨(R u109 Z657 109),Z4860,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5743,Z1754,Z1754⟩,⟨(R u113 Z2613 113),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩,⟨⟨(R u87 Z969 87),(R Z5140 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1967,(R Z6465 u88 88),Z1967,Z1967⟩,⟨Z2773,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2773,Z2773⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R Z5167 u78 78),Z1008,Z1008⟩,⟨Z2038,(R (R Z6767 u16 16) u88 88),Z2038,Z2038⟩,Z2818⟩,⟨⟨(R u1 Z206 1),(R Z4432 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5363,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2250 43),(R Z7177 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3047 u91 91)⟩,⟨⟨(R Z375 u16 16),(R Z4752 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1560,(R (R Z5655 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u113 Z2507 113),Z7401,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩,⟨⟨Z755,(R (R (R Z5061 u27 27) u78 78) u91 91),Z755,Z755⟩,⟨(R u107 Z1819 107),Z5773,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2664,Z2664⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R Z5191 u78 78),Z1042,Z1042⟩,⟨Z2060,(R (R Z6850 u30 30) u104 104),Z2060,Z2060⟩,Z2846⟩,⟨⟨Z269,(R (R Z4496 u27 27) u91 91),Z269,Z269⟩,⟨Z1311,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1311,Z1311⟩,⟨(R u45 Z2311 45),(R Z7242 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z455 u105 105),Z4776,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u87 Z1607 87),(R (R Z5678 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2523 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3380⟩,⟨⟨(R Z827 u78 78),(R Z5084 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1873,Z5812,Z1873,Z1873⟩,⟨Z2680,(R (R Z7732 u64 64) u128 128),Z2680,Z2680⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4172 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z5251 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u106 Z2200 106),(R (R Z6976 u88 88) u104 104),(R u106 Z2200 106),(R u106 Z2200 106)⟩,Z2893⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R u12 Z1430 12),(R (R (R Z5591 u27 27) u90 90) u91 91),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2337 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4838 u27 27) u91 91),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1663,(R (R Z5702 u27 27) u91 91),Z1663,Z1663⟩,⟨(R u113 Z2556 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩,⟨⟨Z922,(R (R Z5126 u78 78) u90 90),Z922,Z922⟩,⟨(R u109 Z1918 109),(R Z5984 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2742,(R Z7774 u30 30),Z2742,Z2742⟩,Z3758⟩⟩,⟨⟨⟨Z164,Z4248,Z164,Z164⟩,⟨(R u87 Z1189 87),Z5284,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2224 43),(R (R Z7106 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u106 Z2975 106)⟩,⟨⟨(R u87 Z342 87),Z4636,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1495,(R Z5629 u90 90),Z1495,Z1495⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 Z664 109),Z4868,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,Z5751,Z1769,Z1769⟩,⟨Z2626,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2626,Z2626⟩,Z3505⟩,⟨⟨Z991,(R Z5147 u78 78),Z991,Z991⟩,⟨Z1986,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1986,Z1986⟩,⟨Z2777,(R Z7833 u104 104),Z2777,Z2777⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,(R Z5153 u78 78),Z996,Z996⟩,⟨(R Z1992 u104 104),(R (R Z6712 u64 64) u128 128),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2782,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z180,Z4276,Z180,Z180⟩,⟨(R u87 Z1194 87),Z5307,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),(R Z7128 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u106 Z2989 106)⟩,⟨⟨Z353,Z4696,Z353,Z353⟩,⟨Z1506,(R Z5643 u90 90),Z1506,Z1506⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7364 u16 16) u30 30) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4875,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u106 Z1775 106),Z5757,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2646,(R (R (R Z7654 u30 30) u88 88) u104 104),Z2646,Z2646⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1024,(R Z5173 u78 78),Z1024,Z1024⟩,⟨Z2048,Z6788,Z2048,Z2048⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z232 65),(R Z4460 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5378,Z1254,Z1254⟩,⟨(R u107 (R u106 Z2271 106) 107),Z7192,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z390,(R Z4759 u78 78),Z390,Z390⟩,⟨Z1572,(R (R Z5662 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u113 Z2512 113),(R Z7429 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3327⟩,⟨⟨Z773,(R Z5066 u78 78),Z773,Z773⟩,⟨Z1847,Z5784,Z1847,Z1847⟩,⟨Z2669,(R Z7688 u30 30),Z2669,Z2669⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4004 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2065,Z6893,Z2065,Z2065⟩,Z2856⟩,⟨⟨Z276,(R (R Z4502 u27 27) u91 91),Z276,Z276⟩,⟨Z1322,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1322,Z1322⟩,⟨(R u109 Z2317 109),Z7255,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z484 u42 42),Z4795,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u87 Z1618 87),(R (R Z5684 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2528 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3394⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1884 u104 104),Z5828,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4196 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R (R Z5257 u27 27) u91 91),Z1140,Z1140⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R Z7003 u30 30) u104 104),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z324 u23 23),Z4584,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u91 91),(R (R (R Z5597 u27 27) u90 90) u91 91),(R (R (R Z1462 u76 76) u90 90) u91 91),(R (R (R Z1462 u76 76) u90 90) u91 91)⟩,⟨(R u109 Z2358 109),(R Z7302 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z618,(R (R Z4846 u27 27) u91 91),Z618,Z618⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z5707 u27 27) u91 91),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3464⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1943,(R (R Z6272 u16 16) u104 104),Z1943,Z1943⟩,⟨Z2762,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2762,Z2762⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z5157 u78 78),Z1001,Z1001⟩,⟨Z1996,(R Z6722 u30 30),Z1996,Z1996⟩,⟨Z2793,(R (R Z7847 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z190,(R (R (R Z4324 u22 22) u27 27) u91 91),Z190,Z190⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2239 107),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z359,Z4708,Z359,Z359⟩,⟨Z1515,(R Z5648 u90 90),Z1515,Z1515⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7386 u16 16) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3252⟩,⟨⟨(R Z746 u16 16),Z4884,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,Z5765,Z1784,Z1784⟩,⟨Z2651,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2651,Z2651⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z5183 u78 78),Z1031,Z1031⟩,⟨Z2053,(R (R Z6805 u64 64) u128 128),Z2053,Z2053⟩,(R u87 Z2831 87)⟩,⟨⟨Z244,(R (R Z4472 u27 27) u91 91),Z244,Z244⟩,⟨(R (R Z1301 u90 90) u91 91),Z5408,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u45 Z2299 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3082⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4764 u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1588,(R (R Z5667 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2516 113),(R Z7438 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3353⟩,⟨⟨Z811,(R Z5071 u78 78),Z811,Z811⟩,⟨Z1856,Z5792,Z1856,Z1856⟩,⟨Z2673,(R Z7697 u30 30),Z2673,Z2673⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5238 u90 90),Z1077,Z1077⟩,⟨Z2069,(R (R Z6926 u16 16) u104 104),Z2069,Z2069⟩,(R Z2865 u64 64)⟩,⟨⟨Z286,(R (R Z4509 u27 27) u91 91),Z286,Z286⟩,⟨Z1413,(R Z5463 u22 22),Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z4826 u27 27) u90 90) u91 91),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5689 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2549 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5098 u22 22) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1888 u104 104),Z5863,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2718 113),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3684⟩⟩,⟨⟨⟨Z141,(R (R Z4208 u27 27) u91 91),Z141,Z141⟩,⟨(R Z1144 u88 88),Z5269,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2214 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2947⟩,⟨⟨Z331,Z4608,Z331,Z331⟩,⟨Z1466,(R Z5605 u90 90),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3191⟩,⟨⟨(R u45 Z628 45),Z4856,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5722,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3489⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,Z6312,Z1962,Z1962⟩,⟨Z2770,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2770,Z2770⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z5163 u78 78),Z1005,Z1005⟩,⟨Z2018,(R Z6739 u30 30),Z2018,Z2018⟩,(R Z2810 u23 23)⟩,⟨⟨Z194,(R (R (R Z4423 u27 27) u90 90) u91 91),Z194,Z194⟩,⟨Z1220,(R (R Z5358 u27 27) u91 91),Z1220,Z1220⟩,⟨(R u43 Z2247 43),(R Z7173 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z366,Z4724,Z366,Z366⟩,⟨Z1547,(R Z5652 u90 90),Z1547,Z1547⟩,⟨(R u49 Z2495 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3262 u128 128)⟩,⟨⟨Z751,Z4896,Z751,Z751⟩,⟨Z1807,Z5770,Z1807,Z1807⟩,⟨Z2661,(R (R (R (R Z7677 u64 64) u88 88) u104 104) u128 128),Z2661,Z2661⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),(R Z5187 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2057,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2057,Z2057⟩,Z2841⟩,⟨⟨Z258,(R (R Z4484 u27 27) u91 91),Z258,Z258⟩,⟨(R Z1306 u91 91),(R (R Z5442 u22 22) u90 90),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2307 45),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3098⟩,⟨⟨(R u65 Z440 65),(R (R Z4772 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1601,(R (R Z5671 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u113 Z2520 113),(R Z7447 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3373⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z5080 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1863,Z5800,Z1863,Z1863⟩,⟨Z2677,(R (R (R Z7722 u64 64) u104 104) u128 128),Z2677,Z2677⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1126,(R (R Z5248 u27 27) u91 91),Z1126,Z1126⟩,⟨(R u106 Z2197 106),(R (R Z6970 u64 64) u128 128),(R u106 Z2197 106),(R u106 Z2197 106)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z297 u78 78),Z4524,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u12 Z1427 12),(R (R (R Z5588 u27 27) u90 90) u91 91),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2331 45),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4833 u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1652,(R (R Z5699 u27 27) u91 91),Z1652,Z1652⟩,⟨(R u113 Z2553 113),(R Z7507 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩,⟨⟨(R Z906 u22 22),(R (R Z5122 u78 78) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1898 45),Z5869,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4236,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1186 87),Z5278,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2221 43),(R (R Z7062 u16 16) u104 104),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2964⟩,⟨⟨(R u87 Z336 87),Z4616,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1491 u30 30),(R Z5622 u90 90),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7338 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 Z659 109),Z4861,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1755 u42 42),Z5744,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2614 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩,⟨⟨(R Z986 u91 91),(R Z5143 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1975,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1975,Z1975⟩,⟨Z2774,(R (R Z7826 u64 64) u128 128),Z2774,Z2774⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,(R Z5168 u78 78),Z1017,Z1017⟩,⟨(R Z2043 u104 104),(R (R Z6773 u16 16) u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2819⟩,⟨⟨(R u65 Z221 65),(R Z4436 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1224 u22 22) u23 23),Z5373,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7178 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3052⟩,⟨⟨(R Z378 u16 16),(R (R Z4755 u78 78) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R Z5658 u27 27) u91 91),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u113 Z2508 113),Z7406,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨Z756,(R Z5062 u78 78),Z756,Z756⟩,⟨(R u107 Z1827 107),Z5779,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R Z7682 u88 88),Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5192 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2061,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2061,Z2061⟩,Z2847⟩,⟨⟨(R Z270 u22 22),(R (R Z4497 u27 27) u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1315,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1315,Z1315⟩,⟨(R u45 Z2312 45),Z7246,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3102⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨Z1608,(R (R Z5679 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u49 Z2524 49),(R Z7453 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3382⟩,⟨⟨(R Z828 u76 76),(R Z5085 u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1877,Z5813,Z1877,Z1877⟩,⟨Z2681,(R Z7733 u30 30),Z2681,Z2681⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4176 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,(R (R Z5253 u27 27) u91 91),Z1130,Z1130⟩,⟨(R u106 Z2201 106),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R u49 Z2902 49)⟩,⟨⟨Z309,Z4556,Z309,Z309⟩,⟨(R u12 Z1432 12),(R (R (R Z5593 u27 27) u90 90) u91 91),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2338 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4839 u27 27) u91 91),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1672 u88 88),(R (R Z5703 u27 27) u91 91),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩,⟨⟨Z928,(R (R (R Z5127 u27 27) u78 78) u91 91),Z928,Z928⟩,⟨(R u109 Z1924 109),Z5992,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2748,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2748,Z2748⟩,Z3759⟩⟩,⟨⟨⟨Z173,Z4252,Z173,Z173⟩,⟨(R u87 Z1190 87),Z5287,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2225 43),(R (R Z7109 u30 30) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u87 Z343 87),Z4640,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1497,(R Z5631 u90 90),Z1497,Z1497⟩,⟨Z2435,(R (R Z7353 u16 16) u30 30),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R Z665 u78 78),Z4869,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z5752,Z1770,Z1770⟩,⟨Z2628,(R (R Z7646 u88 88) u104 104),Z2628,Z2628⟩,Z3506⟩,⟨⟨Z992,(R Z5148 u78 78),Z992,Z992⟩,⟨Z1988,(R (R Z6649 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2778,(R Z7834 u104 104),Z2778,Z2778⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28701 ok28701)
