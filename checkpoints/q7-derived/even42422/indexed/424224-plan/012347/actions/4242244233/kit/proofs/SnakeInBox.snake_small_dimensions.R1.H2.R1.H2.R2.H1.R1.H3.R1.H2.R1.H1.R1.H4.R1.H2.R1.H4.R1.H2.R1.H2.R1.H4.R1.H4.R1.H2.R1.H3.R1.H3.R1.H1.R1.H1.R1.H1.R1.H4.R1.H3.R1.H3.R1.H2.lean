import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27092 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 11978410581022) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8471209515) (lf 16518473617472) (lf 8471209515) (lf 8471209515)) (node (lf 117349) (lf 8177087867297812) (lf 117349) (lf 117349)) (lf 34560930545)) (node (node (lf 81559) (lf 17063668138014) (lf 81559) (lf 81559)) (node (lf 11263474171670576) (lf 8883531878035534) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 34020383461) (lf 13078997000230) (lf 34020383461) (lf 34020383461)) (lf 206149)) (node (node (lf 28079659) (lf 17074673999912) (lf 28079659) (lf 28079659)) (node (lf 6020685853485732934) (lf 15971283161130) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16593399697616) (lf 17620147937322) (lf 16593399697616) (lf 16593399697616)) (lf 217469)) (node (node (lf 5516420955041973266) (lf 8457467629436980) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 102039) (lf 14312462639116) (lf 102039) (lf 102039)) (node (lf 9024343486091480) (lf 16243326221368) (lf 9024343486091480) (lf 9024343486091480)) (lf 14044996081728))) (node (node (node (lf 53287563) (lf 8738115021727774) (lf 53287563) (lf 53287563)) (node (lf 17070645) (lf 8881056097806400) (lf 17070645) (lf 17070645)) (node (lf 27577927) (lf 7330053738222628) (lf 27577927) (lf 27577927)) (lf 206095)) (node (node (lf 81439) (lf 17478134029352) (lf 81439) (lf 81439)) (node (lf 28507736770) (lf 17488066179168) (lf 28507736770) (lf 28507736770)) (node (lf 17074789935) (lf 6697972254930982) (lf 17074789935) (lf 17074789935)) (lf 211285)) (node (node (lf 28595725) (lf 23379080238) (lf 28595725) (lf 28595725)) (node (lf 15192072783) (lf 12943174170674) (lf 15192072783) (lf 15192072783)) (node (lf 16271067733) (lf 27938287664) (lf 16271067733) (lf 16271067733)) (lf 14044987168798)) (node (node (lf 15717393941) (lf 8740316997789748) (lf 15717393941) (lf 15717393941)) (node (lf 63059) (lf 17617455708172) (lf 63059) (lf 63059)) (node (lf 66975475) (lf 8317006091683900) (lf 66975475) (lf 66975475)) (lf 32263430216))) (node (node (node (lf 45948555) (lf 7472302250819614) (lf 45948555) (lf 45948555)) (node (lf 8740697647) (lf 14596199980104) (lf 8740697647) (lf 8740697647)) (node (lf 16267907625) (lf 12254093272100) (lf 16267907625) (lf 16267907625)) (lf 211245)) (node (node (lf 26147) (lf 33317483560) (lf 26147) (lf 26147)) (node (lf 104011) (lf 15346493835284) (lf 104011) (lf 104011)) (node (lf 32138698415) (lf 12942094393386) (lf 32138698415) (lf 32138698415)) (lf 221531)) (node (node (lf 14911036967) (lf 17065815609390) (lf 14911036967) (lf 14911036967)) (node (lf 15725791765) (lf 16245742151248) (lf 15725791765) (lf 15725791765)) (node (lf 34021427925) (lf 15970863194160) (lf 34021427925) (lf 34021427925)) (lf 25200168)) (node (node (lf 32930883221) (lf 17480549957690) (lf 32930883221) (lf 32930883221)) (node (lf 32817757) (lf 6626913094231054) (lf 32817757) (lf 32817757)) (node (lf 34560400093) (lf 8601230118017086) (lf 34560400093) (lf 34560400093)) (lf 28505325652))) (node (node (node (lf 47000211) (lf 8458289310373918) (lf 47000211) (lf 47000211)) (node (lf 33324575) (lf 8458432923343948) (lf 33324575) (lf 33324575)) (node (lf 62248651) (lf 17617461999652) (lf 62248651) (lf 62248651)) (lf 205113)) (node (node (lf 117927) (lf 27405621288) (lf 117927) (lf 117927)) (node (lf 31863445133) (lf 14522670142502) (lf 31863445133) (lf 31863445133)) (node (lf 15195230769) (lf 16240641863722) (lf 15195230769) (lf 15195230769)) (lf 213361)) (node (node (lf 16380782791822) (lf 8742240337846318) (lf 16380782791822) (lf 16380782791822)) (node (lf 61011) (lf 11426236222476) (lf 61011) (lf 61011)) (node (lf 65400551) (lf 16791473516594) (lf 65400551) (lf 65400551)) (lf 13426114986036)) (node (node (lf 10911423484414998) (lf 17345794844730) (lf 10911423484414998) (lf 10911423484414998)) (node (lf 114383) (lf 8596688995374100) (lf 114383) (lf 114383)) (lf 13449173914926142) (lf 17488084270200)))) (node (node (node (node (lf 50930826) (lf 8456227726056478) (lf 50930826) (lf 50930826)) (node (lf 5660817894048289818) (lf 7473131447949376) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 26511909) (lf 17624974026772) (lf 26511909) (lf 26511909)) (lf 34560406209)) (node (node (lf 56700052) (lf 8882975679766558) (lf 56700052) (lf 56700052)) (node (lf 67207870) (lf 17345794850900) (lf 67207870) (lf 67207870)) (node (lf 8882986311862476) (lf 34403278886) (lf 8882986311862476) (lf 8882986311862476)) (lf 216393)) (node (node (lf 31452649098) (lf 17488066179112) (lf 31452649098) (lf 31452649098)) (node (lf 32132402831) (lf 21786672) (lf 32132402831) (lf 32132402831)) (node (lf 30729779) (lf 8601227433662506) (lf 30729779) (lf 30729779)) (lf 211867)) (node (node (lf 32527967890) (lf 14180391882804) (lf 32527967890) (lf 32527967890)) (node (lf 25473621) (lf 16786373238796) (lf 25473621) (lf 25473621)) (node (lf 17625670865112) (lf 15970863194168) (lf 17625670865112) (lf 17625670865112)) (lf 25795003968))) (node (node (node (lf 53302923) (lf 21225305118) (lf 53302923) (lf 53302923)) (node (lf 31285) (lf 17343110496320) (lf 31285) (lf 31285)) (node (lf 64869095) (lf 17615046071332) (lf 64869095) (lf 64869095)) (lf 218397)) (node (node (lf 25677346447) (lf 14180391872552) (lf 25677346447) (lf 25677346447)) (node (lf 101959) (lf 8954180064049264) (lf 101959) (lf 101959)) (node (lf 32409245359) (lf 8386822127777830) (lf 32409245359) (lf 32409245359)) (lf 218453)) (node (node (lf 16015885) (lf 13217512325166) (lf 16015885) (lf 16015885)) (node (lf 15192072777) (lf 29980392504) (lf 15192072777) (lf 15192072777)) (node (lf 6705586425683814452) (lf 67137584) (lf 6705586425683814452) (lf 6705586425683814452)) (lf 21231601182)) (node (node (lf 7664323093) (lf 17341499883572) (lf 7664323093) (lf 7664323093)) (node (lf 114397) (lf 8317824282959884) (lf 114397) (lf 114397)) (node (lf 13378667733375036) (lf 8599305704218684) (lf 13378667733375036) (lf 13378667733375036)) (lf 14183643782220))) (node (node (node (lf 54353551) (lf 8879677144858654) (lf 54353551) (lf 54353551)) (node (lf 17071647) (lf 16521157978184) (lf 17071647) (lf 17071647)) (node (lf 33483510501) (lf 17616119817252) (lf 33483510501) (lf 33483510501)) (lf 198961)) (node (node (lf 92325) (lf 14594320924712) (lf 92325) (lf 92325)) (node (lf 61709003) (lf 15347303339044) (lf 61709003) (lf 61709003)) (node (lf 8460704723606702) (lf 16240641859626) (lf 8460704723606702) (lf 8460704723606702)) (lf 215393)) (node (node (lf 5444222897855681574) (lf 8739903875619886) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 6128983214008076308) (lf 8172963624921100) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 8883537143515348) (lf 16248963387440) (lf 8883537143515348) (lf 8883537143515348)) (lf 34142485544)) (node (node (lf 32930876053) (lf 33855410234) (lf 32930876053) (lf 32930876053)) (node (lf 47701) (lf 11289871009812) (lf 47701) (lf 47701)) (node (lf 34021431997) (lf 8317831799152708) (lf 34021431997) (lf 34021431997)) (lf 17483252431956))) (node (node (node (lf 22293011) (lf 7473264323501086) (lf 22293011) (lf 22293011)) (node (lf 34276212383) (lf 8881057708419148) (lf 34276212383) (lf 34276212383)) (node (lf 61707947) (lf 8601226628356132) (lf 61707947) (lf 61707947)) (lf 217403)) (node (node (lf 14103629349) (lf 16520352668712) (lf 14103629349) (lf 14103629349)) (node (lf 8318658068976836) (lf 15972892725286) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12955629020815408) (lf 7331291494119466) (lf 12955629020815408) (lf 12955629020815408)) (lf 203659)) (node (node (lf 8737021481) (lf 13218315531316) (lf 8737021481) (lf 8737021481)) (node (lf 60951) (lf 6274519346467852) (lf 60951) (lf 60951)) (node (lf 127609) (lf 8386823738390578) (lf 127609) (lf 127609)) (lf 16518894116916)) (node (node (lf 17068597) (lf 33855422522) (lf 17068597) (lf 17068597)) (node (lf 6381115388755739682) (lf 16237689069588) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560931519) (lf 21221625886)))) (node (node (node (node (lf 10231303) (lf 12390727444510) (lf 10231303) (lf 10231303)) (node (lf 17070651) (lf 8950875086690368) (lf 17070651) (lf 17070651)) (node (lf 61196965) (lf 7329778860313636) (lf 61196965) (lf 61196965)) (lf 17695063011520)) (node (node (lf 15482395) (lf 8954169058195486) (lf 15482395) (lf 15482395)) (node (lf 101059) (lf 8953351672225876) (lf 101059) (lf 101059)) (node (lf 17349179197644) (lf 7330603762476070) (lf 17349179197644) (lf 17349179197644)) (lf 212301)) (node (node (lf 16015915) (lf 12392878598190) (lf 16015915) (lf 16015915)) (node (lf 8389164252630158) (lf 29979867184) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65922739) (lf 23905461296) (lf 65922739) (lf 65922739)) (lf 219519)) (node (node (lf 7664330277) (lf 17066620915764) (lf 7664330277) (lf 7664330277)) (node (lf 31769177) (lf 13075507343372) (lf 31769177) (lf 31769177)) (node (lf 32831035) (lf 34421659704) (lf 32831035) (lf 32831035)) (lf 17068231525952))) (node (node (node (lf 53549706) (lf 21231596574) (lf 53549706) (lf 53549706)) (node (lf 34007775925) (lf 8953348987871296) (lf 34007775925) (lf 34007775925)) (node (lf 62770855) (lf 13078728564772) (lf 62770855) (lf 62770855)) (lf 217375)) (node (node (lf 15281266961550) (lf 17066620905512) (lf 15281266961550) (lf 15281266961550)) (node (lf 20745735) (lf 14522663326732) (lf 20745735) (lf 20745735)) (node (lf 34288819919) (lf 8177090283216934) (lf 34288819919) (lf 34288819919)) (lf 214359)) (node (node (lf 28604965) (lf 13217518616622) (lf 28604965) (lf 28604965)) (node (lf 63283917) (lf 15971287879740) (lf 63283917) (lf 63283917)) (node (lf 34021435093) (lf 16243057784880) (lf 34021435093) (lf 34021435093)) (lf 17343522076702)) (node (node (lf 15719492133) (lf 25788710970) (lf 15719492133) (lf 15719492133)) (node (lf 113307) (lf 8390117173024780) (lf 113307) (lf 113307)) (node (lf 13378666925963324) (lf 17623373893692) (lf 13378666925963324) (lf 13378666925963324)) (lf 17069861826636))) (node (node (node (lf 73357) (lf 14589757526046) (lf 73357) (lf 73357)) (node (lf 16545327) (lf 32241664072) (lf 16545327) (lf 16545327)) (node (lf 33347194084) (lf 15964957601828) (lf 33347194084) (lf 33347194084)) (lf 214325)) (node (node (lf 59861157) (lf 17480549957672) (lf 59861157) (lf 59861157)) (node (lf 14649955853) (lf 28362960932) (lf 14649955853) (lf 14649955853)) (node (lf 123505) (lf 12254898578474) (lf 123505) (lf 123505)) (lf 202083)) (node (node (lf 25681548943) (lf 8458841213675566) (lf 25681548943) (lf 25681548943)) (node (lf 8600134121530516) (lf 6274107029604364) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 8883330578753716) (lf 16386939738160) (lf 8883330578753716) (lf 8883330578753716)) (lf 26218106926)) (node (node (lf 16791892478100) (lf 14596199980090) (lf 16791892478100) (lf 16791892478100)) (node (lf 58043085) (lf 8314801699702804) (lf 58043085) (lf 58043085)) (node (lf 9024618900871356) (lf 17623379136592) (lf 9024618900871356) (lf 9024618900871356)) (lf 33855422499))) (node (node (node (lf 55913107) (lf 8880639217540126) (lf 55913107) (lf 55913107)) (node (lf 34141732510) (lf 17344721109068) (lf 34141732510) (lf 34141732510)) (node (lf 16806894181) (lf 11704603792422) (lf 16806894181) (lf 16806894181)) (lf 211265)) (node (node (lf 7663276581) (lf 16521157978152) (lf 7663276581) (lf 7663276581)) (node (lf 8318657665534092) (lf 14523744937002) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32409246417) (lf 8597928898754602) (lf 32409246417) (lf 32409246417)) (lf 215971)) (node (node (lf 29647401) (lf 17066620908596) (lf 29647401) (lf 29647401)) (node (lf 111303) (lf 8315212942824460) (lf 111303) (lf 111303)) (node (lf 13237654830231608) (lf 17623371272242) (lf 13237654830231608) (lf 13237654830231608)) (lf 27700010042)) (node (node (lf 31752761) (lf 17486992433210) (lf 31752761) (lf 31752761)) (node (lf 117443) (lf 6626913899537428) (lf 117443) (lf 117443)) (lf 9024756340350174) (lf 14177439076382)))) (node (node (node (node (lf 19682827) (lf 7260371382986782) (lf 19682827) (lf 19682827)) (node (lf 16793237045) (lf 8739906291539008) (lf 16793237045) (lf 16793237045)) (node (lf 64342725) (lf 6274522567693348) (lf 64342725) (lf 64342725)) (lf 203659)) (node (node (lf 10765) (lf 14179586563112) (lf 10765) (lf 10765)) (node (lf 11428729413) (lf 17074673999968) (lf 11428729413) (lf 11428729413)) (node (lf 17075330607) (lf 15965226037286) (lf 17075330607) (lf 17075330607)) (lf 221517)) (node (node (lf 11291149) (lf 13217510224942) (lf 11291149) (lf 11291149)) (node (lf 13040393805) (lf 31733897264) (lf 13040393805) (lf 13040393805)) (node (lf 16807945813) (lf 16791473513520) (lf 16807945813) (lf 16807945813)) (lf 13424498599966)) (node (node (lf 8201201173) (lf 14180396604468) (lf 8201201173) (lf 8201201173)) (node (lf 127705) (lf 6909074999375884) (lf 127705) (lf 127705)) (node (lf 32298555) (lf 8598068753628220) (lf 32298555) (lf 32298555)) (lf 27431573576))) (node (node (node (lf 10615537167) (lf 17475986551838) (lf 10615537167) (lf 10615537167)) (node (lf 66157236) (lf 14183613110344) (lf 66157236) (lf 66157236)) (node (lf 15194180169) (lf 16239836553252) (lf 15194180169) (lf 15194180169)) (lf 197927)) (node (node (lf 25461279) (lf 27669328936) (lf 25461279) (lf 25461279)) (node (lf 5912387943877872708) (lf 14525079255052) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 34288293551) (lf 17623904999462) (lf 34288293551) (lf 34288293551)) (lf 210267)) (node (node (lf 89647) (lf 8950048037044270) (lf 89647) (lf 89647)) (node (lf 108227) (lf 34409063996) (lf 108227) (lf 108227)) (node (lf 34022484661) (lf 16243326221360) (lf 34022484661) (lf 34022484661)) (lf 26222821416)) (node (node (lf 5552520258378024980) (lf 25795002426) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 128667) (lf 11701384664078) (lf 128667) (lf 128667)) (node (lf 34023004861) (lf 17624179203132) (lf 34023004861) (lf 34023004861)) (lf 16520374444110))) (node (node (node (lf 54598796) (lf 17338547081246) (lf 54598796) (lf 54598796)) (node (lf 17062196783) (lf 17488066179144) (lf 17062196783) (lf 17062196783)) (node (lf 28628523) (lf 7331290688813092) (lf 28628523) (lf 28628523)) (lf 213303)) (node (node (lf 5299825134215644166) (lf 32241651752) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5984585725245949964) (lf 15972892200996) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 15195755089) (lf 17616121390122) (lf 15195755089) (lf 15195755089)) (lf 203119)) (node (node (lf 32128196239) (lf 16516057710638) (lf 32128196239) (lf 32128196239)) (node (lf 45639) (lf 8174063136557068) (lf 45639) (lf 45639)) (node (lf 62071) (lf 12943168139314) (lf 62071) (lf 62071)) (lf 17068648362030)) (node (node (lf 14968343) (lf 17482429013050) (lf 14968343) (lf 14968343)) (node (lf 49759) (lf 6626089265810452) (lf 49759) (lf 49759)) (node (lf 9024618093459644) (lf 17624190737512) (lf 9024618093459644) (lf 9024618093459644)) (lf 17074693664880))) (node (node (node (lf 77335) (lf 8740314044999710) (lf 77335) (lf 77335)) (node (lf 17071665) (lf 8951426721556558) (lf 17071665) (lf 17071665)) (node (lf 32823885) (lf 17615046595622) (lf 32823885) (lf 32823885)) (lf 220481)) (node (node (lf 10421728492671524) (lf 32241664040) (lf 10421728492671524) (lf 10421728492671524)) (node (lf 10892383759) (lf 15349720840234) (lf 10892383759) (lf 10892383759)) (node (lf 34557254353) (lf 17617732009002) (lf 34557254353) (lf 34557254353)) (lf 211325)) (node (node (lf 91699) (lf 7190830224801844) (lf 91699) (lf 91699)) (node (lf 108183) (lf 18805186572) (lf 108183) (lf 108183)) (node (lf 33485089513) (lf 16243057784888) (lf 33485089513) (lf 33485089513)) (lf 33337176122)) (node (node (lf 16255314473) (lf 14044563017792) (lf 16255314473) (lf 16255314473)) (node (lf 124651) (lf 16787446984724) (lf 124651) (lf 124651)) (lf 8989227831901374) (lf 17063668109342))))) (node (node (node (node (node (lf 75403) (lf 6767377853209630) (lf 75403) (lf 75403)) (node (lf 5658706694147429402) (lf 17068231528512) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 30724709) (lf 8317825356701716) (lf 30724709) (lf 30724709)) (lf 34560930497)) (node (node (lf 41758355) (lf 17338547093534) (lf 41758355) (lf 41758355)) (node (lf 34544647869) (lf 8953900622737486) (lf 34544647869) (lf 34544647869)) (node (lf 32408718029) (lf 14315952300070) (lf 32408718029) (lf 32408718029)) (lf 211273)) (node (node (lf 31587128971) (lf 17349552955432) (lf 31587128971) (lf 31587128971)) (node (lf 6020121941324106766) (lf 16246161070122) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17624595028176) (lf 8319477576945706) (lf 17624595028176) (lf 17624595028176)) (lf 219517)) (node (node (lf 47277714) (lf 8738942608244788) (lf 47277714) (lf 47277714)) (node (lf 126615) (lf 15961736372236) (lf 126615) (lf 126615)) (node (lf 17625670871272) (lf 16380765699128) (lf 17625670871272) (lf 17625670871272)) (lf 14182435036224))) (node (node (node (lf 40705675) (lf 8878852511131678) (lf 40705675) (lf 40705675)) (node (lf 16794286645) (lf 8951424842508352) (lf 16794286645) (lf 16794286645)) (node (lf 27577895) (lf 8174478674646052) (lf 27577895) (lf 27577895)) (lf 212253)) (node (node (lf 8138255) (lf 24174422056) (lf 8138255) (lf 8138255)) (node (lf 30655220418) (lf 17488603052128) (lf 30655220418) (lf 30655220418)) (node (lf 6597710796861000750) (lf 6909078489036838) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 212309)) (node (node (lf 16015909) (lf 17065815602222) (lf 16015909) (lf 16015909)) (node (lf 13040392777) (lf 14317566861362) (lf 13040392777) (lf 13040392777)) (node (lf 16271059509) (lf 31165804592) (lf 16271059509) (lf 16271059509)) (lf 14182426123294)) (node (node (lf 8202250789) (lf 8881054487193652) (lf 8202250789) (lf 8202250789)) (node (lf 63051) (lf 6909212438330380) (lf 63051) (lf 63051)) (node (lf 66975467) (lf 17618542037052) (lf 66975467) (lf 66975467)) (lf 33337176136))) (node (node (node (lf 54337163) (lf 13215371132958) (lf 54337163) (lf 54337163)) (node (lf 8740697631) (lf 27674057800) (lf 8740697631) (lf 8740697631)) (node (lf 6489413298765219880) (lf 6626916047021092) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 216365)) (node (node (lf 84517) (lf 34124362792) (lf 84517) (lf 84517)) (node (lf 20748875) (lf 14522665423892) (lf 20748875) (lf 20748875)) (node (lf 34288279215) (lf 13079533871146) (lf 34288279215) (lf 34288279215)) (lf 207763)) (node (node (lf 14911036943) (lf 17478134042670) (lf 14911036943) (lf 14911036943)) (node (lf 6128983214411523140) (lf 16799283079276) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34021427893) (lf 16245742149680) (lf 34021427893) (lf 34021427893)) (lf 51167272)) (node (node (lf 25414683285) (lf 28476215354) (lf 25414683285) (lf 25414683285)) (node (lf 49757) (lf 8316450161850382) (lf 49757) (lf 49757)) (node (lf 34560400061) (lf 17623911290942) (lf 34560400061) (lf 34560400061)) (lf 16521179750484))) (node (node (node (lf 47003283) (lf 8739764289181726) (lf 47003283) (lf 47003283)) (node (lf 17062190623) (lf 14595934693452) (lf 17062190623) (lf 17062190623)) (node (lf 62248619) (lf 8316590553594916) (lf 62248619) (lf 62248619)) (lf 210235)) (node (node (lf 60382375) (lf 16520084232232) (lf 60382375) (lf 60382375)) (node (lf 29715958413) (lf 29974093862) (lf 29715958413) (lf 29715958413)) (node (lf 15195218481) (lf 34404331562) (lf 15195218481) (lf 15195218481)) (lf 216433)) (node (node (lf 12869161) (lf 8882977827250222) (lf 12869161) (lf 12869161)) (node (lf 42519) (lf 8174200575511564) (lf 42519) (lf 42519)) (node (lf 66973427) (lf 34406428722) (lf 66973427) (lf 66973427)) (lf 26219679796)) (node (node (lf 10915272581997606) (lf 17483234322490) (lf 10915272581997606) (lf 10915272581997606)) (node (lf 130783) (lf 12251944214548) (lf 130783) (lf 130783)) (lf 13449173378055230) (lf 17488621141116)))) (node (node (node (node (lf 18094597) (lf 8737702704864286) (lf 18094597) (lf 18094597)) (node (lf 96829) (lf 14044568262720) (lf 96829) (lf 96829)) (node (lf 62247653) (lf 11429457447972) (lf 62247653) (lf 62247653)) (lf 34560402113)) (node (node (lf 79387) (lf 8953344424468510) (lf 79387) (lf 79387)) (node (lf 67207868) (lf 17483234328660) (lf 67207868) (lf 67207868)) (node (lf 17349582640356) (lf 12254361707558) (lf 17349582640356) (lf 17349582640356)) (lf 218441)) (node (node (lf 61429386) (lf 17488603052072) (lf 61429386) (lf 61429386)) (node (lf 8389164252632262) (lf 58486832) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64875251) (lf 17623906048042) (lf 64875251) (lf 64875251)) (lf 213375)) (node (node (lf 63530642) (lf 14592710316084) (lf 63530642) (lf 63530642)) (node (lf 23374409) (lf 34396463116) (lf 23374409) (lf 23374409)) (node (lf 17625670340824) (lf 16245742149688) (lf 17625670340824) (lf 17625670340824)) (lf 26222837824))) (node (node (node (lf 72205) (lf 14039999607838) (lf 72205) (lf 72205)) (node (lf 32799285) (lf 17480549974080) (lf 32799285) (lf 32799285)) (node (lf 61198023) (lf 12254091698212) (lf 61198023) (lf 61198023)) (lf 220445)) (node (node (lf 15277104901262) (lf 14592710305832) (lf 15277104901262) (lf 15277104901262)) (node (lf 20746823) (lf 8954181137791096) (lf 20746823) (lf 20746823)) (node (lf 34288819943) (lf 8597928361883686) (lf 34288819943) (lf 34288819943)) (lf 221525)) (node (node (lf 28604977) (lf 7190829419495470) (lf 28604977) (lf 28604977)) (node (lf 32401366733) (lf 31197024312) (lf 32401366733) (lf 32401366733)) (node (lf 34022484723) (lf 13494268229680) (lf 34022484723) (lf 34022484723)) (lf 26213924894)) (node (node (lf 15718443557) (lf 17478939361332) (lf 15718443557) (lf 15718443557)) (node (lf 113363) (lf 17620140072972) (lf 113363) (lf 113363)) (node (lf 13378667733366844) (lf 17620152655932) (lf 13378667733366844) (lf 13378667733366844)) (lf 14595960645708))) (node (node (node (lf 23529856651) (lf 8950045889560606) (lf 23529856651) (lf 23529856651)) (node (lf 33325631) (lf 17070915889224) (lf 33325631) (lf 33325631)) (node (lf 17074703682788) (lf 12941289091108) (lf 17074703682788) (lf 17074703682788)) (lf 205107)) (node (node (lf 59861157) (lf 25795002408) (lf 59861157) (lf 59861157)) (node (lf 61710027) (lf 28362956836) (lf 61710027) (lf 61710027)) (node (lf 8953355324464302) (lf 16378081337386) (lf 8953355324464302) (lf 8953355324464302)) (lf 217441)) (node (node (lf 5444222897855679502) (lf 8880641365023790) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32939281045) (lf 8595176093132812) (lf 32939281045) (lf 32939281045)) (node (lf 8883537143515316) (lf 16386402865200) (lf 8883537143515316) (lf 8883537143515316)) (lf 13424502794286)) (node (node (lf 12943601780884) (lf 34124369978) (lf 12943601780884) (lf 12943601780884)) (node (lf 32815693) (lf 6274108103346196) (lf 32815693) (lf 32815693)) (node (lf 34021423805) (lf 17623375990852) (lf 34021423805) (lf 34021423805)) (lf 32241664035))) (node (node (node (lf 22292997) (lf 14177443814430) (lf 22292997) (lf 22292997)) (node (lf 34275679903) (lf 8951426453121100) (lf 34275679903) (lf 34275679903)) (node (lf 8812479994762410) (lf 17623904475172) (lf 8812479994762410) (lf 8812479994762410)) (lf 219451)) (node (node (lf 7663276583) (lf 17070110579752) (lf 7663276583) (lf 7663276583)) (node (lf 7754883078391948) (lf 34415135782) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 12955628752379952) (lf 8175716430542890) (lf 12955628752379952) (lf 12955628752379952)) (lf 211321)) (node (node (lf 15179472425) (lf 24178095156) (lf 15179472425) (lf 15179472425)) (node (lf 6165082517612825622) (lf 11701116228620) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271069753) (lf 8597929972496434) (lf 16271069753) (lf 16271069753)) (lf 17480966798388)) (node (node (lf 14969385) (lf 34124382266) (lf 14969385) (lf 14969385)) (node (lf 118501) (lf 16787446980628) (lf 118501) (lf 118501)) (lf 34560925375) (lf 13215362732062)))) (node (node (node (node (lf 18619911) (lf 6767790170073118) (lf 18619911) (lf 18619911)) (node (lf 16794286651) (lf 7473268886903872) (lf 16794286651) (lf 16794286651)) (node (lf 64346853) (lf 8174203796737060) (lf 64346853) (lf 64346853)) (lf 17695063007424)) (node (node (lf 41760403) (lf 23369112616) (lf 41760403) (lf 41760403)) (node (lf 102083) (lf 8883532683341908) (lf 102083) (lf 102083)) (node (lf 17349582637260) (lf 12941557526566) (lf 17349582637260) (lf 17349582637260)) (lf 215373)) (node (node (lf 12867085) (lf 7260373530470446) (lf 12867085) (lf 12867085)) (node (lf 8389164117101710) (lf 29980392496) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8813030826419378) (lf 12943168136240) (lf 8813030826419378) (lf 8813030826419378)) (lf 221567)) (node (node (lf 7664330261) (lf 17341499871284) (lf 7664330261) (lf 7664330261)) (node (lf 31765065) (lf 16236615331852) (lf 31765065) (lf 31765065)) (node (lf 33355371) (lf 34423760952) (lf 33355371) (lf 33355371)) (lf 17068653080640))) (node (node (node (lf 73231) (lf 16513910207518) (lf 73231) (lf 73231)) (node (lf 50428596) (lf 8883529998987328) (lf 50428596) (lf 50428596)) (node (lf 64868007) (lf 13491046998052) (lf 64868007) (lf 64868007)) (lf 218399)) (node (node (lf 7824008685366414) (lf 17478939338792) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 60661447) (lf 28356665356) (lf 60661447) (lf 60661447)) (node (lf 34288819887) (lf 17620146888742) (lf 34288819887) (lf 34288819887)) (lf 217431)) (node (node (lf 28592653) (lf 8457466824130606) (lf 28592653) (lf 28592653)) (node (lf 32267148492) (lf 16246165788732) (lf 32267148492) (lf 32267148492)) (node (lf 34021435061) (lf 16792815695920) (lf 34021435061) (lf 34021435061)) (lf 17480961031198)) (node (node (lf 15719492117) (lf 14044563013690) (lf 15719492117) (lf 15719492117)) (node (lf 128723) (lf 17624971929612) (lf 128723) (lf 128723)) (node (lf 34560407277) (lf 8390123615475772) (lf 34560407277) (lf 34560407277)) (lf 17482178690124))) (node (node (node (lf 54861453) (lf 21231603742) (lf 54861453) (lf 54861453)) (node (lf 16545311) (lf 33855422536) (lf 16545311) (lf 16545311)) (node (lf 33349030630) (lf 16239836557348) (lf 33349030630) (lf 33349030630)) (lf 219445)) (node (node (lf 85543) (lf 27669336104) (lf 85543) (lf 85543)) (node (lf 14649952781) (lf 29973573668) (lf 14649952781) (lf 14649952781)) (node (lf 15195757161) (lf 6626916852327466) (lf 15195757161) (lf 15195757161)) (lf 204131)) (node (node (lf 32128196267) (lf 8740316192483374) (lf 32128196267) (lf 32128196267)) (node (lf 8599858840176788) (lf 11288799365132) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 8883537139837108) (lf 16799258171440) (lf 8883537139837108) (lf 8883537139837108)) (lf 14182430317614)) (node (node (lf 8597930391455892) (lf 27674057786) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 66435797) (lf 8596276678510612) (lf 66435797) (lf 66435797)) (node (lf 9024618900863164) (lf 8390126299830352) (lf 9024618900863164) (lf 9024618900863164)) (lf 33855422531))) (node (node (node (lf 28635900563) (lf 8951007962242078) (lf 28635900563) (lf 28635900563)) (node (lf 17480567053470) (lf 17482160586828) (lf 17480567053470) (lf 17480567053470)) (node (lf 16806894157) (lf 6626366559638566) (lf 16806894157) (lf 16806894157)) (lf 213313)) (node (node (lf 14105727525) (lf 17070915889192) (lf 14105727525) (lf 14105727525)) (node (lf 8318658068973708) (lf 28364533802) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32409244369) (lf 17617463572522) (lf 32409244369) (lf 32409244369)) (lf 217465)) (node (node (lf 29655601) (lf 17341499864116) (lf 29655601) (lf 29655601)) (node (lf 126681) (lf 8596687921632268) (lf 126681) (lf 126681)) (node (lf 6777679273082794040) (lf 8601228507404338) (lf 6777679273082794040) (lf 6777679273082794040)) (lf 28505319482)) (node (node (lf 31748649) (lf 17350626701370) (lf 31748649) (lf 31748649)) (node (lf 120551) (lf 8597238751192084) (lf 120551) (lf 120551)) (lf 9024756340341950) (lf 14589757509662)))) (node (node (node (node (lf 37558923) (lf 7471477617092638) (lf 37558923) (lf 37558923)) (node (lf 31291) (lf 14594324080704) (lf 31291) (lf 31291)) (node (lf 64342693) (lf 11704337454116) (lf 64342693) (lf 64342693)) (lf 205711)) (node (node (lf 31253) (lf 23379074088) (lf 31253) (lf 31253)) (node (lf 5840188786643076100) (lf 17349552955488) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15195741743) (lf 16240104992806) (lf 15195741743) (lf 15195741743)) (lf 210255)) (node (node (lf 28595749) (lf 23372788782) (lf 28595749) (lf 28595749)) (node (lf 15187877453) (lf 31972697648) (lf 15187877453) (lf 15187877453)) (node (lf 16808995429) (lf 34406425648) (lf 16808995429) (lf 16808995429)) (lf 26213905438)) (node (node (lf 15719492147) (lf 8739904680926260) (lf 15719492147) (lf 15719492147)) (node (lf 47691) (lf 7331287467587596) (lf 47691) (lf 47691)) (node (lf 66976507) (lf 17617736727612) (lf 66976507) (lf 66976507)) (lf 27700010056))) (node (node (node (lf 9502945590383622) (lf 13215364841502) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 33873296052) (lf 14595931543624) (lf 33873296052) (lf 33873296052)) (node (lf 16270021193) (lf 16377276031012) (lf 16270021193) (lf 16270021193)) (lf 207143)) (node (node (lf 49729) (lf 28476208168) (lf 49729) (lf 49729)) (node (lf 11546532115680324) (lf 15349712975884) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 32139746991) (lf 17624173435942) (lf 32139746991) (lf 32139746991)) (lf 212315)) (node (node (lf 6589011471) (lf 14179586576430) (lf 6589011471) (lf 6589011471)) (node (lf 124627) (lf 34415147068) (lf 124627) (lf 124627)) (node (lf 33484557013) (lf 16380765699120) (lf 33484557013) (lf 33484557013)) (lf 51154984)) (node (node (lf 5552520258781464596) (lf 16518473613370) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 8811378329097370) (lf 8174475721856014) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34560404205) (lf 17624984512572) (lf 34560404205) (lf 34560404205)) (lf 17070130262094))) (node (node (node (lf 13380115) (lf 17475986559006) (lf 13380115) (lf 13380115)) (node (lf 17062196767) (lf 17488603052104) (lf 17062196767) (lf 17062196767)) (node (lf 28087851) (lf 8175715625236516) (lf 28087851) (lf 28087851)) (lf 214327)) (node (node (lf 89255) (lf 33317490728) (lf 89255) (lf 89255)) (node (lf 5984586550283113484) (lf 16246159497252) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 15195755057) (lf 12942094397482) (lf 15195755057) (lf 15195755057)) (lf 205711)) (node (node (lf 13080233331854) (lf 17065815621678) (lf 13080233331854) (lf 13080233331854)) (node (lf 61017) (lf 8314800625960972) (lf 61017) (lf 61017)) (node (lf 65143) (lf 14317562916914) (lf 65143) (lf 65143)) (lf 17343526271022)) (node (node (lf 31224371) (lf 28479367226) (lf 31224371) (lf 31224371)) (node (lf 48719) (lf 11702187873300) (lf 48719) (lf 48719)) (node (lf 130687) (lf 17624996046952) (lf 130687) (lf 130687)) (lf 17349571573872))) (node (node (node (lf 15895) (lf 8881051534403614) (lf 15895) (lf 15895)) (node (lf 17070649) (lf 17070110589006) (lf 17070649) (lf 17070649)) (node (lf 34020383467) (lf 12254360133670) (lf 34020383467) (lf 34020383467)) (lf 222127)) (node (node (lf 87595) (lf 33317503016) (lf 87595) (lf 87595)) (node (lf 14919441935) (lf 14526160865322) (lf 14919441935) (lf 14919441935)) (node (lf 34557252305) (lf 17618537318442) (lf 34557252305) (lf 34557252305)) (lf 212349)) (node (node (lf 15493683) (lf 7261198969503796) (lf 15493683) (lf 15493683)) (node (lf 126687) (lf 12938067861516) (lf 126687) (lf 126687)) (node (lf 34559356649) (lf 16792815695928) (lf 34559356649) (lf 34559356649)) (lf 33874049082)) (node (node (lf 16257413673) (lf 14182002495552) (lf 16257413673) (lf 16257413673)) (node (lf 120515) (lf 34398564372) (lf 120515) (lf 120515)) (lf 34560932601) (lf 17338547064862))))) (node (node (node (node (node (lf 99979) (lf 7471065300229150) (lf 99979) (lf 99979)) (node (lf 5660817894048293930) (lf 17343110484032) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 27576901) (lf 17623363407892) (lf 27576901) (lf 27576901)) (lf 34560926401)) (node (node (lf 77461) (lf 17475986571294) (lf 77461) (lf 77461)) (node (lf 50691260) (lf 16521157984340) (lf 50691260) (lf 50691260)) (node (lf 34020383437) (lf 15965226033190) (lf 34020383437) (lf 34020383437)) (lf 213321)) (node (node (lf 45700746) (lf 17486992433192) (lf 45700746) (lf 45700746)) (node (lf 6020685853485732878) (lf 16795916888106) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17624595026128) (lf 8389846321647658) (lf 17624595026128) (lf 17624595026128)) (lf 221565)) (node (node (lf 63531187) (lf 8879680097648692) (lf 63531187) (lf 63531187)) (node (lf 8670640303869078) (lf 16236615327756) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17625670871256) (lf 14319978842168) (lf 17625670871256) (lf 17625670871256)) (lf 14594751899712))) (node (node (node (lf 44899979) (lf 8949221255833630) (lf 44899979) (lf 44899979)) (node (lf 33341) (lf 16518473629760) (lf 33341) (lf 33341)) (node (lf 29150759) (lf 8315216164049956) (lf 29150759) (lf 29150759)) (lf 215325)) (node (node (lf 16530959) (lf 13218315528232) (lf 16530959) (lf 16530959)) (node (lf 30657317570) (lf 8883536441438320) (lf 30657317570) (lf 30657317570)) (node (lf 6597218146260130862) (lf 8175715893671974) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 214357)) (node (node (lf 12864013) (lf 17340694557742) (lf 12864013) (lf 12864013)) (node (lf 15187876425) (lf 16247773780018) (lf 15187876425) (lf 15187876425)) (node (lf 16807938645) (lf 31703724080) (lf 16807938645) (lf 16807938645)) (lf 14594742986782)) (node (node (lf 8202250773) (lf 16516863017012) (lf 8202250773) (lf 8202250773)) (node (lf 63003) (lf 8316587332369420) (lf 63003) (lf 63003)) (node (lf 17488635880682) (lf 8177093236006972) (lf 17488635880682) (lf 17488635880682)) (lf 33874049096))) (node (node (node (lf 45956751) (lf 8457464676646942) (lf 45956751) (lf 45956751)) (node (lf 17062723131) (lf 16520352668744) (lf 17062723131) (lf 17062723131)) (node (lf 6489131342348980264) (lf 8315765919867940) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 219437)) (node (node (lf 13914661) (lf 25788710952) (lf 13914661) (lf 13914661)) (node (lf 5948486421909898250) (lf 15346766466084) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 8953355324476622) (lf 14316489170986) (lf 8953355324476622) (lf 8953355324476622)) (lf 211297)) (node (node (lf 14910510631) (lf 14042152343598) (lf 14910510631) (lf 14910510631)) (node (lf 6128138514200037396) (lf 9776968768524) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021419701) (lf 16383181627440) (lf 34021419701) (lf 34021419701)) (lf 32263430184)) (node (node (lf 32932981413) (lf 25202746) (lf 32932981413) (lf 32932981413)) (node (lf 24422989) (lf 17624167144462) (lf 24422989) (lf 24422989)) (node (lf 34560391869) (lf 17624179727422) (lf 34560391869) (lf 34560391869)) (lf 17070935568468))) (node (node (node (lf 7400970914441363) (lf 8880501778585630) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25954180767) (lf 8458845240207436) (lf 25954180767) (lf 25954180767)) (node (lf 62772907) (lf 8317827504185380) (lf 62772907) (lf 62772907)) (lf 212283)) (node (node (lf 6587436581) (lf 14596199980072) (lf 6587436581) (lf 6587436581)) (node (lf 31863442061) (lf 29974097958) (lf 31863442061) (lf 31863442061)) (node (lf 15194169905) (lf 6697972791801898) (lf 15194169905) (lf 15194169905)) (lf 218023)) (node (node (lf 17064495) (lf 8953896327770158) (lf 17064495) (lf 17064495)) (node (lf 60999) (lf 8314938064915468) (lf 60999) (lf 60999)) (node (lf 66973415) (lf 6697973865543730) (lf 66973415) (lf 66973415)) (lf 14182431890484)) (node (node (lf 10915272581997590) (lf 32241664058) (lf 10915272581997590) (lf 10915272581997590)) (node (lf 114335) (lf 19878928404) (lf 114335) (lf 114335)) (lf 6885977045520137278) (lf 11978407432222)))) (node (node (node (node (lf 18098693) (lf 8878440194268190) (lf 18098693) (lf 18098693)) (node (lf 8740173365) (lf 8458293873776704) (lf 8740173365) (lf 8740173365)) (node (lf 64344805) (lf 11429459545124) (lf 64344805) (lf 64344805)) (lf 34559353537)) (node (node (lf 15899) (lf 8883525435584542) (lf 15899) (lf 15899)) (node (lf 35395) (lf 8742245438120020) (lf 35395) (lf 35395)) (node (lf 16524545476812) (lf 6626916315456550) (lf 16524545476812) (lf 16524545476812)) (lf 203083)) (node (node (lf 31452649098) (lf 12392874928174) (lf 31452649098) (lf 31452649098)) (node (lf 7825252091006094) (lf 25254721584) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64349875) (lf 17624174484522) (lf 64349875) (lf 64349875)) (lf 215423)) (node (node (lf 92725) (lf 24184393780) (lf 92725) (lf 92725)) (node (lf 31765077) (lf 8315762698642444) (lf 31765077) (lf 31765077)) (node (lf 128635) (lf 16248963387448) (lf 128635) (lf 128635)) (lf 16518897262656))) (node (node (node (lf 39437) (lf 14177439085598) (lf 39437) (lf 39437)) (node (lf 32799285) (lf 8742242753765440) (lf 32799285) (lf 32799285)) (node (lf 61197991) (lf 22026412068) (lf 61197991) (lf 61197991)) (lf 210207)) (node (node (lf 15281266963606) (lf 24184383528) (lf 15281266963606) (lf 15281266963606)) (node (lf 27038279) (lf 14521858017292) (lf 27038279) (lf 27038279)) (node (lf 32409243343) (lf 17617462523942) (lf 32409243343) (lf 32409243343)) (lf 210263)) (node (node (lf 28598797) (lf 7261198164197422) (lf 28598797) (lf 28598797)) (node (lf 54894285) (lf 31733897272) (lf 54894285) (lf 54894285)) (node (lf 33484564181) (lf 14318905096240) (lf 33484564181) (lf 33484564181)) (lf 16518888349726)) (node (node (lf 15718443541) (lf 8742241143152692) (lf 15718443541) (lf 15718443541)) (node (lf 113355) (lf 8319473550413836) (lf 113355) (lf 113355)) (node (lf 13378667731269692) (lf 8319479992864828) (lf 13378667731269692) (lf 13378667731269692)) (lf 27431583820))) (node (node (node (lf 27829026447) (lf 14039999615006) (lf 27829026447) (lf 27829026447)) (node (lf 17062723119) (lf 17345794844744) (lf 17062723119) (lf 17062723119)) (node (lf 17074703682788) (lf 13078728568868) (lf 17074703682788) (lf 17074703682788)) (lf 211253)) (node (node (lf 116901) (lf 16518473613352) (lf 116901) (lf 116901)) (node (lf 54367883) (lf 29973569572) (lf 54367883) (lf 54367883)) (node (lf 8953355323415726) (lf 16790399770666) (lf 8953355323415726) (lf 8953355323415726)) (lf 218465)) (node (node (lf 25681548967) (lf 8951010109725742) (lf 25681548967) (lf 25681548967)) (node (lf 8600134121530564) (lf 5992632050796556) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8883537143507124) (lf 16798721298480) (lf 8883537143507124) (lf 8883537143507124)) (lf 26218099758)) (node (node (lf 16792832795812) (lf 14595931543610) (lf 16792832795812) (lf 16792832795812)) (node (lf 47693) (lf 11289873106964) (lf 47693) (lf 47693)) (node (lf 34019326653) (lf 8319482677219408) (lf 34019326653) (lf 34019326653)) (lf 32263430240))) (node (node (node (lf 22309397) (lf 8458426749328414) (lf 22309397) (lf 22309397)) (node (lf 25819962526) (lf 16520084242508) (lf 25819962526) (lf 25819962526)) (node (lf 121453) (lf 17624172911652) (lf 121453) (lf 121453)) (lf 220475)) (node (node (lf 14105727527) (lf 17344989535272) (lf 14105727527) (lf 14105727527)) (node (lf 8317833031813260) (lf 28364529706) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32409246441) (lf 8316453919946794) (lf 32409246441) (lf 32409246441)) (lf 213369)) (node (node (lf 15183667759) (lf 14180391875636) (lf 15183667759) (lf 15183667759)) (node (lf 111315) (lf 6626363069977612) (lf 111315) (lf 111315)) (node (lf 13237654830239832) (lf 17617465669682) (lf 13237654830239832) (lf 13237654830239832)) (lf 26222821434)) (node (node (lf 31748661) (lf 17074673999930) (lf 31748661) (lf 31748661)) (node (lf 120549) (lf 34398560276) (lf 120549) (lf 120549)) (lf 34291441343) (lf 21225295902)))) (node (node (node (node (lf 3938827) (lf 12390731114526) (lf 3938827) (lf 3938827)) (node (lf 16021045) (lf 14182007217216) (lf 16021045) (lf 16021045)) (node (lf 62245573) (lf 17614509198372) (lf 62245573) (lf 62245573)) (lf 17695061958848)) (node (node (lf 41760395) (lf 13217510218792) (lf 41760395) (lf 41760395)) (node (lf 104131) (lf 8953901428043860) (lf 104131) (lf 104131)) (node (lf 122479) (lf 13078997004326) (lf 122479) (lf 122479)) (lf 216397)) (node (node (lf 28598827) (lf 12392884889646) (lf 28598827) (lf 28598827)) (node (lf 107089) (lf 31197024304) (lf 107089) (lf 107089)) (node (lf 125557) (lf 13080607614000) (lf 125557) (lf 125557)) (lf 26213896222)) (node (node (lf 15718443571) (lf 7473129837336628) (lf 15718443571) (lf 15718443571)) (node (lf 65385173) (lf 16786373242892) (lf 65385173) (lf 65385173)) (node (lf 33355323) (lf 8175856285416508) (lf 33355323) (lf 33355323)) (lf 17343530989632))) (node (node (node (lf 10615528971) (lf 17063668118558) (lf 10615528971) (lf 10615528971)) (node (lf 33873296052) (lf 8953898743689280) (lf 33873296052) (lf 33873296052)) (node (lf 60657319) (lf 14315683864612) (lf 60657319) (lf 60657319)) (lf 220447)) (node (node (lf 33311) (lf 25786610728) (lf 33311) (lf 33311)) (node (lf 30924181186) (lf 29967278092) (lf 30924181186) (lf 30924181186)) (node (lf 32409231023) (lf 8319477040074790) (lf 32409231023) (lf 32409231023)) (lf 218455)) (node (node (lf 28604941) (lf 8738941802938414) (lf 28604941) (lf 28604941)) (node (lf 43603) (lf 16247776401468) (lf 43603) (lf 43603)) (node (lf 34022484709) (lf 34409052208) (lf 34022484709) (lf 34022484709)) (lf 26219669544)) (node (node (lf 15717386773) (lf 14182002491450) (lf 15717386773) (lf 15717386773)) (node (lf 128715) (lf 11289065703438) (lf 128715) (lf 128715)) (node (lf 34560407229) (lf 8601229849581628) (lf 34560407229) (lf 34560407229)) (lf 14596229081166))) (node (node (node (lf 107151) (lf 16513910214686) (lf 107151) (lf 107151)) (node (lf 33324603) (lf 34124382280) (lf 33324603) (lf 33324603)) (node (lf 33349030628) (lf 16789594468388) (lf 33349030628) (lf 33349030628)) (lf 220469)) (node (node (lf 12341799) (lf 28476215336) (lf 12341799) (lf 12341799)) (node (lf 5984586550283113540) (lf 14525085546532) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 15195757137) (lf 7330604299346986) (lf 15195757137) (lf 15195757137)) (lf 207203)) (node (node (lf 32123999887) (lf 8881053681887278) (lf 32123999887) (lf 32123999887)) (node (lf 8600133718083732) (lf 6625950753114124) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 126583) (lf 34421659696) (lf 126583) (lf 126583)) (lf 26218119214)) (node (node (lf 16792832788628) (lf 17070110579770) (lf 16792832788628) (lf 16792832788628)) (node (lf 66435789) (lf 17614236567572) (lf 66435789) (lf 66435789)) (node (lf 9024618898766012) (lf 17624184446032) (lf 9024618898766012) (lf 9024618898766012)) (lf 33874049120))) (node (node (node (lf 55929493) (lf 14589760677918) (lf 55929493) (lf 55929493)) (node (lf 34141461662) (lf 14596203128910) (lf 34141461662) (lf 34141461662)) (node (lf 32825965) (lf 6696735304340518) (lf 32825965) (lf 32825965)) (lf 215361)) (node (node (lf 14107824677) (lf 17345794844712) (lf 14107824677) (lf 14107824677)) (node (lf 106063) (lf 12942100428842) (lf 106063) (lf 106063)) (node (lf 34557254377) (lf 8175853869497386) (lf 34557254377) (lf 34557254377)) (lf 219513)) (node (node (lf 15183667753) (lf 17478939341876) (lf 15183667753) (lf 15183667753)) (node (lf 111255) (lf 17615039779852) (lf 111255) (lf 111255)) (node (lf 13237654827085880) (lf 17623908145202) (lf 13237654827085880) (lf 13237654827085880)) (lf 51167290)) (node (node (lf 8739121705) (lf 17488066179130) (lf 8739121705) (lf 8739121705)) (node (lf 124647) (lf 17616115622932) (lf 124647) (lf 124647)) (lf 9024756338244798) (lf 21231587358)))) (node (node (node (node (lf 40704651) (lf 12390737405982) (lf 40704651) (lf 40704651)) (node (lf 32799291) (lf 8458843629594688) (lf 32799291) (lf 32799291)) (node (lf 60132005) (lf 6626366291203108) (lf 60132005) (lf 60132005)) (lf 206083)) (node (node (lf 31245) (lf 16516057685032) (lf 31245) (lf 31245)) (node (lf 5840189336398889988) (lf 17486992433248) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 14926257711) (lf 16789862903846) (lf 14926257711) (lf 14926257711)) (lf 215375)) (node (node (lf 16012813) (lf 14179586569262) (lf 16012813) (lf 16012813)) (node (lf 13040393801) (lf 32804497456) (lf 13040393801) (lf 13040393801)) (node (lf 16808995413) (lf 25248690224) (lf 16808995413) (lf 16808995413)) (lf 13426109218846)) (node (node (lf 7126927893) (lf 8880642170330164) (lf 7126927893) (lf 7126927893)) (node (lf 63069) (lf 8175712404011020) (lf 63069) (lf 63069)) (node (lf 66451187) (lf 7331843665856572) (lf 66451187) (lf 66451187)) (lf 28505319496))) (node (node (node (lf 9505146761122822) (lf 7190827272011806) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 97855) (lf 27405621320) (lf 97855) (lf 97855)) (node (lf 16270021161) (lf 16789594464292) (lf 16270021161) (lf 16270021161)) (lf 208167)) (node (node (lf 18979) (lf 25195560) (lf 18979) (lf 18979)) (node (lf 11547632702886470) (lf 14525079779342) (lf 11547632702886470) (lf 11547632702886470)) (node (lf 34288291535) (lf 12254897004586) (lf 34288291535) (lf 34288291535)) (lf 215387)) (node (node (lf 14911036971) (lf 14591905009710) (lf 14911036971) (lf 14911036971)) (node (lf 108179) (lf 15972899016766) (lf 108179) (lf 108179)) (node (lf 33484556981) (lf 16793084132400) (lf 33484556981) (lf 33484556981)) (lf 28505319464)) (node (node (lf 25414690469) (lf 17068231524410) (lf 25414690469) (lf 25414690469)) (node (lf 25475669) (lf 17615040304142) (lf 25475669) (lf 25475669)) (node (lf 34560404189) (lf 8317006360119358) (lf 34560404189) (lf 34560404189)) (lf 17345008171086))) (node (node (node (lf 13381139) (lf 7473126884546590) (lf 13381139) (lf 13381139)) (node (lf 16539167) (lf 7473270497516620) (lf 16539167) (lf 16539167)) (node (lf 62773995) (lf 8316453114640420) (lf 62773995) (lf 62773995)) (lf 217399)) (node (node (lf 60382375) (lf 33855410216) (lf 60382375) (lf 60382375)) (node (lf 5984586549879670796) (lf 16247770109988) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 15195742769) (lf 13079533875242) (lf 15195742769) (lf 15195742769)) (lf 209263)) (node (node (lf 16378768215182) (lf 17340694577198) (lf 16378768215182) (lf 16378768215182)) (node (lf 45591) (lf 8596275604768780) (lf 45591) (lf 45591)) (node (lf 65400563) (lf 16241715605554) (lf 65400563) (lf 65400563)) (lf 17480965225518)) (node (node (lf 14962199) (lf 16521157978170) (lf 14962199) (lf 14962199)) (node (lf 65119) (lf 11702189970452) (lf 65119) (lf 65119)) (lf 13449173917031518) (lf 17487010528368))) (node (node (node (lf 11783) (lf 8951420279105566) (lf 11783) (lf 11783)) (node (lf 17070641) (lf 17344989544526) (lf 17070641) (lf 17070641)) (node (lf 32408721101) (lf 22294847526) (lf 32408721101) (lf 32408721101)) (lf 202053)) (node (node (lf 15490603) (lf 33855422504) (lf 15490603) (lf 15490603)) (node (lf 10622897679) (lf 14316489973802) (lf 10622897679) (lf 10622897679)) (node (lf 9023792654438608) (lf 8177090820087850) (lf 9023792654438608) (lf 9023792654438608)) (lf 213919)) (node (node (lf 30173747) (lf 7472305203609652) (lf 30173747) (lf 30173747)) (node (lf 114327) (lf 13075507339276) (lf 114327) (lf 114327)) (node (lf 34559355625) (lf 34409052216) (lf 34559355625) (lf 34559355625)) (lf 34142485562)) (node (node (lf 10985779033827368) (lf 14594320928832) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 124611) (lf 8175713477752852) (lf 124611) (lf 124611)) (lf 34560932593) (lf 17475986542622))))) (node (node (node (node (node (lf 99987) (lf 11978420542494) (lf 99987) (lf 99987)) (node (lf 5660817894048293914) (lf 7262025213843520) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 28625477) (lf 8601224480872468) (lf 28625477) (lf 28625477)) (lf 34560406257)) (node (node (lf 111253) (lf 8742238190362654) (lf 111253) (lf 111253)) (node (lf 34410429628) (lf 17070915895380) (lf 34410429628) (lf 34410429628)) (node (lf 34019330765) (lf 16240104988710) (lf 34019330765) (lf 34019330765)) (lf 214345)) (node (node (lf 61430955) (lf 17350626701352) (lf 61430955) (lf 61430955)) (node (lf 6020685853485730830) (lf 29977240624) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17624594501840) (lf 17623369175082) (lf 17624594501840) (lf 17624594501840)) (lf 210303)) (node (node (lf 32527967890) (lf 8950048842350644) (lf 32527967890) (lf 32527967890)) (node (lf 111193) (lf 16374054805516) (lf 111193) (lf 111193)) (node (lf 17144231350488) (lf 34411153464) (lf 17144231350488) (lf 17144231350488)) (lf 25795002403))) (node (node (node (lf 44906123) (lf 13215362741278) (lf 44906123) (lf 44906123)) (node (lf 32801341) (lf 17068231540800) (lf 32801341) (lf 32801341)) (node (lf 62771943) (lf 8596691142857764) (lf 62771943) (lf 62771943)) (lf 217373)) (node (node (lf 5155429569463331854) (lf 24178092072) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 15696548432578) (lf 8953905186140272) (lf 15696548432578) (lf 15696548432578)) (node (lf 34288819947) (lf 8316453383075878) (lf 34288819947) (lf 34288819947)) (lf 217429)) (node (node (lf 28598821) (lf 17478134035502) (lf 28598821) (lf 28598821)) (node (lf 15192072781) (lf 28369779768) (lf 15192072781) (lf 15192072781)) (node (lf 16807930421) (lf 32779563056) (lf 16807930421) (lf 16807930421)) (lf 21231584798)) (node (node (lf 15719494197) (lf 17066620928052) (lf 15719494197) (lf 15719494197)) (node (lf 6237280849675981850) (lf 8316999649232908) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 129661) (lf 8317830725410876) (lf 129661) (lf 129661)) (lf 34142485576))) (node (node (node (lf 54345359) (lf 8738939655454750) (lf 54345359) (lf 54345359)) (node (lf 17071663) (lf 28479367240) (lf 17071663) (lf 17071663)) (node (lf 33483510503) (lf 8597240898675748) (lf 33483510503) (lf 33483510503)) (lf 216367)) (node (node (lf 5263726380768838660) (lf 14182002491432) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54368971) (lf 14522669618212) (lf 54368971) (lf 54368971)) (node (lf 8953355324476590) (lf 15965762904106) (lf 8953355324476590) (lf 8953355324476590)) (lf 213345)) (node (node (lf 14910508559) (lf 14179591298094) (lf 14910508559) (lf 14910508559)) (node (lf 6128983214411523092) (lf 5780426305054732) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32943483573) (lf 34414305328) (lf 32943483573) (lf 32943483573)) (lf 33337176104)) (node (node (lf 32932981397) (lf 33317490746) (lf 32932981397) (lf 32932981397)) (node (lf 32815701) (lf 5992633124538388) (lf 32815701) (lf 32815701)) (node (lf 34021432029) (lf 8177094309748804) (lf 34021432029) (lf 34021432029)) (lf 17345813477460))) (node (node (node (lf 76309) (lf 8950870523287582) (lf 76309) (lf 76309)) (node (lf 34276212399) (lf 8740320219015244) (lf 34276212399) (lf 34276212399)) (node (lf 65918635) (lf 17623367602212) (lf 65918635) (lf 65918635)) (lf 215355)) (node (node (lf 7661178405) (lf 27674057768) (lf 7661178405) (lf 7661178405)) (node (lf 31867640461) (lf 14525086070822) (lf 31867640461) (lf 31867640461)) (node (lf 12955629021876304) (lf 6909079025907754) (lf 12955629021876304) (lf 12955629021876304)) (lf 205173)) (node (node (lf 29647407) (lf 8954171205679150) (lf 29647407) (lf 29647407)) (node (lf 36375) (lf 11701114131468) (lf 36375) (lf 36375)) (node (lf 17488097961190) (lf 8316454993688626) (lf 17488097961190) (lf 17488097961190)) (lf 26219692084)) (node (node (lf 10915272581991446) (lf 33317503034) (lf 10915272581991446) (lf 10915272581991446)) (node (lf 12391577405141072) (lf 12939141603348) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560931567) (lf 12390725865502)))) (node (node (node (node (lf 18106885) (lf 8948808938970142) (lf 18106885) (lf 18106885)) (node (lf 17070651) (lf 8739768852584512) (lf 17070651) (lf 17070651)) (node (lf 61196997) (lf 6626091413294116) (lf 61196997) (lf 61196997)) (lf 17695063011568)) (node (node (lf 30235) (lf 8953894180286494) (lf 30235) (lf 30235)) (node (lf 38467) (lf 8882982927523924) (lf 38467) (lf 38467)) (node (lf 17349582640332) (lf 6697285060158502) (lf 17349582640332) (lf 17349582640332)) (lf 211277)) (node (node (lf 12867109) (lf 6767792317556782) (lf 12867109) (lf 12867109)) (node (lf 8389164252632206) (lf 28369254448) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64874163) (lf 17624979793962) (lf 64874163) (lf 64874163)) (lf 217471)) (node (node (lf 8202250803) (lf 16516863004724) (lf 8202250803) (lf 8202250803)) (node (lf 25473609) (lf 12938067865612) (lf 25473609) (lf 25473609)) (node (lf 33356411) (lf 34420609080) (lf 33356411) (lf 33356411)) (lf 17068231524387))) (node (node (node (lf 53811851) (lf 14589757518878) (lf 53811851) (lf 53811851)) (node (lf 64061) (lf 8882980243169344) (lf 64061) (lf 64061)) (node (lf 62770887) (lf 12941289087012) (lf 62770887) (lf 62770887)) (lf 215327)) (node (node (lf 15281266963598) (lf 16516862994472) (lf 15281266963598) (lf 15281266963598)) (node (lf 19172871) (lf 15346491738124) (lf 19172871) (lf 19172871)) (node (lf 32409243311) (lf 8175853332626470) (lf 32409243311) (lf 32409243311)) (lf 213335)) (node (node (lf 16009741) (lf 7472304398303278) (lf 16009741) (lf 16009741)) (node (lf 63283919) (lf 13081955302460) (lf 63283919) (lf 63283919)) (node (lf 33484564149) (lf 15968178829360) (lf 33484564149) (lf 33484564149)) (lf 17068644167710)) (node (node (lf 8201194005) (lf 8953897133076532) (lf 8201194005) (lf 8201194005)) (node (lf 128733) (lf 17623361310732) (lf 128733) (lf 128733)) (node (lf 6849877879488034876) (lf 8389848737566780) (lf 6849877879488034876) (lf 6849877879488034876)) (lf 16520106008652))) (node (node (node (lf 14179607584394) (lf 14177439092766) (lf 14179607584394) (lf 14179607584394)) (node (lf 17062723103) (lf 17483234322504) (lf 17062723103) (lf 17062723103)) (node (lf 32273452260) (lf 14315683868708) (lf 32273452260) (lf 32273452260)) (lf 212277)) (node (node (lf 59861157) (lf 17068231524392) (lf 59861157) (lf 59861157)) (node (lf 105037) (lf 14523743364132) (lf 105037) (lf 105037)) (node (lf 8953285932850350) (lf 34404327466) (lf 8953285932850350) (lf 8953285932850350)) (lf 220075)) (node (node (lf 32123999911) (lf 14591908161582) (lf 32123999911) (lf 32123999911)) (node (lf 7755433910044820) (lf 11288797267980) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8742593090398388) (lf 34420609072) (lf 8742593090398388) (lf 8742593090398388)) (lf 13426113413166)) (node (node (lf 16792832795796) (lf 27405621306) (lf 16792832795796) (lf 16792832795796)) (node (lf 64093) (lf 6625951826855956) (lf 64093) (lf 64093)) (node (lf 9024618900871388) (lf 8389851421921360) (lf 9024618900871388) (lf 9024618900871388)) (lf 33337176160))) (node (node (node (lf 47524499) (lf 8739901728136222) (lf 47524499) (lf 47524499)) (node (lf 34141732526) (lf 17069842153548) (lf 34141732526) (lf 34141732526)) (node (lf 16806894187) (lf 17624978221092) (lf 16806894187) (lf 16806894187)) (lf 209815)) (node (node (lf 14107824679) (lf 28479367208) (lf 14107824679) (lf 14107824679)) (node (lf 8318658068976780) (lf 29975142442) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 34557255405) (lf 8386822664648746) (lf 34557255405) (lf 34557255405)) (lf 214393)) (node (node (lf 17064489) (lf 24184386612) (lf 17064489) (lf 17064489)) (node (lf 114393) (lf 6696731814679564) (lf 114393) (lf 114393)) (node (lf 13237654830239800) (lf 8316592432643122) (lf 13237654830239800) (lf 13237654830239800)) (lf 51155002)) (node (node (lf 17068585) (lf 17349552955450) (lf 17068585) (lf 17068585)) (node (lf 124645) (lf 12251945788436) (lf 124645) (lf 124645)) (lf 34290392767) (lf 14039999598622)))) (node (node (node (node (lf 19668491) (lf 7190002638284830) (lf 19668491) (lf 19668491)) (node (lf 16021045) (lf 8458431312731200) (lf 16021045) (lf 16021045)) (node (lf 62245541) (lf 11704335356964) (lf 62245541) (lf 62245541)) (lf 17694793523392)) (node (node (lf 21247108234) (lf 23372782632) (lf 21247108234) (lf 21247108234)) (node (lf 100933) (lf 8954176305952852) (lf 100933) (lf 100933)) (node (lf 17075330639) (lf 14315952304166) (lf 17075330639) (lf 17075330639)) (lf 218445)) (node (node (lf 16012837) (lf 8949223403317294) (lf 16012837) (lf 16012837)) (node (lf 10892384841) (lf 31730751536) (lf 10892384841) (lf 10892384841)) (node (lf 16271074901) (lf 16241715602480) (lf 16271074901) (lf 16271074901)) (lf 13423693290526)) (node (node (lf 8201201189) (lf 14042957649972) (lf 8201201189) (lf 8201201189)) (node (lf 111317) (lf 34396467212) (lf 111317) (lf 111317)) (node (lf 32302651) (lf 8316593774820412) (lf 32302651) (lf 32302651)) (lf 17480969944128))) (node (node (node (lf 10615528967) (lf 17338547074078) (lf 10615528967) (lf 10615528967)) (node (lf 66158781) (lf 8954173621598272) (lf 66158781) (lf 66158781)) (node (lf 119401) (lf 15964957597732) (lf 119401) (lf 119401)) (lf 204069)) (node (node (lf 49695) (lf 18904104) (lf 49695) (lf 49695)) (node (lf 14114132549) (lf 18812268556) (lf 14114132549) (lf 14114132549)) (node (lf 34288293583) (lf 17623368126502) (lf 34288293583) (lf 34288293583)) (lf 221527)) (node (node (lf 10562741395805196) (lf 8879679292342318) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 109267) (lf 16795921606716) (lf 109267) (lf 109267)) (node (lf 34022484693) (lf 15968447265840) (lf 34022484693) (lf 34022484693)) (lf 51147816)) (node (node (lf 5552520258781471764) (lf 14594320924730) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 104091) (lf 5992769758186510) (lf 104091) (lf 104091)) (node (lf 34023008957) (lf 17623910766652) (lf 34023008957) (lf 34023008957)) (lf 27700019278))) (node (node (node (lf 107149) (lf 17063668125726) (lf 107149) (lf 107149)) (node (lf 8471207455) (lf 17350626701384) (lf 8471207455) (lf 8471207455)) (node (lf 120427) (lf 34402758692) (lf 120427) (lf 120427)) (lf 210231)) (node (node (lf 27024935) (lf 25202728) (lf 27024935) (lf 27024935)) (node (lf 5984022775292528652) (lf 15349719267364) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 15195757105) (lf 8315766725174314) (lf 15195757105) (lf 15195757105)) (lf 209257)) (node (node (lf 32128196263) (lf 8951422426589230) (lf 32128196263) (lf 32128196263)) (node (lf 45651) (lf 6696319497816076) (lf 45651) (lf 45651)) (node (lf 33354359) (lf 34423760944) (lf 33354359) (lf 33354359)) (lf 16518892544046)) (node (node (lf 14968359) (lf 17344989535290) (lf 14968359) (lf 14968359)) (node (lf 33880910028) (lf 11427312061460) (lf 33880910028) (lf 33880910028)) (node (lf 8918858818762940) (lf 8390129521055848) (lf 8918858818762940) (lf 8918858818762940)) (lf 34142485600))) (node (node (node (lf 28501420690) (lf 8458839066191902) (lf 28501420690) (lf 28501420690)) (node (lf 98881) (lf 8458845508642894) (lf 98881) (lf 98881)) (node (lf 29678157) (lf 7330054006658086) (lf 29678157) (lf 29678157)) (lf 217409)) (node (node (lf 14107828777) (lf 17483234322472) (lf 14107828777) (lf 14107828777)) (node (lf 14919441995) (lf 14525087119402) (lf 14919441995) (lf 14919441995)) (node (lf 32408720081) (lf 8316591358901290) (lf 32408720081) (lf 32408720081)) (lf 199555)) (node (node (lf 10703754299202600) (lf 13218317631540) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 126675) (lf 12250870472716) (lf 126675) (lf 126675)) (node (lf 13237654558650424) (lf 15968178829368) (lf 13237654558650424) (lf 13237654558650424)) (lf 32263430202)) (node (node (lf 16257413685) (lf 17488603052090) (lf 16257413685) (lf 16257413685)) (node (lf 118467) (lf 12939141607444) (lf 118467) (lf 118467)) (lf 9024755801373886) (lf 16513910198302)))) (node (node (node (node (lf 44898955) (lf 8456640042919966) (lf 44898955) (lf 44898955)) (node (lf 32799291) (lf 8740318608402496) (lf 32799291) (lf 32799291)) (node (lf 29151847) (lf 6696735035905060) (lf 29151847) (lf 29151847)) (lf 203023)) (node (node (lf 9998691924977676) (lf 17065815596072) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 30791801541) (lf 17350626701408) (lf 30791801541) (lf 30791801541)) (node (lf 14925209135) (lf 34403282982) (lf 14925209135) (lf 14925209135)) (lf 216399)) (node (node (lf 28604971) (lf 14591905002542) (lf 28604971) (lf 28604971)) (node (lf 15187877449) (lf 67151408) (lf 15187877449) (lf 15187877449)) (node (lf 16808995381) (lf 25517649968) (lf 16808995381) (lf 16808995381)) (lf 26213912606)) (node (node (lf 15717393957) (lf 14592713467956) (lf 15717393957) (lf 15717393957)) (node (lf 47643) (lf 8316449893414924) (lf 47643) (lf 47643)) (node (lf 66451179) (lf 8176268602279996) (lf 66451179) (lf 66451179)) (lf 51167304))) (node (node (node (lf 41754251) (lf 7261196016713758) (lf 41754251) (lf 41754251)) (node (lf 17071675) (lf 16520084232264) (lf 17071675) (lf 17071675)) (node (lf 15194165801) (lf 34402754596) (lf 15194165801) (lf 15194165801)) (lf 216361)) (node (node (lf 20003) (lf 32241644584) (lf 20003) (lf 20003)) (node (lf 11547632702886468) (lf 34397005326) (lf 11547632702886468) (lf 11547632702886468)) (node (lf 34288291503) (lf 22831718442) (lf 34288291503) (lf 34288291503)) (lf 218459)) (node (node (lf 6589009423) (lf 23379087406) (lf 6589009423) (lf 6589009423)) (node (lf 109141) (lf 16243326232126) (lf 109141) (lf 109141)) (node (lf 33484548789) (lf 34411153456) (lf 33484548789) (lf 33484548789)) (lf 25186339)) (node (node (lf 32932981427) (lf 17343110479930) (lf 32932981427) (lf 32932981427)) (node (lf 25475661) (lf 16236883763214) (lf 25475661) (lf 25475661)) (node (lf 34560404157) (lf 8319480261300286) (lf 34560404157) (lf 34560404157)) (lf 17482447125582))) (node (node (node (lf 40708755) (lf 14040004859934) (lf 40708755) (lf 40708755)) (node (lf 33324591) (lf 14183617829964) (lf 33324591) (lf 33324591)) (node (lf 65919723) (lf 8597928093448228) (lf 65919723) (lf 65919723)) (lf 220471)) (node (node (lf 60382375) (lf 34124369960) (lf 60382375) (lf 60382375)) (node (lf 5984586550283110412) (lf 16795915315236) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 15195230801) (lf 14316489175082) (lf 15195230801) (lf 15195230801)) (lf 211313)) (node (node (lf 16380782793870) (lf 17478134054958) (lf 16380782793870) (lf 16380782793870)) (node (lf 42567) (lf 17614234470412) (lf 42567) (lf 42567)) (node (lf 66974455) (lf 16379155083314) (lf 66974455) (lf 66974455)) (lf 26219672628)) (node (node (lf 31224359) (lf 17070915889210) (lf 31224359) (lf 31224359)) (node (lf 48671) (lf 8315214016566292) (lf 48671) (lf 48671)) (lf 13449173917023294) (lf 17350645315704))) (node (node (node (lf 77459) (lf 16513910226974) (lf 77459) (lf 77459)) (node (lf 17068593) (lf 17482429022286) (lf 17068593) (lf 17068593)) (node (lf 34019333837) (lf 12941557522470) (lf 34019333837) (lf 34019333837)) (lf 204101)) (node (node (lf 15488523) (lf 34124382248) (lf 15488523) (lf 15488523)) (node (lf 14918915599) (lf 14527771484202) (lf 14918915599) (lf 14918915599)) (node (lf 17624595028200) (lf 8317828309491754) (lf 17624595028200) (lf 17624595028200)) (lf 215421)) (node (node (lf 30176819) (lf 13218323922996) (lf 30176819) (lf 30176819)) (node (lf 126663) (lf 13487825772556) (lf 126663) (lf 126663)) (node (lf 34559349465) (lf 15968447265848) (lf 34559349465) (lf 34559349465)) (lf 26222825536)) (node (node (lf 8202774059) (lf 25795006528) (lf 8202774059) (lf 8202774059)) (node (lf 16661580728514) (lf 8597925945964564) (lf 16661580728514) (lf 16661580728514)) (lf 34560932545) (lf 6345165384997918))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0861915ac52615a461f1f0861d185c7c218546231f08621189c7c21894bf31f18bf12f8c7c62f84beb1f18be9058c7ca05841571f28155056c7ca0564be71f18be52fbc7c62fb5d8b2cd9d89736cac67365cf72c28b067658aba73d5df70b59df5059c7ca0595e4f3548011057c7ca0575e4b74c8ae1791c7ea2265c5b2b29c59790ca822989cad78fc8f674a5e3b21488a178dc7060445ca70d6836a6255c8b04480e20044d531f29ca5352ca4e722468b1c5866a1e788e614c9e361a28d523528d9e3788e063498b5a04e85bd78dc79e04d81322d685be3818d2f3678d2d722c66a1e7845a7225e3376c8e0571ddc763485e2f24a89cd78ac8222275c8b2d580da7225e2706a9959788cabe787cb0a2c48a5e7155c7b71e857101fc07e0045e131c89e11786c3e62ac8ae1785caae2c7879e1168a3e784dd622d55e0f3768ad9782c63a76f5e076fb8501780c6522745dff71285012cfcb3e2ce87fd77ec65a1744d0f3788d0d2a2ca722a24c5733d8c55767cb361359d9d77dc1aa63e5df32998a8672b5def2ba8dd6383ce121ee8e0e2ef5deb7138ae9779ca722c25c632ca87ba12a8ab62ef4ccb7188cc9778cb2a12a9d0d777ca722c15ddb0409dd71f2808a0559dd30499be5773c7c62588be22fa86fe136809273e5dcb0f98ab22ba46a31cb86a1771c7ca258808e2f886fe73e5dc319a868976fc55615e5cef1ca9ced76ecb12215870976dcbf6760cabe2c24c3b14c85712a2cc0e76040030008d8630e46a32a286a176ccd9e3544d373848d3576bc7ba2ab89322748bc67278dbd76acb027369c55767c7c67675cef19b9ced769c6ba1ad83cd768c66a1c680da29187921a35d9f2fe89662fa4dc73728dc51bac6ea1c18b09766c7aa2428b9d765cac22238b01764c89224089fd763c03e5bc5d8b1f18bf62af8be5760cba27608b0973bca6e73b46a319b87a61a85d8704087ca055811201f9d7d760c90223d9ce575fc0de0045d7b06a83cd323cdca3235d7719b86a1758cae237ddd6237d5d737238ce575bdd4e2b840e7039801175ac58e1dd5d6729887fd758cdfa3765d5f2c88a3e756c4322d55d571cb8111754c66a28e868d753dbde3765d4b305851571acaae71a5d470f29d431039d3f32c9d3b37e8cc974dc66a14c8685724cb1e7244caf3848cad25cc97274a5d337278dd574bc556356ce1235686d574acac62b287fd33cccf633c5d273878d3f3728d3d748c90a747c6621775d1b2a287a62e95bc72ac83da6f15d171188515744c71a1e7866a28e8b5604d868d743c2f66f446a303a86a1742c726741c8762ba5d031c786521f35cff2ce8ba573ec65e1885cf722487fe23d8b3e2e75cf3208819573bc7a61a84c6b33d8c6973ac7722e94cb73788cb5739cac22ae87fd712dc4a3835ce31f184d22f987720565cdf2d18b421ff5cdb19d8b422895cd7205889d734c66e1e886a1733c66e1a85ccb20589151a6c66e1a64d9b3678d99731c7c613589662fb5c572249c5570bc84e2059c2d730c97225f87fd72fca5e29e87fd72ccc022af87c62958a6a2cd9cb172ecb221098b5572dc2f66b25cb32f89caf25389561ff5cab1cc8111729c12a01f815532fccf632f4d477188d45728cd8a727ce123835c9b1ea890a2ea5c971ee8ab61258bbd724c7ba2ad84c22ef5c8f37e8df5722cdfe71b868d721cd4a2d58de237f5c830bd836d71fc57e71ecd4671dcdfa3425c731cc9c5d71bcde23525c6b1ee8b1e7118bbe719cdf6718cdfa3855c5f0408111716c84e2f85bdb6f68df5715cabe1f1888e1ff8b462538be1714ca5629a87fd319cd9e3194c4737e8c45713cd9a3678de9712ce123385c472c78b5521ac12a056486721a88661c25c4321a81c136cc7e606f494736c894570fcb92209892170ec8322a5438303083823684d033618d0170dc062170c5c2173877514ec51a1a0853970cc81a2275c2f276889d70aca1a0c25c270ab81c52c5c16e4b74b072c186e62c55c231ea8ba5707c8ca0835c1b00f8215705c03e3744c9732582ed153c522172854d2ecc3860684ba32e8875e2ec4def148854d373c84e2274cff33f8db63734c7337b8c71217c83a067461314986122178569230c8be2308775704c0c20c14c9731c8dee3244c3730d8c95703c52220e8545702cbd630a5c07148883a1524dd32318215179c7a217445db179875a1764cfb3748cf9700c83a0665bff23480520854da3286831130cc836068492730c8da21f4491f24787da2494c5b3848c596fec81e2255bf720a8b9d481d2064808a3a4785bf301288c60865bef3778de233a49f727d8fda42b887a42a4d133728d116fad02a410887640f49f727d8ff221d8fed27dc87e220910d22ac9f6229c8aa1f588a56f9c12a0045be33639bdf37e8d45312cd4a3788c496f6cdfa363499b16185ad265c99a1f989956f5cc663678e216f4c11e10b840d6f3c04e0855bcb0f4847e6f1c2f60f25bc30bd841a0db5bbf00e80421dd5bbb030830d) (ReplayFast.packedGroup 6 0x1fd8991790c1c62b288622fc4dfb7908dfa281605b2ea8dfa2e960571d18601814c1621db8702189604f2098a95812c59a0045e7712f8942155858679d860d01fe02601f4dfb2cd9e3e37e407f01f9be78099be6057604774a8bed810c082004603f2c88b5525ccbe625c8be979ac5321de899a3489e6971ec55671e85723428d2204c899980ecb2a38360371da85d180cc5d21da9d9980bc24e60f5f8b1fc8a9d75bcaae75b4cbf7188cbe7e2602b71890f9809c1260418159808c8f2805601f0049dc70499dc5806c12210c8b227fc60172b88df62d84ca776880da10b82f632960137788cca718600f161818d802c08a057468b19286897fcc2f61299d427f7580b7fc9809801c4ca800c08a0585f177c58ae97ffc92a2f85ffb132816174bc7b674b5ff725989fd1b5c7b615586d57fcc1366d85e2f2369e2d7fbcb222398b597fac09a0575fdf03d9fdd35accda35a5fe71fc89197f8c2f612984326b24c63318814d353c78a14c8d4d7f7c4a66f15fdb1e09f817f5cd7238159f312881fa67c5fd31a38ca7329836d5c4d71208c99990aac2aa0825fcf23c8b597e0ca3e7e05fcb28f8a3a4cf5fbf7ef9fce7f2998209796cd7f3c21e09282465b65fcb08b82325bd5fbf7ef985e5a7823a60b5fbf7ef969a09498397f1c21e09382466765fc308b82366985fbf08982225aa56e7087824a5b95fbb7ee84aa130900176bc87676b5fbb12e84a212f9071795c5567955fb72f19ca372887cd7ecc85621487090acc2b21865faf1de868d0acc2b21855fab753868d7d7c81a7d75fa708b82466675fa32ad8e0f38387cd7e7c82e0685d6f1de9d6d7e6c5327705f9778c9c45792cb1e7928bbd7e4cae27e3dc4e1f34cbf32f8e25329ddb23295f8b12a9bc5720c4327205f877279c617e0dd627575f7f0bd84aa2ad9de274f83c97dec9662fb5f772c784b673e9c662ef4aa72588aa57dcc9662fa4e0f3838d897dbc88e2c15f6b1ea890a1745f6728e8ae17d8c9261625f5f2058ba17d6cb1e3524c6331886097d5cb2a12c8bbd084c03e0845f5325a9f4f195861d7d2c52a1dd5f4725886157d0c84e7375eb312c9eb17cfdcde2f85f3b0128211756cc067604d7b2c89d59340cd7a34085357cdc9862fc497b69f86825f6496f25e896e1ff5f331a68b9e7cbc82a1515f2b15a8709353c68635385bd7c9c78a2668d4e1a15f237538ad97c7cb2235b5f1b34385797c5cd5e37a5f1303d9c922ad8d623865f0f1039f0b3368e097c1c3da2b85f033548dad6f0c7a2734869e28a852e6f05eff1d185b578fc90278f5efb1618d6d7bdc90a1988a0d7bcc73273d5eef1558de179bc77a1c4864614c9e6d7bac54a20a85dd73dcc0e73d409702580117b9c8827725ee33008abe2c44db72af8db57b7dc5a2275edb2fd8b367b5cabe2f85ed32ad9e5d7b3c066182483b20e8ded7b2cd3e3655ec718c8de17b0c8ba2465ebf14b8a2a1a65c7f14c878a71f9dc175bdd6e1a35ebb24a8bb9749c6027498bb97adcb1e7a8caae7a84c6334f8c617acc9322f05eaf2c78bb97aacb0e21b85797a9c6d22b85ea324b8bb97a7c7462ee46d71b58d1215e5e9b3859e977239cf97a4cb1e2ab8bb97a3c7ea2a45e8b261861d7a1cb2a7a0caae2ef5e7f15586056e4c5426e45e7b209891500dc0360185be36f8868579ddd261804d4f34a8d4d79cccae6f15dcf1de8a467735d8b1359d8979bddc26f79e6b36387cd71ec78a14c9c7a7705c7715c9c7616a5e670418011798caae797cb1e2ef5e5b1db8625795cd62386860d788c8321515e1f75386852a9c58e1854a9b2a987de2a65e131de8a3a773c7ce6f8868d771c10603240030008d79764c81e1515cfb1e78b2210f8b55729c03e0185bc36f08ad9722c87615f5c5723282156f0c6ca15c4e132cd8be137ede422f84de31618601377c58e1864dcb24c84be2f14dbb14f869936dcc027874daf1cb9c8936ac7327884da71e09e11367ddc67734d873009c5533dc3d26f04bcb0d99ca50c0c7c273e41b33039d91060c1820c0417f05f81b114dc51a14d46071ed86051a3c66a1a3468719a86851a4c66a1a447cf1ec87cd2efc7ba2ef414f1ef814d2f0c7ba2f04bbb1ee8bb9183c7ba2f2460b1ed860d180c7b6180418f1ed860905ec17a0634cdb33d8cd932accf632a4d733678d71357cd9e3574c533678c51345cd9e3454d2b3728d29321cdca3214c7f3728c7d358cde23584d833788ddd328cde23284d6737e8d65348cdfa3484c9f37e8c9d35bce1235b4cc73848cc5337ccde36e4d7f3378dad310cd863104cc336d8cc11f4cda61f44d7b36a87d11d3cd821d34d7735e874d35ccd7e1d34d6f35c874d359cd761d346d735986d535acd6e1b54d6335886d5357cd6a1b54d1b35786d5162cd1a1625d031ec9d01794c0060c45d9704081592f1c7ba2f15c5b1f19c5921ac7ca21a454b1488549289c67628940cb19e80c91aac66e1aa469f19b869d1a9c66e1a945431488541151c522151461b)) (q (ReplayFast.packedGroup 6 0x162620f1f1a21120cc46288346971de8695102c8321025c972c79c95888c39230c621f2ca848a7a0621b24ba0562f0604b812861d2fadd021948d9637189d52b1caca2b19cde72b8be9180c63a1558601758caae7589c45885c3aa0e58a1a2a45e4f0409e4d884c67214987322af8709883cc1229c8ba167fd9fe6a182226d3620b3068515881daf20ca9b69721c7121e38a3a721868d6edca3a6ed620311e851187fcabe301a13d87ecc066c4c4ce14459636c49a82075996187dc5221fe87e21cb869e1a680ea2a561f31cc9d596e6db9a6a089ae6e761ef82197f20c897a5588c98e1894cab24d892e3ae46fb1be852a149a1ee32a8bfe305a1f205b8f9a3e78f3e3eb811a1c98aae03d9dca1308dd63169c9e0538bc6019892a24b962132ac5161f89d16067a1ee1be87ee228800e0028142105812e87d816e3e78ece3e08a460fc8ca987dc52214a86721e9872e1a68b6e0f1877587cc16e833e0ce3e661ef05b8e851bec14230485161cc8c12148a12e003800a04b86fa118a1eb03b81111bec52a19c86fa1c18b0a2db8b961dd61e70028062878c6627da61df061a0ba098a0d9876c322875e1d2670824e65f61d308782366924f53315813d3cccf3218c86463cd4f333d4863a3cc5f6b148852a7da61cf197a1c5872c52214a87aa24285e1871c52a1499f4586bc16e3995e1329c873276d56231898f6d166c08616686192d8cc027b548bf6c5891222f8be11a5c7121f3440b1a58549101c40a1d284052d4cb521ce8b6157cc72278442ab01282a9577d56a58c9c1656bd5de56b95f2091959156bc22256b55df588959a08b95dd58ce1ae87182460989631871d59a09595b9562c29a562454f20a854d870c95e25487fd86fc16e42261bb05b90953adceb61ff61ab86a820d86dc0ae28061b308587f600455af08795ad86bd66a588824e56b61ab1f68199869c03e08261a305a910955dd616096965955ae1a255a9576091955d868e1a2566825256b61a3092825e588619f3a18011866c05a79ac72679a616f208819959ec7e6246565721881c158ac16e41a55cb5729629589c16e38e55d359e9625572d5d257281da59555d307581ee574567b59481ee59e55c7420853241d55a785b9095562d58a585959a07395c5562d5a656281e257255a707581ca569619721681c1864d26205b9005863c16e424618b21881b958ad5c658a81de58561870f1a18e862a186585618f0f1959a56981d68609589862c1ca078a182572618707383c6571a18321681bd85fc71e4fe617b05b8fd585dc4c212a904d85cd08e05b944d85bc4a64e0616b008828e212817d859c16e51561633f5816e465615f2c48b0a2239cbd856cd7e31e615747ea15305b8ff5853d17a852c16e3f443c70f1965658581e6569614721e82d6850c3e6691613f1cc8b1156cc34a0d498bd0f1c3c658a81ea56643c707881ee56c43c30f186d20f057df84f97de0d7988184fc3320cb9799802c4ca802613b2508bc1709c55618e8605530cf56004548b2189c2551fd48a51f863a53061370d483266155473193947184cc63618f947951cc6421949471522c63219194896c5c8ba244580760198ca0d49b1584bc72a1e98a6e1a6495b2568566185612b2078549353c716353612720588262c061231c7a11f18e87cd011c0be0118011846c71e1e087cd7accb2a7ac61177189239844cab22208ae57b2c64224b86b22ee86b61b287ce7b286011acce1e3888d3e36686021ac87cd843c71e1948e0d842d6f6617826669861077648b0d840c8c620b891983fc87a21d91ad83ec3e606a993183dcdc636560f320a88322e85e6b1919e6983bd15e21d914d83ad87e0979715611d84667598b60879a5d611e0ea088824661160eb61b822e663421323282115acd6b262d973a0929a5d5ace0ea5c182465ac60eb097825261b60e71ea890e2ea60e30eaa0df030831582ee0de82e96da08d96a982ec24282e60df5cf98ba08c99d9836e0da08e825e61260db5b8822e5ad60d707481da61760d30028061833cf9e21d8f3d832c82e06660c7830a0c63d0864e3cc60c719486463d760c33e68f3e18f8f6d82fc16e4174cab0628ca982ec26660e60b72329c1982cdf9e6c060af68d9a520ca83226ab8c3261f5bf71e98a826fd8699100da2268f840265f4cab76880da3558caa0dd609707ea095634d84e634822a61e60ab5ae98d20969879829dbfe232a0a36f38775827c2ce6615f8f7e38ae9826d22a07e92dd825c2c660b60934d382f64f34cb30489fde1298cb160cd8328249a2e0879889824c22a08d985566bc00603b583366b997a0939831823cbfe144608b1a680ed821e086822988e0d69795822c3560d497e5821dac25f7836a620608382096a208796ed820c23208998555b4d6d265e824a60c4cb332c9d3a101607f1e6805a04f607b1e989022a08b9d81dcbea2fb8aca73760731df87cd81bc4d201f606b1df864e1f360671df86461f360632ac9041817c7ee) (ReplayFast.packedGroup 6 0x4658d123799ee58e1c82a05aa37205b8ab203d86a250d866a1c987be46588820f99f161558d9e50a638321e9dc9726cb362fe9c9977ccb362fea27677c8be1367cb36367637f6ef80612b1cac62f9637b194864e4fc637774e841137ecb362fe8df98dbc63a50b62f70b8a2f58dac5323d64dfb1988dfa7664cdf3378c79780c8767805e231a79e227335def2ab9ded8d6cbfa259890a1988a0589dcbfa2cd9d99754c09225a830120ac16a20a8aa705b945120ac16a20a8aa605b944a2ac871a28e878e4ff88767544aa789d882a1c6866a05a86628dc816e2ac8aa63759ee64654aa703d87be7278d5a72485521558aa65155d532b68dda6f79c8e23a9d5204d8b5120ac16a20a816e50d482b20a8ad230b816a229816e8d6944a83f9b1d20ae27605a87be198879e8db872620a816e4bf8a3e11683da78580f62ac9f065158dd63769c8e2d5874235685521558aa72a9942920ac16a89d87a21cb80ea7338a2a05b91968da88298dcc16a8dbc16e4ff4577155862e15d636b3769c8e73e937177ac7ce21e8ab20f99de989dc16a05b9416465a2764dc5d7b03d84ba75e627720a8b221e78dda723a27520adee64ff482720a88261a663674bb9ee6452636328f9f058d7c3e6468635b0f991958d5c3e645a4c6318f855601c8c61377c65a3776353024861953bc8762209199524c7e62455483520865218e94ed520d49219094818d1c0f605363430fca3418bec8c66f35f9b19193f9351de62351a2e1787c8ea6da4c6312b89363184457115a3452c9c43a2d6478b06298950f2ce063669d0102dc78a1c6866a03d8ab21ef88827879ee68be9f163758dda1568cae7279bde0f29e827e68b2602d5f671c69f657b9c7267b9634f04880f63168cae331814e0f3841201981a607d82b97badeea1755cbb28e9cb92a3c66217646ab2a3853f14f86a98d2c58e19685dd8d1c8ea2d462533138c5634a8e0a8945eef18b9eed8b8c78e8b863432208add8cfc63e274633b1e39cb98cdc58e8c75fcb1e09f931c89f9170ec69e70e9ccd16ac7962d6874616a566f1ae966d2bbc8761c98d822bb86ca74256870fc9685060c87a21d918902dc0b60605ebf0f991897a9dea67f2935137bc82a37b4d9f2fe8d9d7a9c31a7f28a465444897716889530ec64a30e568721e8add59bcd827a9563b59b963a09596852bbcd823438aee7af85711afc6be359633308798c12b8cab20f88ae1890c796890632f8cb92b20ba91358cbc2d20b691f18caca3a2d563270b291358c8ca862999cc189fcb221e5a27d378c2c6694449f1618d3635b86be3784487121937212793d5121c48612d94558c7c9628a7631b6bd835e62a57df5f798966ac833a5fb4d7b7c38d792a5c7e21fe8a958c5c1c61598862189631321981c18b7c7d68b7630f1fb87fa2b3a2398c2c7e21fb8895588c7ee14987f614a96218c1c47a7a163031339f79278c9e22f862ff3588d7583ce0f237b62fb2ab8b2a12d9ded8bdc8ee27560e383883998bcc7da1f78b49014c0520865fe71f79fe58bbdbfe1dd45bf09198d516cc5b21cd85bd8bac4a613093d58b9c9a221ea0ed8b8c71a75462df1f98911813e2c681362db1f687f22a462d72c88b1e46162d30b89a918b3c6de1dd62cb1f19bfe00f87762d182158b1c7de1fc89117c7c7be7c762c31c6872652362bf80691791acc58618c89421ac8bc58aec1aa65962b7231820d8acc63281c62af3028515021c08600462ab30285118a9c8f21158b518a8e2a212d84c649062a34f584ae4af629f197861d8a6d9e66678246614602328fa0218a5c96a024861d787c8821e28532787629307e999d8a3cdf27279c918a2c7221df8a466f8628707e99e589fe24210e81fa89f628312c8e0d890cb2289d5a078909a0589fdf0a104627b12d9e8589dc43a7f362732c78e0d7c1cab27c15be319185326f887cd7e2c7da7e2626f133a08d89ac42a899c1fa104626320d8bad897cdf62b74cef0b6848224d85022748dc633b625b125847e41c62571118a3e2d55d731409d722d4600f24da00d7ffcaaa7ff62537bf8b59893cdbe3709c9e3488bbe7bfc73a7bf624b61c9fc266462478918a3e28e92f9891d30a2919441890d9c22b59a1188fc7da068623b14986721c262371df9d0188cc7c619b87a62cd9bbd787c71a78758d3634a232093821e68462336a98236666622f1f687e62285e3703f80c91bcc6da1bc81116c3c6e678d57cf6959a661a097cd30ddb265fd86826c34a432cd89662fe8be128bce1674e840d1f4c66a1e28d65060ca4228b818230d87d12b7cade1ad8aed787de1e2bb5f1f0489f1d0e5c3aa0e58a1a0c5622b3988011051c7be161855615c8d0634d8d5a0518605889c78a7e661130f9a11175bc72275b4cb30bd8cb17fbc7967fb5ff30489ff1741c71e7415dcf1c89dcd71fc71671f4dab3008da985dc49685d547f51c947d84cc64284c4dcb2ad8dc9884c10605555b30d695b17f0c21e7f05fbb2ed9fb9162c51e))) (q (q (ReplayFast.packedGroup 6 0x2c8843a89958bf2c8843e047840d623da521419a3d2a2c7322a2494724989455f9e05e774520f3618b422d852032ac9fd935ecb227c38b5510ccb220bd843235e4d0306a85023388cae0f0418f0638d89214cba62c18b0a2148b3d32cdc4a718442b10a8cb133fdd2a3844a5329e88162c1453b18ca0726378d89146c51a34043672af8bed0d7c68214e8cfe294434324583331f9889d0cbc3320d792020d8832e5f94333483833262f834262143330cc8366623520f5e5979e0cd97a5480c35e5f8833e5ff435f0da835e0ce9ad5475e0ba836826a08f969946dc81e228513f1329fe93a3d1f63a3816e3fc4e8f04091f6480920e1e08e8e05d919e801918244f8b22128a26a46d9d8601f91d61b8870e134808e48481562ad876e383a47b18a861989ace8e458a26a81b921189ad18291e8e1674e9de146dc102801913e4608e8e1288b221e09d861c391b618e807e1349fa2484520347da44a3fc920205d919d480c102801913e460a47e48484b22ca811e480a47a1188e164589d3a89a647f134a08d91edc624606477023a40d480c1028018d52752920244f9182082843607e82ce660621b7278d3624b818e052a21991cc10279380aa91bc126055646b4fe817652357eb5fa83520ce9ac55fad7f60c897e9165c5961894f533d48d55919c0be04b646305b9111917c16e43c645b05b9119915ceea3e78faa3b3a01a395645305b8e5d913c79a1e794e17e3c7227e35fcb28f9fc9912c16e47d63270b7a325738dce21b9a44204084d20568762809a08e90a9b0e87d80ed911c4d28aa605f90a8159713c72221d9d027138ad9738c4d2040815a1dc8bf27388c0a21aa026801808e8178011910c1023018abe738643f73886e690a643b190869690dcd8e90cdc8e8e2642f1cca42b0118111143c472143642706a9159908c3ae74e8405907c04a082641b0f981aa0b198f98b9c67a19b80ed83bc7ae1dd531f8b9a0ee220931d905da9e2b59aad904c1027c0640f0408d52902c1560498011842c12203d84a60535d671e9a07a7598b9d5aae10a5aa5d771cb9d75901c8ce0855af76bd988e6b583466b05af790198be0c89af5901c31e0cb98a9900c2f60f599158ffc3d606a82f6645418f34d9c9e06363bb2b08aba1ff9c528ee63fb2588b362d863f71cc8b098fcc02209f817d8fbd85a62881da606579b5e6834262a610b8fba10a091824a5cf610b8fb970a097a1098fbc262099824e5bd56ab8fb96aa5a7826a84256ab09596a98fbd8725ad825262e5b27233820d637c7b61df9ef9604d8126c983526375d7b2ac83e675e418f182818e1b29e9d8fac70205563e725aa3a58f8cc0a8f85dd30408161409d2fe05b90255fcc30a1fa81c55fbd7ee5fc83625e65d877749d857f6c7227f65cb372ca2758e2c7822c94dbb29d872a36e600f18da00d896c49289661131c9a1117dcc4ce7dc5faf1c49fad8b0c7128e262271c8a2c1884c71688948d3049a211014c8d20145f1b1c99f196f0c7266f05f331e99f3182bc31a82b5e772ad9e757c4c7ba7c463032af8c068c063e31339f722599f7a2d18a062419d298f7c5922355ebb15486ca7ae8625260c98218963db2598b618f5c87e2fa56ab09696a9115ca4e11563d3231891514fcc3214f81a18f3c52a14885e18f2cb1e2d6430f19e86760c363c7261a3a5886cbc61b2a2198d4c5661864cbf32fa3525004cbf1948cbd7dccc0a7dc63c323a8b598efc72a73463bb2248b058edc80600063b388b8a01722c53272263af1e09d5d7d2c8f216d467319c9f498eac23a66753b318e93b16dac8762735a676da99e208a9a65278c9f227863a7024a3a3196a39f163861d8e6c63a496638b1de86858dcc67a19d83152c9cb2223a8b257d3c58e7d35d6b1f09d697d4c58e7d4636f07e82ce6675fdf0b39a517d1c88215e5f171979f45753c7461805d230248301633ca467689d4e2b74dfb1ea9d2120ac18a63340b78dc816a05b80b65129f164bf8ab20f69fde74240b705a9f1605b92fe8dc872602d94362919f0605a94367c5a38a4bf40b702d816a7c5816e4bf8f1620a80f60f68dfa5159f7e4dc6353194a36d7c5e3721c980b605a882a1ef86a205b943646580f62ac866a22083e67729f1637585521558cae50a9d7a196858e8d492618e5c4364dc639321d8be98dde3763855f237c8868d8e3ca461c69f068e2cdda6f79da132fc6424fd40b705a816e505816e32f816a02d92fe50d80da768811a8e1cd56315a3857eac92a0ae4cbf32f816e8dc872620a816a7ea944a21d8ab20f69fde2ba4cbf05b882a05a9faa03da38a32f94558e2c16a05b882a8dc87267ea872e1e98b362fe9f3228a9f067f7cdd632b9fde4dc6387114a07d7eac6a24bf5bd722083f22ba4cbf32f93713c4dbd605346b31df86b13c3c7221de8a467ea968502dc16a20a831a1a8a3728e1816e3c38f125059436515919613083e602d63878dc872620a86a205a816e505943614ca3865128876192857e) (ReplayFast.packedGroup 6 0x910996305b8e4564bc71e78256df5b7824a08c99855b7d6fa08796dd648c16e44856d705b911d591d2be12093d54b2e166425529b06298594a4c7a61a652872309cc94a0c3860644bef2fb9c6149ece167238b2549dc5561569f6148dca2a71f522f5bc96a608796d5489de6228e9e99488c0ea75551332939fad44bc13e10482422d64577155866a14c8d5a34185753a9d8be1048b5a0bc839e35ac0ce291c24204f43bf0ef80ca3a984ca134847a291877a1c48d6a44ba4ce49186963648d827b9912544bc47a13484ca03283be2918ea61de871235a92ca1a58d923609ee64504d6b4a1a4ce48d4a4713284d24af924249f84ca0ef92b67188e1a3609ee644d43bf0ef80ca3a984ca134847a92e8e9a3ae8ea22ad8b2a1c587923838ea90efcea619f810213284d211e8a4672a80ca70481b6488922691ca40e02383be48a922e1e4871293343bf19a82f693b99225919ab644b913245083be0ee87161558d6a778522700380ed488c1b63a6921a449a4720f5989e690992e73c81da6584a473a984ca134922249392464868a460f680da75b9241488cea613284d211e92224b28ab62ca92761de8712489527713292b5488c4ca488922a3a992221328792134922e2ca8ab21c6847a489c0ca38352233298ea73a9810235484ca134847a03292221c792264ab923e2ad8b2a1e18e0d489c10235484ca134847a1cb811203a922636b523b0f59e39489ce9a3aea5323a552233a88dae49e4ea70408d521328eaa36b929d28bc4ca3aa81530439d85032c4ca0329d323aa80a290340cb0408d52132a00a3a984d24a6847a90381520049292032863a48ea532489a4ba49d9281032c4ca040847a48d8b2a047843694c922203780ca0bc8a2d802c62a040808e055876e049861a1499e4d74cc4ca74c808e3aaa40d74cc62a0408d5213284d211e929a3aa924249f928e36b8b2a18f862e4a792b24a2871644da00a1459d324ada53e7bd890a84a85d974cc71674c600b3058c1a4ae92b60f99e4974cc3e62209ded4a6d2864a6863a4af5277845927674c9ee53a9cea218e8ea54a4d12e18e91314a0d28218e92910b0c08a80282c204a81c21f9886208582bd0b0c08a80282b60b0812a7156543078991194fe4ba11c653b0f99f8d94ddae26c783ae65b569304e81365a465330478b2a10b9fd9063c64224b818d1acc4be1ac4d3f3878d3e7bb652f0739a4594ac76e174652703a86a5948c4d6947c08a7745d2703aa4c11afcb1e2ab86361619eb624b86be7495fd77f59fed946cdf27fb415b040815a055808a13746bf1af8e152f1cab62f1574714c9745945c3d60bda40278ed8820729a2164ec7a678e91b62a08699645d93a606833e645651308182b9943c78e93d59072b0888e2c4589f6089a4264b81ca6275823641986a0759821641c1ce0789905942c4ca1445bcb32b9bc9708cb3a7089fe5941c7a61ca8a6e73d4ca729183da32965031189d4993fc4d214464fb64c81e663e64f71c5868d93cc1aa0f582f606d991593bc2f60f59ab57d0cabe0d99f422f9615b2afa1590ffd8e263f83fe63d591f80983066475d4375083c193ac1ba8628aca3844673002800e04b867172dc47e72d605b1e98b3681664e71cb8699938e16e2c164df0e28c31899dc021a9441f107a265936cc1a14464d792c976d934c4ce8aa418f0638695933cb2a7e85dab2af9da91cecab67ff47371c8863a1cd9c2634d8d3e3628e1e1f3873a7a047371c88aae1d187363835e4b28e8aae7925fcf1e7845e7f35fff84889423628d367279e9f7a786017b1c7b27b19ffe35864cb12c9f0d931c72a29f9d59930ca7e8ef40e70399ccd92fc7a61dd64bb1cc9d8571fcb068fd886e71f5ffb0409ff992dc4b292cce1674e9f0d92bc0f2044615b133873225f592b2968a76730577703f9ca95dbc4b22508b2a183520f626992a0729a3d221c1ce07a976e860977505fc17e856888527ed20e27e64ab135809a2fc876a1dc86261c08165929c0fe0379ca9926e20e3cb5c7f6c380ce71f60a36ff88c68286497118a25730485157e0c47e35e5ae70c89ae579ce49a925566f04081551cfcb2228f84460fb82f62ac966e1cfa2567e08df21ae9e7159bcab21039d4659b8ccd928d03e0bd9065927e49a41064979259045926e49a4468a4e43c649b28f8a4643d4493124847e1239001925ca3a40d6493090982d524c7d652462db8b69e79923e246519943e2939305922d23212990057f0db267078be160ed83a7f19fc2660583b61798ba08a983978cca3a73e9e328b8631b04a81555fbdb762b59b612f2d7ee2f2a3190d8c36262043370cd9af56acdab20ca83566215ab3625833e6ac648784f881a87c6483279920d90fcaae71363c31e7845e8f064333049ddd89adc667fb60db90d9d0182ec4d20409d9690f8161817c71e191a242737dbda81c4bef90c8e1525fcc062fb9d5a2f98b1225f881a7375feb2ca84aa7f6c2f628bca2e7185f0f04784368995c4b)) (q (ReplayFast.packedGroup 6 0x3b1441f37d9f650fbcf7a032979a3de817665d85e61e985221cb869a28a869e03386a20328f7a107a0ce3b383ee2b78dda3278cf5179c41e33ba0c61998f7a665a226032a30a14885e63d08f9a3e18f5e1de85326f89b8e2b59b09179c41e33ba0c61998f7a665a226032a30a179852221d9b8e6b094c26eca069530c00e00294c21a59bb33648d822ac83e27415ac38da8f8133bd9761ea8f7a1079996032a30a2a5842205da0ce8308f9a6b087c62cd867204083e233b8eaa135a0016b0c7f61fb8f9a2a58fae2628c2a24b9bb1665c0ca5e659770328f7a5e687fa1f880ca3de841e30b99762a4a30a665a0ce3ea9bb63e0599705d8f793b4ca2a6908ed165dc0ca62a80ca8c286668319ba205da0cd64bcb221ed85867f558df040a30d60fc08a59b441f3de841e179c1763cf441f3de817610744276799a6a08a9b6d107cf7a0328f9e60f8f5a87886623ea8b22109811e1798df233198de3aa848210758df198a1e23ea842617987f6002821663745e71e78b22148852a73e8b5a28e88da1798f81637cdf2727a21e3eb816a2598e56135808a0af58ab1e8a1f560fc0ca2a58f9e3a1888218b87267b98de63449dbd5e6c1763e7577328e9f6637d9cf93decf160328a963de979a1e197715e6c63a3bf57733c98f2e5b7caae2ca872248ec4aa3834f7b0328f261c88e722a58f7a3c686421e19de93ded6263bf8e723c9863a3de8f2a84691d73648f7f3609ee53dec7e21fb88a239c8f262209d9e070a0fa3a74f7790d87cd3dac0b638e4ed72cd8671318c1223184ec72d59c8e7834e771c49be135dc6fa395488762aa0860ca833e5e647d387791d50d8d6de618983e08996ad0c5c4ea14242c36bd82c20d89ab10b0daf60d39ab1067c4a612a8e6503ccc060d940cb03c8f762a587d23da80ca1448c123068c063ed8fba3de84aa7b4816e3858e5a74e82c27c38ead032c0f22a587d23da852203288860678eca3e4a44205b8e49067c7e206783163b5a44205b8e310c5c7ee070800e1fe83160bd8d763a4923a9004d7791084ce05b800e1fe831638aa4f238b488703288862a58f0603c847a2ad8b2a1c78d75221c5223cea0123b28ec5032c0f21c4847a2a587d23da8f063dd87f61fb88862ed8b2a2ad81c205b8e0e3df863a03284ca3d08e7625081aa2678c1a65d4f7f38f8d7718e8e0d357c38e14548872a587d23da8f7603c88863d3a44228bc16e38f488719f8a2e21b888528bc00e87f8fba306a13e2c185166c3838e03b488718e992e3438d921a540f32a587d23da8f063dd87f61fe800e00287ee1f88f9a0478c1a3cf8516144847a3a183160708f7e9258faa085819a2c88a2e29f838e3e09caa6c39c7219a871603ca13e395886e1b58fae8c0809e3aa807207e82c65da88865dc46d72ad86d528bca961f48f6a1fb8f763e68c1a144800e1fe83160708f7e9258faa2c887e206687f600282163a1847a3cf811e3c18732148a1f22c183a22c29a423eb886e2aa8f8219a87161b580f63958a2e13281fa25082c626799951b5c5561ed86d63578d623888d7617b860d3dfce861f88ece067a5153c1c7861e787923c14f773dd87863df4f776378f763eb4f7f6378f7d658c43e7fb58df6378df23628a961f48f6a658878619086967408b261488f3a84b8f49658e0123b3a4963ea879e2c958df72798de3dd9c623eb4f772a587d23da89a23dd58df7e187863dfc9a22a587d23da8f763d3a1223639c8e3df8c122c98fc53dfcf4e26887fa00387ee1f883160708e92227887e94d4f771fb87e2227a1fd3dcc4721454f671908f663f18f7a047843e6379fee1ab9cdd3dacefe3c585223da8f2a84b8f7272796260409c629264f733c5863a3c28d8a1a54f6b3c58efe1c7863a1e08b2205b8e3a040a49a12a9fa11f4c7d205a8f691f4c1762a58f763dc8f363eb8b2a1f28f9a1cc810288e8aaa1ed811e3df8f5a161879a1f48ece77883d23359f7e1b18d711f4d2223e087d23858bbd3dfc11e1088b2a148a0123b3922272a8f8203387928788faa7258e163119c8e04f8b5a01588da2a34f7b2ca8b223f14f771228f363eb4f7305d8f363eb9c623898cf21088e863dbc3de0ba85013dac1763954f37040a20d3c1c5223eaa12e3e04ee32af8c027314a972a58f6d3b2ca7e6904a972a581763c14e470b89a392a5dcca3918f7a6588f762ac8a963b28ee204092223da871a28e9cfa3818dfe3669db23608f6e1a5a2c22b6856e3cd4e473db9ac23da877a1be8e4691f8f7e3b88b2a2a58eca1189d4a7558f716b0ca961a88ec96adca2a690c72e9494a973b887fa003831a0c4831a6588f760f682f66908f7a2a58a3e6b05a431be8e4691fa0123df58ab821a1ee0c9833a62a59636908f6e6588ee26ad8f6a1e4a4963de8b2274c8c1a3018f723df8f6e755cab612aa10e3cd5d339258f7a3b8811e144847a13483be7128f7e74e8ab63859f55732ce4605b8f6d6adc5221ca9a4229fa525690cee23db8eca8048f7e) (ReplayFast.packedGroup 6 0xd3cbca56c83460d397a53aad22e3aa985a08998353aac24a08c997d3a7c7821c89ca27a44e2f3aa8e2e05d8e9d38bcf8638b816e3aa4f87027808e0ef9dd13ddc4929224f433d0a3e13ccc64a3cc4f678789df13d8e1e272c4f5f2afa48539dc3da480477f1df8e753d3c7869134f4b588809d36ec7a236e4f43871809d3cfe1ce0274f3b129a34d051c62e0514f331c69c893c1c71a7c8449f1ed849d3b7c72e7cc453f1e8853d3a5c7967d249d31c99bd50d9cede0d9497f274a0f61a543673018abe921a1fe1cc83663a58986027897d3a5ce967d04edf133a4423b5cffe05b92293b4c16e4d54ebb937a2653adc73230b4eb313783be13a497b25e9aad3abc08a9074e9b0758e8b629825a5a941d33a281d28fb81d6077986d3a2ce8a93e81e207a99093a2d81a60581ee60941d307281d294b4da738e8da5398e02686c800a0129be5057e41e082812a0574e3b38e824e09996c25c3828e5a24e3b38e990e6a8828e5df4e3b09296ca0a09761369cda660a82826364da760598760a39769345d0924208a3a4234a971f79e45059c98604084d6026a4aa05986fe7964a2f1c48d49264d2ba93c91f9032c9923ea409f02780ca1abc16e3ba40cb0278eea28b809e1ab80ca2a58edd032cab20324a970278e2a3a680ca2a5863a04087222b487861f39ffe3628d8e3be8d366f79c8e134a47e76581623bd8762019a1f67098ee632ac74674443931a683921a746af02786ad09dc27639540cb032809e3ba4a2f0278e350fbc77e1618b1e7b240cb0fb80c9262c92e2ad8bb9244c92e7a743ef02783ee1abc1763b643ef3c18a960278ede0fb8efa3cd816e38d43ef2ad816e7ff8e3638a8e9909dc17638e40cb3bc809f032809e1ab8fb23e783ee09d8912397a47e3f08a9638a8eb21e19eb23888d9a8488f45244d84209d46af09d83ee1be83ee09d809e0328a9639787ca91f8fc22ca81023e786ae8c384aa1cb8f463e289120ef9e768788f61244c522879a1ca3d8805a5d14277032809e0fb8a9609d8fb23e789121cba1f61d4876205b98de39749133ef86ae10f879e0478b22148852a3e2866a1c4869614e8d8a3638f623319c8e2d688da05b8e5e38a86623ac85d2712876211e9d951abc63a3d14277032809e3ef843e1e7811e2a5827662a8f9e3d89fee64b8e061ab86bf366a06909dc0ca0278a963e78fbe1e78f8a1c4819f1908f75027ca9602786be1e1872219087ce3629c9e2448d8e72380ca06782763f18f6673e98aa5e64277067809e2a583ee1af87861c886421f38d8e7238d8a34d87f61fe87ee1f8816e2c98f4a39885560408e2a1348eb605889367b3419f28b8a960fb819e02786be1e1872219087ce3629c9e24486661ea860a09d8f4d182c7c63b542770278a961e183ee06787221af86421f3887615580ca8c28d8a72789123658dc634d87f61fb898a09d8e2a86b42771fd800a0868caa3ae89d218282766824a2f0fb8a96067809e1af87861c886421f38d8a727891203287f61fba30a28b88766e88bfe05b898a3999b9e040a00632a4a2f3d3a47e28b49132ca9ea11afc09e1e18a960fb819e1af89123888d9a8488f41244c16e396810291f8fba2ab976e34546bf0678a960278fb624486be3d74d178018ead244cb220478722148a2b214e8d8e19a9c8e3e1a3ae3b49cf91afc19e3ed843e2c8809e03298aa5308ab236983e63a2409f06783ee0328a963e6811e0278faa2c8879e10f86be3eb8d1624d8eaa13389123e0871a28e9cfa37f8d827868e85244cfaa3e687f61f898aa87d8f5a244876264b88e6765967e1298e55345c09e3ea843e1e78b22047819e3e680ca2a587b63458f8262a8f5a18d849e9464d170278faa06780ca2a5871a28e9cfa3818d16833a0c276f8f3d1afcfaa1ed9eb61af8e163d69c8e62a8b56264ca3a3e0409f06783ee0278fae3cc8f821a8a0123b3409f3e68a961fd800a1fb8bfe91fa26e39589923aa809e24d80725e24f331fd819e3e683ee0328a961fb898a3eb8b2a24b9ea23859bde7688ece118a30a83384366d74ed791f8ed53a8caae6ad4e2b040a005067d57e0fb8a9638a8ea20678aae86b419f86b87861c88b2a05b8e3e18e819e3834ea30fb810280187ca032957e38aa30e1cb8ab22a580ca0fb957e1e18e2a48e8f4e3a88f3a1289ab6489862a3cc9f6a3d2523b1fb81c618e923a1fb87e2228993148ec7223ae8b2a48e59336ad8e9206a83e622099316adc7222caa28138ae4461fba4d2071816e1fd800a0858e2e38a999707e8f7955fc3ee0328a963cf85561c999966ad8fae302a4d239580f62ac8a961ed800a0278eaa01ca10a317957e3585ab76658e5603d84a62ac8f3e1c987b66b08f5a15d8f821be8ab239585223eaa4566ad9f756b0e1e262a8faa4898f81665c1028018eaa91184a22ac8fae2caa4d5637d8de65dc4d276558431be83ed5e6cf9228e8fc5530cf8628e8fb53dec1aa0b198e133bd9d26628246610441f1079cb9179ca3a)))) (q (q (q (ReplayFast.packedGroup 6 0x133843e2d18b3611c820e82699e51abd34a168c16e40f444754ca01a43f421b19d850e1118b422cd877211a85a208686ae2f4830a7f88bda76590852f6cbd210f82f67f88bce6b48c021e787722c69d9642290767408d8e7238b5a26b9a251abc21a2cd846a19d850e10f8b420bd83ff0c29ad9086c5a21cc8b3611a8676143843e1118b422d187721d987c640981027658d520c28bda135821a452a31248781aa639995209e83fd168c6ae1d78b362d08a9e038a1f616886761438446793a17239d8cc302d90851abc5a22cd846a19d850e10f84461dc8b1a9238a9a1aba17202d908242180da7214aa305b908d168c4462cd85a29238a9a2cd846a19d850e10f84461dc90261abccc276545a31118ec22d08b361d78a9e0389e4e409450f111850e19d85a22cd846a4dc92d24de845a05b904e0f68aa1168c676111850e4b4845a1ab93762cd846a2d187724dc816e4139d963b881022f6916a06d923205581aa7ce9952639827a63f450f1ab877214393ca05b9976419450f1688abe1438c0a2d08eea361a13d168c50e19d95864f38a3e116879e1dc876a2c6875e65d90621ef811a55893b619a80da7688d423559c6e35b8c5637f813e2d7805616888da747939d558c77265d90620468eea1cb80f6558924212e95b20538c5e32d9d7a45e55b31da806601ca31e4e955633028b461d784ce558450f19d958614395b1558c966218a045143c16e1438b4238d9561561c77257646af11195861ab92d2570a44240855c32c586af11195c257895c21ab95c205b958687fa15a860924245e83d677d55c3561844657093729109061570c6761168676561879e2c695c2579a1f228a8b5657bc3ca41455e79109585570c4462cd87721d987c611a904e0409d961cc916a8c48bd2135995a06a9231561c6761e784462c695c24de92d228f845a2d58dfe36095864dc55e305b9371570c77257095db4b7997605b9021570c6761e78b1a11695b24f38a3e2d58dfe360968645e55b31dc997656c845a1e78b1a2d58a3e58a55b337f8d8258a95871c8a361558cd8687f4aa73318df28e24a1312981227124993723a241219cb420c2450f30184d22cd850d218c82656c46771dc899265d8a121118b364df842e11a89920408aa62d08b462c687661f1830a0bd9ad2218847a1359bd249b8676333991a32d88660f087320f69465218c862264ca121118b3656194522d08b362c6830a55893d23eaa15a264558728484462d08b3605b909256184ce0c28b3641b901a93c8ff5561ca122cd816e41b844642487862a98b4203c911a0c282f60f695866b155b327f958f207881a1a655872cd8ab22d0830a30291126af9a2226d89ba7e3557f05b906d2a9cbda2a98bce14455634f4910654f842e7fc4aa72f684462cd87722a99d964244aa71118b362a94a132cd87725588a127659045558cb36111930a1349046284cb3605b9351111cb361118a1205d9351284c7725588a122f49d95284cb3613b846a111844e284956205d922a4b784d611f9b35558c4465584a13111844e2cd84ee11a95621dc9d96040848e28482722d187722f49b720559f3a679827a69a556305d816a40e486721981c505fc022211827e05f51e70bd9179330cbd26dd4aa31dc9d962f49af91b6c16a05d9101111c6da2cd84ee11a8cc22a88445330c17605a8aa241844471dc844605d83d276584d606d917a4908c6f06a99252a8c6da2cd84ee11a84462d0830a72d82f62f49ad92a7c72e70e48631dc9d951b6c6da2184a132f68bce6cd48632cd881305d816a44146db1b68b3605d93d11b6c1762d0830a2cd844213b846a0bd8b462cd8b1a0f4847e7439aca3338bda1358cb66b483c24ae86770a3828a5e09f3a669435f3318ce10a8c2a2907429f076854d05ec8620a781bd006c17a563a16e05e958e204835e5828cc257d9602576866e1bb86da5798b0e07b8ad600686760e195861a091e5006c17a56395da006956220b8c6d19dc17a068958d0d7c67619b86ee1b688360e28aa22a78b7e2c4401b006817a5638812937960a33095f6580866e1bb86da8b995865798b0e1a0835a2b59341006c17a5638812937960a5808cc257d880a0c683860de95e656195e22b5801a284835e02b856e57f4cc319b817a701958d31bc25a581481305e958e57b95da8328256581454f211a3f10fec81627b889d05ed5e605e95ee09195d905ed5da58895da56c95c2078967e55f866e093960615395f6007881205e8c6e330a19657684fe58086f20fe838e2b5960959fe2e61bc5623092956156cc3ae8dc95e155fc31a0c8830e5784cdf1b6a2cd252c84a85a8cde25254c331d8c4201e523b088973d08ec23a48e96ce08f96f548ec26a090998108ed70a664823a698522f48b824a0968226612522f48b96b608796e148bc22a0939699480c24a09695b53e2c3566b94f871f587da2634bcb1c59d350d3c6fe2f786150cdcbca0d395b25e783565ff42c30b09ab26bd42c30cd82c1) (ReplayFast.packedGroup 6 0x71c8a2e3f891752a9caa644c8fde8048e6944ce0124584fdf3f79c713f8c0e27934fdf033811e10f87828049c623858e223118d9a04f805691c80b2453808e84891512a9c1024848e924599c72033807e11e9d0e3339c6e3548dae44c91ed0dcc02e00987220dc8aa63f78e764594fdf009810200b87220dc8aa639d84aa39a92263548dae4554aa74519186210c3da78543732ac87828b583724618e6e040a006570916e7ffa47645c43732ac810248887221e0837228e8e7a47b91aa12a8e0e18ea476472437310f87221e09cfa3b18df23819c9e3669db271887ce47b8aa646f402f009802e0dc88423a0c1021349ce205848439108e8e04092221e7884245f91762ac8a3a713916d210c102488a4421e784d20588e822ac88413a0cb4e28e920683691a9210c43e2c887221e79cfa3b18e063669db21f3884247891b22a9c56e8b04843713864202391a50dcc79e04084d2058997604981169108e8645e91f647c8b2210f8ab20dc915a488a42a477870e28ea0fe3b143733a1879e28f8432128809644d402f91180270098fea05d8fd20dc884200b8ff922dc47a10c48432fb8fed00bcfee10f811e2a98fd63fb878200b847a12885123f28c063fc87228e28d8638188423f7402f3f58fee1e0802e3018ff21c88d863f7a38a7128e063f28843366a3c61f386423f8402f14484ce00b43730098fea05d8fd63f4811e210837237c48430098fea05d8fd62108fd22d39cfa28a88b657995e23f387327568e7f8048ff922ddcfa28a81763f5811e2c88e7e3859c623fea1f28aaa4d23fc847a3f288b67128cda3554e7f05d8fd673e8a2a1e08b2210f8b5a0479d3a6f788b63a38c1a144a3f6145847a6c39282104823608a987d22dc7821c89d121f38fe61cb80ea7348fde1918fd9210cfd20478d8a0dcccc67279c623fea2aa934847a00bdc4a3f24027050a14e2d381420dc816e47d95e639f8e8200991de03a802d1a1c2f2165dd3a62f402f00b8a2a129859637c872e734a242470459733198be0bc839f1cb839d00bc16a4658ab210f879e12981222c89f7673e91fe37c8cc646b87263b1a0fe47ca4d27129135009cab210f879e12981222c880f61ef866a1c68a3a78c9cfa3b18d7a03580d237c8e060bf8c5a3319f1e3569db2842841222d802e00988421a1880a0004373050a14e57d8372165816e47f8d5f8049159165c4a62c8816e47f8ab616591f27978e1623edc8e8f0459705b84a62c8879e30688fa8fd8b061ba886e22491ae3a1873230699062ae87fe1bf91fe04680f6050a4a648891de19a871614486d613a91ce870a04216548fb306843e2c88a7e47795fe4708d5e23e55ff28a879e23c8b5e3819db22f291ad23ec73230699063a19cbe57f88fa9299b0e84f8012017a12a2a355ff3b28a7e930896f7648b050dcc16e87c8a2a3018f5e1298b223a1a15a44d95fe45684467439ed63358c668428072473896e29691de036837157fce86856913687c8a2a10f84a62c8811a1e78daa47c9c4a23a8cc637c8b5d0e7c39e3ae83a157dc16e05a9195579d5e657da14a39da151579d5e645655f705b8fcd579d1fa8af8fe9578e44a3fc454715186a53c4c616186892a0198f1218355db0c29c2a287a3f5570c3be38b807d56cc3be01f55631639df951ec3be765513b0b982de44e51e748b987266482325c24f7766e9b0209097213dcd1e64564f3b89b820d328dbce8bb44931248f7612884ba4134c4b3128ca268c832261e4ca30d5832a6154c4b693985a0cf9a21203cc4a88445371cc9de5005c80e00585352f3c7d659e4b4705b9075295c17651e4a272958a252d0cb422d19cc281148678819acd1d9c3d60bd867712881aa7504447111821a3028b363dc450f8979cf9111c21a19d850e2d08b1a1d98f3a1118c0687ca1fe28a830a2198bce0dc48671dc9976395a15a3faa4f2403437310f811e1e782f6129840e3338cd63318ca23148df20dc813e0998b5d111c676143821a1d98f3a111875e1dc99762d08b362c6830a2198a9e033843e047879e558a09244084a6561c40e3318df22c955631e78a3e7578dfe32883da72048672a6886629380da78c843e82484726b54867543a01a43a44471dc99761118f9a856886647ca4f24ac4f3b1d987720869976143867605b8f3a3968e76443a15a2198fee93c90113cec676143821a1d9816e1dc99763ce8e761e7928783690ad3cec676143821a1d98b1a301a1f228a9cfa37c8cc68809d0d2f3c0ce5fa9cf262b8326624476719d850e0868bce1d94d871939cde7fb4bcf1dc99762f34bdb05b90292f3c79e05b903e2f38bd374090292f3e43640f4767086877265d903a14384a60868bda301875e1dc997640e8bce2f48676143843e047879e2d18b362c687661f1934e4d28ab211c8b2623a8df26cb8cc64a19e7a7129b2a6cc922a2b58f392f6cbd214482192f4c676143821a1dc997610f8b462cd8bd21338bda05b8ffe11c820e8a14bdb19d850e0868bd2)) (q (ReplayFast.packedGroup 6 0x34cc15e8048d31353c6527e34d3334c82e23f44d331188c1241a8fd206483f24a64d2b12c92060b389327079a75332e2a2418415f2e18c121418c162df8462804a51e809815e57084be0c191a659682ce08a93da0f699b9318d14e61645bb04884b616e4403100985a0c487de0684c4f0fc818a0b8819261645bb2ca85ba3329e8516ec41210382f259e45a30a08c161188c4e16884ae31342b312b82821188b16047a26e3b48c4e2c5828211884ae40ea26e3b484b60ac87aa1e996ba16e9235313cb160a0846240e84b62ca84161418c122e1934e7a18e1674e841207d81922f24bdb4729a6d2f2d1e256f44af11882822f284ae3b44bcb0a084622c5a26e3b581fa0b385b789ba08e2ff999e59fa1a60a88f3a8ad9c1e61f8db238e44af2c59c621e182821188e223669d022f642b30a0846212b8b160478bda16d8ed20ac80562f2865a5ad855624b84622c5828240e84b62f2862a105915a0b8887e06482322ca81f61048cce74e8d0e385857a1ad860d2f2c51211880b20a8915a06482e208c45b70a0846240e8b16823a26e3b5a09a03d8c625ad858e196834e384948a7078f7a45642b3118828212b8bda16d862a18f96b614482b202c809213a42b30a084621638ece017801203f867a2c5903a3b484b6105851236b96ba1e482b24d3873272aa4660289d6a1868b6e1bf8b090acced20479e862ab8e164868c463b5813e0ac80ce1b8811116dc46216d915a06482e221f80ae6a0a19662745b711897160b8915912bc2822c5846216d96ca01688ee31396ba12b8ed689b8ed22f6871616c8d22363a06a40e84b616ed6ca5ae88ee2f6864a0168d4e28a85b234785323b48b2a024811e16e9b9215080ae5d345b3192853216c45bb3b487ba5ae866a5b2879a7278d6e1608bda37b864a14c85b23498d0e71ba212033871625e9eba2f089b615c44af23b805a1e68b160478282118841609c81fa0b3826e3208c8a3318c5234b9db281f8bca34a8b9e8ad84ae104874616e868266644af11ea08e12b4d2b2c68b3612b9f0d2f2c79a0a0846228a8bca2f64c4f11882825b288ee01687c22c5811e105866e1cb8c4e3b581fa0b3826e3228c5281f80ce73b9cce2db8b92455a37e5b84c4f1cb88ee0168b160478282118841634c9cce4a480ce14ba07e3138d2a16c864e192931934cc4621cb968a19b87c22db8b9219c96ce038a37e4798ca2081801116dc28211896ca0a0846248d96b62c5811e1058bda19288ee016879a16185b634c8c5681f80ce5ae96cf1cb9e215aed03605b933d48dc28211896b65b292362f64ed33b4904948dc8ee01686361c596ba48d8d4d5b2d02e05b932d5aec5561e4805a23b858614c85b671d8d2221d8d8e88d934d2f6cbda4c656b74cc816e40c44af12b84b241256af2ad9219585c08e8a7522f48b96155a7cc12144428391f8b1611882824b556970478aae48642830ef850604084ca4b681b60a052e304792194b6c20a907804e055428307e99c666798f20eb827e0a099b25de9a1a0c287ea1fc808e26752d704081623af807d486cb2a07e84b28dd9f553afc08e0274b171188b16408a47e4ba92de1e196964b88aae38a921a3af92d67ffa4764b656971188b164088e2a0408d52082921a3af8c125a5914690382c602882312c5c4622c5569b12a84c2408569785b8c322c1568b2178c324a4568768f822a82c567f88f820d59ed1a608a96591a6cc321a6565b6b79b020ca9b81592c21e08a98d5588c21e09296e908cd87e66782325c556174799616099a491585d69e08d96cd56fd5be618560f692a1d60999d8e082560b8759609568d6ba089984d031c0c670d43830e095a1582d83608a98a5581d13208a97a1568dbba0308a2203b87a62e74187087a1d609383560619a1155dd9ae221555f55d95a25575603093971a0c89725568d5a2093964a0c89659568d6160c8960d55dd57656895ba0969599568c3220999649567d59e568433b58096065f2833a68856070d483225f15603616a1365e4512744996f956fda7208d9985567d5be0c3832a56755ff5af987e089985157dc25a62955830d5835a5e495825a3a0a2089978d579c3525f5824a093821e5a5980e70597c10dad8120da83560d697a90dad7f60da98ad578c7da1f79e52085520707e84b28274bb32088bb1469d1a668f51e347898c608799ed478c22a80b51cb6df822a67a51576ff820e0829f8a013915546ada3e6c0824e62651a769e832a68a51730c283061fc8006085418706199c20d4832244c838260c515719b8775454c2365f4514f874997d44cd7be5ed824e5e351275d2824e5ab4fe312a92253f7c7d67a34e9304480fe0e54e7b8889cf22c14e6f0478d7939ac0268554be72f9912612a91412f9c4a212f91852a9cabe1118be528bdc6210fa2690dcc37200ba2d60098a2e2a992123a4a4b92a9c10248887823a3a4ba149852a0278e6e39e84aa2ad8712383808e91e4a2f0dc802e8b580262a9918239b9146) (ReplayFast.packedGroup 6 0x2dc8c167459f9e23d890a70f917206c4187305818627f8c4e2794ed75a898560969889384ced63dc49e73058f52745819202b922d061cc167459cf23d489e6197809e0518fc2061888602b81467459cf22db8b9614486f26c3955e91c8ca238484ea081a22e5dd8011061cc167459cf20618fc345c9c2a37b922d3d4cc16283895e2c58f5222887de7459cf20c281853d4dd1673c95da061c1860514f3b1ea88a246d881a80c4ed70bda14937edc1237e8ed382096d138eceaa37ecdfa3124def37b830937ec3220ca95a119cc09e0ac87c2023867137bc3062ce80067668061325c1da153c27e325854d282c2ae2824db39059a510acc52a0ac4da736999e609496e9369c226088974134ecd3a8658da669481ca64f4da7073a54134ed8ae61f81d6865982934cccee088986934ad9d20879a59346e29a346a33269a4d1b7e9822261f4cd3149852a185809d332d83a3328cd208882566124cd361c823e60b4ccb60e9fc6098a249321cc8633296f20959725332c26a0949a49321da3a5c7825a6bc4b7f149852a027865e2df4c6300f9c169018ba9313dc1e0a985112e2cc16198890a6ff8a0682d8df92dfc6160aa896a01486192cfc04a02c4b1728182aa82d80b1298e2b66c98ba9278c9e262599b60879a39278c9e265f824660d49e308b8222616495f281884e283486f1e98b3a2988ba50acc5260ac809d1bec6fa83a824609496bd1bed742630824a69a46d7332a2a240384b244246af29c9f6d08ec23a1ab86d608992391b5c6ae67682525b846af095825a08a96d915dc006018430f581979106cd22e3aa888615d830e56081b115dc35657941870ce84ae60c81860c99605100c66e92f4367614964a61f42b319786190a0c0da8e19da106cd5a261e414705784621058b160a083662ca82b206c84b605b81464d38aae100922a8269f0e3349d3a3218e16183976e24a93321978a06236890a5b2805a09b82c645644030d9846206c816e0ac815e0a081464d38aae2c584b60478b2a1ee80f625784021c3872e4cf931a19a879227886d624286ae5b28a0a15d896a4cc46d71be886e281896a1b596b5278c66219796ca15d96b5257c1b205b84620ac815e03d83660a081464d38aae2c5811e2ca87ba1f9895e2788a06198865e45681924c696ca5ad83e61c9879a016855616184ae8bf9c1a55b49e325784622e48b7224296ca2788a0a21688564c6915a064989e18b9d224cc49e35b2865e4c68ede5ad872615d933d100c46206c816e100915a064890307081d11bedef65b28a0e27f931a197892a5ad8d3e183440306c816e11882b2057851203d83660a081464d38aae1be87ba1ab84020a9819245683e612bd60a318440311886ae4d3840212b87264c646af24088a112bca06198865e5b2931a5ad85765ae87a65638b3e75944031f688a1051c46205b86fa2ed8512100a506235933e19a84ea2ad895228189fe198865e21b96ca4c696b614c871605141b30ac815e11882820d9903a88081b23758d8a1448e322ed84ea12b9042100a50640d87121ab48d71cc9906714a3ba8fd46af1e187ce18a8a0625a902a84896b512bc46240e87861c887ce12b9ef621b9dca3f344af40e96ca191902906cdc9e33182b2118828240e878638c8b1604783662ca87ba057841610481f67a190421cc990694190362ad866a1838d6e24a858206c8b3e10088d6714a3ba2c244032e68b927bc42b311882821ab8b160a083662ed84ae0ac827213a8d290acc4620ac92290d9c40289b8b360a08b1605784620ec9ed6707836607ea1f287f8b9271681c630c83ba0b1a09663881ce45343bb3f3816e45643b32e284620a0903a89b8ffe38c815e12b89ae40f83b23849e3e2df80ae28143b31188b8a0a0903a12b903e057a26e3ff89ae2c581fa258903240a863a2788c4e66f83ba0ec98ee5fc99a9313c4622e2828240e84ae40f896240c892a057a26e3ff89ae41087221ec8b1607ea062823847a18e855627895fa3468d6274e8d3a7539f0d278c4622e2828240e84ae40f896240c894e255a08e2f7815e89b8ffe26b904238c8b3627886622df9d665b2805679a90352e2e26e0a08b1605784623b5816e07e89ae456a4ea3de4b7f118819248b49af89ba08e0a8a2b6707a1a659fa4ea36944030a084623b4415f1188bfe05784020508ed2100816e0578bfe3048c16118954254e8c4e47f45a332993d5100c15e2e18bfe30485063058b7e2e2846216889ae1008fc201f4b6b03687923d49da1100c4023ee807d100c3da040816276584023bea42a1cb93c64e58876633440304081628098b6a8018eae58384012dac10205881923ab960926bd11e41c82f60f68ca643e872e5a29cce70485bb68898820939ab9168c15e2ff84620a09049057c15e2c5811e168415f2da8b863048c162df8b8a118815e804850616e816e4f345bb10585ba34c84c20f691aa6c09686594964e62399ba82989ae6c14d3305b93c9057c15e3058d328049065))) (q (q (ReplayFast.packedGroup 6 0x1d0cb2a718a0124cf8e16723a3c2925951117bd29e92d9eb1158d51630185150d7c47e10682f6140835e103437359d8709025e026025816103ecf620dc8ace17b817610d81021e18f0a50e874e03ea52249792da0b385624bea4ba50f87221f38d92360a382464456307e831a119998103ecf0a1e18f425118b2a8048ab638392fa1c8a4ba50f40031d08b3200080fa1588d591d3c6524fe45ef2b383723d88a8205d811e3de8a8611b81021e187b25108b2243b925e1289c4a07e96ae3358cda5118d9a3b8943e1c887ce4b699e667295ea2f5874e0c099de17b942543bcf0a7764ee33c28ee236a8c0249781b6464846a7894f7b05da1e20478436776925e5ab94462fe9c9a04a84653d8c37216d4f4312a847e51145b705d816e42043732b38a820dc85b604084d2058a47e9108f42047878638a808e4b68a621c88e4a2c894821f38d8a3638cc67238b263f092a1392d51e4aa84a207ea09d298d51a54992a61288a6516dca822b383723928f4205b90ee43c872216d90f62c887868f08df23818cc63668fc21f3900a190a3c643445b71eaa26e2ff900a07e82ce10d85b61188a6267945b707e85b5392cf4287ca1fe2068c06047878605b90ee392a15a7d0900a11e8f6229990f53d8c16e392a15a3019e127b695da70791a53d0cc0a93f8f6205b90f2198810a3d090f64028b223f091aa3334f633d8a4421cc816e3928db645d43732a08ace3de837243e81021e18e2a481952254a872247a87ce3648d828e091ed47ad52219091ea53c520738a81021e191561c89c623888d9a1f3948247acd520238f4a90251572ca878654684aa2ada10e52550fb1e1816e43b90f243e8aae2ca84aa45551e7810912f2c580b10dccace0428ac62a08f7a1e191e638a83723e492ae91d84a253c949e8488d8a3319f0d0dcc10a047878612aa0127188e163119d3a723837203391ea10f912d47ac1023548f8e75f93450dcdc623868d823859c8e74e8ab680484aa042811e1e191ea10f98be2d583720bc8a2a48183a2066921a1f895b1481d3427b9931547ad5265269ee647a51e705b90f243d90fa7188e1a46acd820dc9ee64284f7b46a8f7a0478786479810271c8e2a354920638a81024b6847206480ee234923b0289fbd481e4a648d843648152373e48011481dc622ad8e164869c8e4aa8b264a851e705b878643d90ee43e91e349e9c6146acf7a46a91cb304810271c8e2a92592da06d969e03b83be003812691c815602389965209baa680828a65951ab05b90fa2ca816e43b878612a8ab6455e10e4284f7b05ba4da306810a1cc99061e191aa04083be94281be4b681fa3de915546ac47a13a90fa43da3e67b490d23888d9a84890a1469e26e05b96ba40290ee07e82ce0bd997945dc47288251570dc91e9453c4ea936513b7ac9f562ab951942ed51e7ac952d2b1cb2a2c8952d2a1c43e1089441299cb267c29c491bbc4a2164deb22caa4b104ae2762998a862cd87c6878890a1ea8f662b19cae1bb9d2a13685928f7877604a82093f3c08e8cd4fc31289f0d3a6c90a20c4acf2b38e993e2cdaa3d5c4462d84acf05b905e38a8acd3a6cace05b905e48f87863a693ba3ce93be1c88f561f38d9236087228e091753d5c6524e14f3b1e1a4424f18dca3888d9a74093853a6c16e4178e9a4ef923e3b98f3a4f18f53302a0b93cecab23b9878691d93867ff93a13a6c16e4178e133b99c7230687327618e7a45d8dfb06d8d3334e81d134ac7aa29c9cf533bc2ca44e4c4f1949dad2fcc1aa0f9993d2fac16e43e478b0f587892ecc16e43d4b8b05b90ed2dfcabe2fc4b1701780112b3c1764db4a832a094d62c594ce2ab94c61c887862b390ba4e68b2a3d584aa383947618ea40e02394b92c5cace42e939a2a094d63d587328049d864ca4af30b88be92a0ca8242e8acf05b94c52a0d4c62a081765044a834e6a47e53494c61e08f5682e8c0a532a0da51d4a1723ba2d1279c9e611384224b949e74b4843e4c2495f02388f70ac801115ac9620c0c08e197861e0c0876e8fa438315d80ed081cab27e341b333b81b208b8d2906ccd3262c41872858acd042dd4a0428b8a0618c167bd8bb22429d160e098320518662257a1e21ea84ae0ca98d210285d216488d63ce410b0618c1674581b214488f605189e63138e2a7048a822c58b7e0a9865e27f9ca6557810a043a2e67ec856a1c28206085a22e2bc8c4a37b85ba6458e120628e9937bcdee3b5824e3e24def0c8832a82a4207043820666b88d664e4a83704922e12b9832879857603b80360ca8e1294182ba63481d22138a822284c4f3059d1606181b214488f6313922e879857601880ee88c9e4e13a4c4f3059d1606181b2707820e08289fe88b99ae764a12d279c1b60aba19627f48f73059d1606441b30618c1674588f670f8b723b799ae01882167e7814637e8ea9061c18624288f670f8c1674581b237b9d167e7888605141b306188f62429c3e3059d167e7814622181460618b9a) (ReplayFast.packedGroup 5 0x3c816e3d0950e925a0124cf4f4305ba27a3868d82477a2268e04e032b38b8a03c802e2a08e0228b90f5380c0f200b8a8205b8a2e54440f32e28ace03c802e2a08e0243a900a3b8c64e3204e0303c802e2a08ee23808c83016843623b81fa0b3826e3208c8a3318d2e7bf8fc1380c02e3808a813b8c16e4a74ea706a996d3a6c43e1c88d852fac4a289f40f303ca26e18dcbea54540f3199802e18d809226b8a822e2879a10f8ace2c883ca13389860af80f207d9fee37c8e063318d9a1048e46361a2361c89495391c4a643a43cb545949e0f29fed380c64e192948d18dc63653a816e434463718d86672ec951118dc9ae1998b8a2a086361e6843e2b388e664b891e5a04b8b82f93b518dc63218d95092b3cb8a54248bf2afa12622f49af046811e41748fb0249bfe0af485311887aa29c88322438851158c7324ed8f828568db64a785624cf45f30488b2a12d8f1100bc02e16780fa4ed43b319680b108ddaf2093989500bc02e0ec859e03e950a545811e08d85163058c1a544950e10f8aae17c90ea48683be14245f31458c1a5438aae30595121e7843e2ca811e12d9f7689e8a2a7a98e163119d3a7238ea508dc59e03e802e54583b254282363058506306950e17c90ea3e08aae105811e48695b117ccaae544879e1058b2a04784b689e9f763859d3a72384122d681f6236822a2f2988e2b5a16e2f6423716780fa00b95161058b2a04783b254285f25439c6212aa012385933e74e9c8e3a68412544879e73e8b5a28a822a08d8b0685b987d17cc3b216780fa5428416047802e5458aae486929e2ca87ba3e086620429dda8f9951243a94ea1e784b689e8e163889d3a7238c661048b5a842822a58f9a8e17c8d6500bc3b216780fa542a2ae0ec859e03e950a042802d158d5da93c91dd00bcc0a16780fa3e0951211c8b2236aa4d282e950e4a790ea3f08cce32d9d7a00b43b316780fa3e0856223e95160eca15a301929e12882ce07e8b32544a49626b999d23ecb2a80488f90ecc59e03e950e1588ace0ec8bfe89b83da7f7929d2b3c59e03e8f825448b228f08df23318fc24a784ce2b390ea04080952b3c59e03e8b228f08df23318fc24a784ce3808dc631688ea047856210584a6842841201981f68f182be53a892a2b3948d336c09a05848fb718814638588fa5444acf18f9b69158c59e03e85622b3950d2ccc11e1e78a652b3c4364778a870f98e451d0c1020ef8095158c59e03e8742158474f6c99ed5)) (q (ReplayFast.packedGroup 4 0x199802e2a0856205b83ee80a456343a9c920fbc99238543cb18d89ae03c802e2a08c0a3cfa4d20f2856287f81b605b90a24028fe692086468ae43cb00b8a820f283ee917872281c8d8e723a2422ec43ef191816e42843cb5448e46934a27e4a740f30f293ba03c83ee91f95222ca950a040a00647292a292d91390fbc3ca4ee951e04780f2040802e2a0a0062fa92a10f2c0f200b8a821e683ca0fb93b691f93c600b8a82193810280191ca57093be24c87222aba06a7ed8d8a11e8d3617b81610fbc02e2a083ca03c93c204093b619386be4f183ee4e8870e0ef8cda48f470f24c8f3a3a793bd1afd3b6040a44213493be058872281a8d8a34d85ef019a00602395c280393a10f2c70e0f28bb603c802e2a085ee4729c624558e221c886bd17bcb2a040a00617b470f0f280f200b8a822ed81028018a2e3e392aa42ea01238893463669d861c3a06a54443cb00b8a820f280f291f951619381028018c824ab43cb03c802e2a0879a298a44254b843e0f24a6303c802e2a08ace29884d254b8e9a54a4a63040a006047879a4b68a623a68e492b3d5163e0a06d03ccace2e28e0203c802e2a0879a3d090ea19390ea3d8a45e925a01240d4f635b790e93d0ce02) (ReplayFast.packedGroup 3 0x9428e1100bc27a00b8a8203c83ca4ed8ee64ef8ab212793c638a923e1aca4764e8449f3b98f5109ec0f2042811e0f280f2911827a00b8a82936847a8828416306a50a18d95c109ec5ee03c83ca911802e2a0866638a8ac604795c21af847a141827a7188e1674e8fc109ecac6047879a54b8f9254a949e10fa4761c8864684694f2362853a1278cc6586827a10446bf38a95c20408d52809850a105923612c8635199c11e144851611e83be10586375aba27e54b45ef03c83ca9118e2a0479512545929e10f96ad165c59638543cb03c810a0f28b89158c65e8a543cb0f28bb6))))) (q (q (ReplayFast.packedGroup 2 0x742a469127c16a0f2c02e127944650d80fa1c8a06a3629c9e0f2925e7ac936d0f2c02e50d80fa12794461c8a06a3629c9e0f2a51e8c1936d127c02e50d849e49780fa193802e320936d127e5220f2c02e16d943509ecc1220c9dde2f38a5222740f321f8a1500bc27a03c83ca00b8c1a) (ReplayFast.packedGroup 1 0x54343cb0f281760f2849e4a782da12383e22ac93b6108850233a8d82742948d127c3ca127802e05d90ea2ac83e294895164eda21e3868d82)) (ReplayFast.packedGroup 0 0x127dcc27b543cb0f2802e50e817654243cb00b83ca50f8176)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35154629630594017455388723855178735293444),(5,11407237199202829),(6,55399466),(9,41482792),(11,55673428),(13,53550733),(17,26078947983),(20,53304491),(31,50953375),(33,27834000527),(37,13357125811862),(39,105667),(45,50393631),(49,2310120247046198598282),(50,8881056499690080),(57,4403268670219446922),(60,8319469918392873),(62,28479629388),(66,66446017),(74,2365785831289837939374),(81,34007775796),(83,10066995192540174),(84,26085768853),(85,21381065870),(86,34141716122),(87,34560377533),(88,25543126158),(89,34279874207),(94,62740135),(95,1108825958293239254543),(96,13210409554496),(97,17488097962726),(99,4476193597595150),(103,2255782325891669563),(108,14318928742480),(116,31182112809),(129,4264468891607096),(132,32123737741),(134,34291417268),(140,17615046121520),(141,8316453102055473),(142,31724754060),(157,26222869534),(158,8918789554012853),(160,8326485404186),(167,20217631886863),(168,50157199),(170,62740111),(172,63276686),(176,16792832002101),(192,32408968863),(195,8315216174532628),(197,17480700484766),(203,8597929985124405),(204,32273978084),(205,16792828323893),(206,12254117390896),(208,17349582639844),(211,8989016565060799),(215,2200047664321814554),(216,13079560656958),(217,17623906076708),(218,17624978237493),(220,2365622609268790340668),(224,14595956746893),(228,7755433906367141),(229,12943598102674),(231,16796188238996),(236,27836882060),(238,24200636456),(239,25954172462),(240,21311373992998),(241,31197055017),(242,33349019732),(251,51438197307),(254,31870799057),(255,9023854648260658),(256,8918855859934362),(257,11052161512006698),(258,64326293),(263,1155105404916018214456),(265,17623910798396),(266,8322989446175),(268,2255887531376405018),(273,66975412),(277,26130208041525),(289,17480542092831),(292,25815497791),(295,2365785726291452986543),(299,31720032312),(323,4406377164338744),(326,539329297475363698656260),(333,17626208529589),(334,2201175560589974042),(335,14664810449556),(336,55679173),(337,8600683877341332),(338,59877573),(339,2021311396764995087),(344,32400839855),(346,34288803487),(349,53552781),(354,13940306100655626),(356,8742556431919),(357,26336353089074),(358,27971652747),(360,8945505430186549),(362,3510866559788935055420),(364,5984763572326273548),(366,16241730285618),(367,9023439091300913),(368,4511953607518925965),(374,16245767637132),(377,591423245648336684886588),(380,984165112332262958710294),(384,11759152459977801),(385,11757088458443790),(386,17557481424577),(387,13449173917031486),(388,62754447),(389,16383207118022),(390,14321487285390),(391,16383207117966),(392,16383207115918),(393,16383071587470),(412,33617721539),(413,1126334332139818734106),(417,28680079572027),(418,4406445476190793),(419,11970670340647444),(420,11970670339852308),(421,47270111824),(422,7755433906366629),(423,15147331848340),(424,66431669),(425,16796599290004),(426,8072368135432852),(427,9024618765864629),(437,17478142443583),(438,33327476801),(442,34425137303),(443,17075303983),(444,108180),(446,34409105548),(461,2292092596138572814),(462,4475093413302831),(463,4406370308224565),(464,13357528464942),(467,9024756204002475),(473,2199871742057140762),(479,7984500742729),(482,12941289089577),(499,24202299093072),(500,16243074091148),(515,19596479599124),(516,33864349761),(521,16317309628629),(522,9023164212341289),(526,28507736741),(528,8744182526005),(532,2365749660037344232117),(535,51734693),(536,4620181838129901781),(537,4403829691307292725),(538,25543126155),(539,17626206939836),(545,16791486146613),(549,4620675246528254692),(553,65134825),(554,34559087313),(557,3445156145644988954),(559,2365785796659931099340),(560,8354875116201114),(564,41756302),(565,9024618765866178),(573,32384818314),(574,16383071845551),(576,31198890025),(580,3529349403720036949577),(583,33885903564),(585,7155734524663464994),(593,305188691342936620134849570),(594,1035021001272032513551),(598,16592452820682),(599,16589218718858),(603,17625670326469),(604,4620675243831819439),(606,9023993152580144),(607,2039504472368259120),(608,8141842048179854),(610,26267917804111),(613,17487022103726),(614,5984022775561750540),(628,13237654818941481),(632,25277581368),(633,17343125158452),(637,17074683957790),(638,2365785690556790317250),(642,4620181422986845863),(644,21594708401695),(649,8918859492484786),(651,8744180423227),(656,17557488263855),(657,5119930603506775060),(661,27400376385),(665,2255781978260135450),(672,28507678796),(673,12935531624489),(674,8918789685606581),(675,16593123117196),(677,33349820649),(678,17350658468020),(679,4548370808364689556),(680,8738939655471680),(681,17626476936372),(695,25854794059832),(696,25854794051649),(699,1990149329748908232970808),(700,2039434103625912873),(705,34425137384),(709,27565565069),(713,26130208045115),(716,8605117478447),(719,27962185867),(720,4620675312551296175),(721,13215371399232),(724,26130208839740),(728,17557086397166),(730,4263158245241868),(735,17557086395582),(744,17626207213756),(750,26267917806702),(751,26267917806654),(752,26267917802558),(753,51304520766),(754,16243342526526),(756,3249875115613722011678),(758,8319480277553214),(760,17626477227246),(761,34136948264),(763,8744180433467),(764,17614497930793),(780,64317605),(781,9023993152580152),(782,3027305320353377849926),(784,207631),(785,213789),(786,16791486097968),(787,1173551973409853300783),(788,219933),(789,221981),(790,211743),(792,9024614859626125),(793,219935),(794,221983),(795,6626077453606441),(796,199463),(799,217897),(801,31724738616),(803,217903),(805,3947873821806095),(807,213813),(808,8812203233879211),(809,16262657589),(810,13393442824825419),(811,211767),(812,84213307),(813,215863),(815,8458431308800576),(816,13215377702976),(817,211771),(818,31724754084),(820,62496963),(823,17209454072986),(827,32257901105),(828,222017),(829,10844766802307604),(830,203589),(831,4620675451342932162),(832,600638190020487831081),(835,215881),(836,217929),(837,2328764796420014506014),(838,34409108644),(840,213837),(842,4566420321987822773),(843,219981),(844,34403338281),(845,211791),(846,34420901929),(847,26334344288841),(849,4477021452532756),(850,8606332267061),(851,1118157698477461639736),(852,41757835),(854,7444104811786046486),(855,12386576660008),(856,7588219999861902358),(857,7516303143849202714),(858,5121339150920865306),(859,7444245549811274778),(860,7732475925962986522),(861,17412250745952),(862,1155014416064855172122),(863,208745),(864,215929),(865,2255782325351905339),(870,220001),(871,17557486935744),(872,32930621074),(873,17617463613489),(874,17556950058165),(875,28639308938),(876,17624996049456),(877,8989158435554485),(878,33480354509),(881,217969),(882,51304522287),(883,32275026660),(884,62215818),(887,27836910734),(888,34374442537),(891,2254760449147834493489),(893,195449),(894,34405435433),(899,1173570163732780195902),(906,50683551),(907,51207214),(910,4401787758904896051),(920,49895071),(922,66141224),(923,2255887531376670258),(925,8606200395317),(926,17625653529237),(927,8947696120647710),(928,34276206751),(930,8314800612336164),(931,65073192),(932,14868687440020),(933,11689812225725452),(936,2292092597885236783),(937,9023164480773673),(938,22860077112),(939,44908175),(940,34141461550),(941,17694791414464),(942,14872044980884),(943,51199631),(945,591423245649162930270268),(946,33476151477),(948,12254926936114),(949,8315765928256548),(951,9024618900859596),(952,7778340206127),(961,2183901960995908116),(963,2183724730905022996),(964,257992979207228885844251915286),(972,11548804290746953),(973,34290894495),(975,66970307),(978,17487010552974),(979,66164829),(980,17555863995039),(981,17556950080692),(983,17626476956353),(985,8989433991109301),(986,13426109248064),(987,11266773109733417),(988,24184383016),(989,8316591367289912),(991,56537420329),(993,17487022115502),(994,17556950080706),(1008,42176378415),(1011,17555867409055),(1015,17350658477780),(1016,8744182524475),(1033,13218340175924),(1097,8316590561983500),(1099,14321216726158),(1100,8315216174535700),(1103,14250881662618),(1107,8953974057426078),(1108,8313688749263380),(1116,47277739),(1117,17350791627444),(1133,33347194053),(1141,47410614825),(1144,8744180430907),(1145,14321216741010),(1152,16246159467021),(1155,6696460158005289),(1158,4476532222090778),(1160,55929494),(1161,4477021452532795),(1163,31720032396),(1166,25277581455),(1181,276136581428261460399113226),(1184,49629845),(1185,1172606436563211747620382),(1202,17480558378048),(1205,97439),(1206,23398792854),(1208,8743226996271),(1223,16516865380916),(1260,4582913873753182778),(1308,14183622296145),(1310,25945781294),(1311,16520376795729),(1316,33885903591),(1328,10384756063343622),(1339,8457459708760640),(1367,8318860190095413),(1368,16247378778820),(1370,29979920524),(1373,4402984716636067381),(1375,17338547094074),(1377,591423100615464414110746),(1378,7859263928879145),(1383,8599510801476132),(1384,4401505868383805988),(1385,8950045889560639),(1387,29979923620),(1388,26088914478),(1393,3825818751481446430),(1394,31197056041),(1396,15972898995241),(1398,34425104563),(1399,58554532),(1400,30783137451),(1403,6869052741246809118),(1404,4406374609231892),(1405,8314789336205325),(1407,17615046121508),(1408,4257670494322706956),(1413,16593392080031),(1416,17615039783461),(1417,13426109235776),(1418,17063668138554),(1420,31733938340),(1422,16799283116148),(1425,8948804636148287),(1429,122535),(1435,41759886),(1442,17415074572453),(1444,15962819579965),(1445,8743629649455),(1446,12390745538100),(1450,31724750988),(1451,8735442099738),(1452,15968194599016),(1458,14042973902900),(1461,8953894180286561),(1465,8596687921635877),(1476,8596687921635365),(1499,13449173369910831),(1500,4406377427793464),(1523,4402422312391178288),(1527,6626916070092853),(1529,14869495103126),(1531,4620286973400348729),(1537,4258727687518986293),(1538,17623373916264),(1544,7329778860323369),(1548,16241731913778),(1551,45956762),(1553,15968196184168),(1571,13288242442288),(1575,14315974336553),(1578,17350650075843),(1583,21594709194290),(1588,16799272355956),(1601,17625669553880),(1607,3429080332567602214),(1608,8954169058195553),(1610,4602449396973798575),(1611,591339711614090814191130),(1624,26130208037435),(1637,11704606678569),(1660,17617732007471),(1663,8317830741678160),(1665,4403832713893959722),(1680,32805062837),(1689,8601229863741500),(1731,126612),(1732,34426684079),(1733,8882986581084364),(1737,65887403),(1766,4295746327935242320),(1774,32527967893),(1775,8811378329066123),(1776,910663148649232209188790345),(1777,10915478741215766),(1778,14539263310588438),(1780,11056284949047858),(1782,195425),(1783,213845),(1786,4476027470392616990),(1787,193345),(1788,31855302287),(1789,9024618896928981),(1790,17074703682757),(1791,104107),(1792,101029),(1793,55675557),(1794,9059458332065983),(1795,53578405),(1796,47277717),(1797,62215821),(1798,61429389),(1799,62741675),(1800,4620604464796129980),(1801,11758256689549838),(1802,64317619),(1803,62773993),(1804,32946377446),(1808,102055),(1809,13378805574973500),(1810,11056491107474970),(1811,2183901962205182025),(1812,8918790232984770),(1813,62740106),(1814,17626477220583),(1815,56704660),(1816,100204091),(1817,196477),(1818,2292234987865406524),(1819,215893),(1820,65355412),(1822,491976252709082385125956),(1823,4620463706059348553),(1825,2256100635178203156),(1827,213885),(1828,51304528415),(1829,51304528449),(1830,17557486934716),(1831,211839),(1833,53565069),(1834,65350804),(1835,8988677405264066),(1839,8777776389260469),(1840,8988677133927599),(1844,16796599294612),(1845,32274502374),(1846,34289608370),(1849,17144362944706),(1850,9024618089248923),(1852,61171877),(1854,51035564091),(1855,9024618095294652),(1856,24204447889481),(1859,21594306541109),(1862,9024618892720309),(1865,33476156085),(1867,7444104398663094806),(1870,213819),(1871,161591),(1873,577218187818277471269910),(1876,32400837807),(1880,1173624313787094956088),(1884,1155014979221235724336),(1885,32806906549),(1886,21319290475039),(1888,17626476964056),(1889,29041978015),(1890,17557489016479),(1892,61184197),(1893,49888922),(1896,45665790517),(1897,21314999447590),(1898,2365785690763346150578),(1899,1173551972241622196271),(1900,219989),(1901,17557489051864),(1902,2365677497923269665942),(1904,11969020535539732),(1905,23932512403),(1906,25854790905897),(1907,4263986241497620),(1909,26084195990),(1910,50945695),(1911,17626208522421),(1915,2292129433137478712),(1919,13480089613266992),(1920,6633563740602405424),(1921,13268983380734000),(1924,34291970741),(1926,25854794051625),(1927,4403829684195877436),(1928,15147331852436),(1930,32273452197),(1931,12964304722907216),(1932,8606197249556),(1933,23931201683),(1935,8989434125343426),(1936,17557070896295),(1938,2292234984105475128),(1939,50937490),(1941,157513921144741622433232223254),(1944,26267918594622),(1945,26079997578),(1947,6677217972756),(1948,2328764795595381860894),(1951,11757088458445326),(1952,26267917808190),(1953,26267917515835),(1954,8986336369925774),(1957,56001620027),(1962,1551237266160295830655558),(1963,26267918593134),(1964,26267915417135),(1967,13210398785593),(1968,16524814698700),(1969,267254543497694295356508789312534),(1972,51304528446),(1974,34291970798),(1975,9024756338774756),(1976,17556950077656),(1977,50497622569),(1978,7755158359741580),(1979,22967089928777),(1982,3811453721503374023194),(1983,11689678545656332),(1984,28639313558),(1985,25854794051637),(1987,21594306541103),(1988,4477017022565407),(1989,17555867407558),(1990,14820949685736006),(1993,1071499419523797518348),(1994,4439649723683019926),(1995,62232773),(1997,8989227823758511),(1998,31452649103),(1999,4620674970305546434),(2000,4620675175792346302),(2001,5912986078203382825),(2003,16593392081550),(2004,16589230792334),(2006,8744173873717),(2007,17626204326588),(2009,13237930111314488),(2012,17557084275375),(2013,4477021058004511),(2014,9024755802143919),(2016,1155014416271013602330),(2017,108330555),(2019,2183901135422660664),(2020,2183901960056381496),(2021,12006615063509052),(2022,3825814560536042048),(2023,62220453),(2026,12048769031279),(2027,23380216818196),(2030,23395368511),(2031,25277581452),(2032,17626476141739),(2034,2256065244646371381),(2035,51035567181),(2036,548644650502140644844564),(2038,2292125372775164442),(2041,32677944012),(2042,8735442102810),(2045,9024755129766063),(2046,25949978254),(2047,2291987044768715311),(2052,33322549),(2053,591413968163010435381304),(2055,13355510999178),(2056,591413967317209095106613),(2057,49888915),(2061,8847524773337796),(2062,1173497366922792041531),(2063,13378666921752635),(2064,26084189327),(2066,8388202042303630),(2067,4548371017213778100),(2068,8388131031955086),(2069,11760047558270534),(2070,4620675451740062908),(2071,8602973934139),(2072,8738115021465630),(2073,24202298038857),(2074,24204447887437),(2075,34276475551),(2076,24202298040397),(2077,9024754724996286),(2078,9024618900081365),(2079,19526681900052),(2082,4403268667934059154),(2083,34291942078),(2085,5992621180473892),(2088,8812409392309419),(2090,8601226634651684),(2091,34406427184),(2093,62740109),(2098,121509),(2100,53577357),(2101,6625946055496231),(2103,63530645),(2104,16800082389668),(2105,9024618896923324),(2107,2328801178442146092186),(2108,9024613790091964),(2111,16270021216),(2112,16524537583269),(2113,8777846447249605),(2114,38401752590),(2115,1173570164832963957310),(2116,25854794043945),(2118,24206058496073),(2119,12391577135652425),(2120,24202299088457),(2121,9024343484254936),(2122,61188293),(2123,34022468292),(2124,27410080335),(2126,13449173906783279),(2127,34425138408),(2128,15959186235433),(2129,15959188594217),(2130,21231858728),(2133,33864349736),(2135,2365677498612075037877),(2136,25811255336),(2137,17480549957663),(2138,20218434833935),(2139,119461),(2141,25811287615),(2142,13215371395112),(2143,7472294064859200),(2144,61168807),(2145,29976250409),(2146,62741671),(2147,8879677144875584),(2148,13217534869550),(2149,119463),(2150,4263986241247817),(2151,19632013352),(2152,17475986571329),(2153,45700749),(2154,45700773),(2156,44901514),(2157,16593399697549),(2158,8950045889577536),(2159,8457464676663872),(2166,16240627443237),(2170,14871908396178),(2172,34290919617),(2174,34290893487),(2175,34290913473),(2176,67207743),(2178,33483489980),(2179,34290894486),(2180,23376050819604),(2181,2328765360748400822420),(2182,14539888233848351),(2183,26267917517371),(2184,64309909),(2186,8877339075737630),(2187,65132265),(2190,16934844335766),(2192,51035544123),(2193,4547100729602796096),(2195,3405716269398484089868),(2196,2630916636562431440908),(2197,34022458044),(2198,34132755007),(2199,26198391443512),(2200,4566455164511287461),(2203,34291942063),(2204,1173624206928308641854),(2205,17557487739597),(2206,26267917514271),(2207,4403346247802394),(2210,4263986240721461),(2211,51170310687),(2212,17615018549295),(2217,26130208823861),(2218,34288796350),(2220,24202298039885),(2221,62217387),(2225,17349986081484),(2226,8987161398162573),(2230,8883537142995668),(2231,17349582638796),(2232,23381431069204),(2233,55404693),(2234,34116501023),(2236,34157491941),(2237,12955628209216041),(2238,62215835),(2239,295536007888346133676176406),(2244,15284770000534),(2245,14252089364110),(2246,21380013195),(2248,4602590134457166511),(2249,23379083825),(2250,6849877880154925628),(2251,16516053500465),(2253,17555867409038),(2254,13378666919920187),(2255,6633282058657239600),(2256,13237654550506025),(2257,19662099985422),(2258,16247378778764),(2260,15902170780814),(2261,13210396685369),(2262,17557486934703),(2263,8950041593282617),(2264,25855332233269),(2265,13242542235877428),(2267,17615032710703),(2270,7190821237727808),(2271,8811378329098381),(2272,25854793265193),(2274,26130208047675),(2275,31762997),(2276,2183725488440119856),(2277,25795002429),(2278,1903479532863327862830),(2279,16383207119502),(2280,31998188174),(2281,31998188207),(2282,17615019073549),(2284,8742317677729488),(2285,145115121224402668822580431876),(2287,17143954774676),(2288,51035567217),(2289,34279889583),(2290,13378805572876348),(2291,16247378249356),(2292,17349582637227),(2293,2039433621913493545),(2294,17557086397103),(2301,34425138420),(2302,17557489050319),(2303,6274233597713961),(2305,65885834),(2306,13352958499978),(2308,55936159),(2310,22311886377),(2311,45700751),(2312,7514189740625908775),(2313,12382404369959),(2315,17137228655759),(2316,17419508744885),(2318,4405824853417531),(2319,2292093906378340425),(2320,34290893471),(2321,34288796319),(2324,17068644167777),(2326,8883525435584609),(2328,8882975679766625),(2329,21247109770),(2331,21380015758),(2333,54363295),(2341,34022458037),(2343,2328764795595381598750),(2344,8456640042919454),(2345,65366675),(2347,56698903),(2350,33471163039),(2353,17556942717621),(2354,21594993358383),(2355,2291247828820851771),(2356,34288796335),(2358,33483489982),(2360,34425137317),(2361,32806906564),(2362,17626477976743),(2365,11970670339854868),(2368,34020360885),(2371,11971292036370964),(2372,8390053165866123),(2375,49897119),(2376,66936479),(2378,8318658068973723),(2381,17623371304040),(2382,2183901135422660649)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27092,get4 s27092 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27092 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147927523fc796894473f33489f90bec2fa59146db7088ba11adcad279c467711f873d164c8826bf448b5fe81325ce428f17d828e252444304092210c1c4d606b401f05d81961b6801e065830654343771618b19069cab62ca8cae3319c9e0f38412069860d0d7cbfa81643073e7a41106bcb4225c419706b816a05d801e06590ea4188b0240e8306442848a2ca811e0d7430713b8c022d584da2a9419705d8306065435f1109fd90c1c3062ed82ea04084ee35484de765a0261d8877219c80110c1c2ea1cc817613b83760c18f36300829676a43071378fae01f42eb60f812616441a706981f67ea419713b8f8292e933e4779dda4a7848e06a81964ed84de0bd81b664742973008abe29d8a7e2969cae3d541af007816a05d829605d816a2c0835e40e899205d816a2c0835e40e83d206b88e24418fea0ba8306418435f05d835e2c0810235486763e68dad19dc17623f81023548a5219d924260f812615146771ad8d5d151ceea004435f04081760d78fae7c043772c087320c29c2a70487de8ef85450d7c1023548f3636b43070478b220d7429754290ea477829654586b64ed42973e0a4ba4cf844247782ea0dd810294893b64a7811e11f82f606a86760f08b2232e95123238bf67b6a4ea24a82960198156049830663d46b712586b52d5c4468f64b4f1e78e6d2c0c73229f80ea7498eca6c3a10529dc72a29d88922c04b1b18b9e7d2b3c9368cf40e71ca8a7e039496f29f8eca749896d0fadcda0fa4ac72588b61257c72a29f8eca749a105166c59a2574a7b2508d3e84e4a6b24a9615299d2b206a91f1298d28a06a91c1297c61a0274a174f581fa4af48e31ca8a6e76d483323089151adc4221ad47b7027a041120c7b67be42db91b895d007c17600782da10893cd0f7c11a0479069007c1760b686da00784963e793ce7188e2633c8e8e0f785027768481007c2da007817655042db0b688e220c816a05d898740ea012418481330385350b6c16a20c801e89684ee13882da26188123039dde14d81766c38e563fa8a8a0e1a1960f7920d261cb4e20c801e89684ee13886be0f782de68f48e305a801e20c88e123ddce685748e305d9109237c06618748330b6801e20c867e13b81021cc811203b800e1a44833285a4a6164c1020228d5223d449f3eba4b9126ce2e00442fb126848a49042db05d849e00782da0be934a11089860f493ca0478b2a0bd867647c449f0b688de05d92b10b6c01e16488e2127883205d816a40e844212682da297449f23888de05d849d238c592237801e19f84ee137a0262384a5f37283d277f4a5312682da372837677f459305d88de007816a92988d6285900e12685924184a1704084ee13781623afa4b9237c01e2378a1626181764f2a0124d24a1706b8176276cf9a92e41af05d81ad261c17654e48df00788de05d816a261903a264d0628049109261c67e040808a055812623848ff10884424b748e3040873287a48df238842205d816a2379061238c01e05d816a92988d6238906289686b63fa48e392981029478d5211ea19e1ad88df3baa4b9235cfae793910920cc17686846b732c8f6d1a4c07e77684dd1a3cb0a70c8b1117bdf961a345b705b910d146c7aa2cda0e62ea8ba623fa32233f401f00786da0078176948848294892b64f381fa04092da3a383de65f44830b292b5086cda669a401f007844e065cc022af84ee0868b622538966258a13e276889202788d6065447703f9f29065c4760658cca08496a9113cf3e36a43eb261809e73043770f783d2456436f108844e4f4401f05d801e13b8376086934a0db82e72fd82e50dbc0da4f284221e4953629391f20fa836d0ddc01e0bec7323e69d8606bc16a43f401f05d801e0dd82fa06b436f0bd8cf67f48c9a1ae86b66f242fb13b821a0b9c2e629a87322af9ede2c442e72afa3f506bc2e6007837613b846a16d81ae0db9a6906bc4ee1cc846a16da32e0be81ad0ddc2e600787322af8b0a29e8b1226484ee05a8e561369f410dbc2da127401f0b98832285816a2fd85b606b801e4f4935212082f60f48d0247e401f2fd81ae16d87920db903a39380da007436f2fd81ae13b846a16d87320bec10204481b670498fe68e9a2690983ea3dc41af16d87924ae924217b922a0bd811e7e0401f293848e0f4850275c8ce233988e623888de32b8c9e6f7836e0dd868e94386920be801e76981ae1464a170b98bf6264879205a88124039062047848229949931cc8f3676148330b9a32d127c16a40342e70b9899205d816a948849e418903a0f482f620c49af5f69c1268d48335769a21127c7322af831a14d8b0a28a8a7a297849e108844e20c449f1e4816a4419062127847e3828cf23db8fe9264e5222fd89921138811264c1760b98bf6948816a13b846e68e83de3fa48334b785364f4449f8ce8b563ba8b1a127470f00991f91afc0263fd42930a483ae10146b3023a3a1199c08e377463724d860117bd22a29392b916dc4421139351) (ReplayFast.packedGroup 6 0x2c785e51aec63e79f430f0c3913208791511a9d5c641e469f1e4a2e23559c6e3158dfe04f874a8ca469b007908a28b9079165dc6212a859519dd36e4de8a3a4df45a37058d1914fcbae9018cc9115c7da085441f23b94e10fcc8ea23c94d90eed6aa8f49fbd0a0c05a5cf409709295f5011c28202583e24b7811e01196ae48a8e2a0ee915a042934a0b88a8669a8c124d343e305184710eec04602593522c7879e40e811a3b380f61309c923858e1a3888c467238d82319a3c27f3814e4d2932e019866202c931a015805e04f80120ee80ce03f9ee672a934d025c3e2011809606487890f8c3e20a084723048046064809606283d662b43e30f8804610783da025818a06498950f8c41e0a0804611c815e06483da62b818a025c09645e43431cb82d321786990a0c04600792fe0259371065c3225bb40970479fe9011c01e011945602581964d58c124f595da0bd9ac60f591fd065c01e51580964d59546065802e0368a4e45d953a1158e0676ca50e52a419755180960079456046819645d953a247847253988f21cc93560a0885e0688c321f786a66ee88650a0d4e623c805a5cf8282539864a52a42831e788fe04f80ce02b9805065cdba068917606541f30178dae03f8b15065d54654e88ea52a935611c91fe062887e62e834262d40974d5801e515954202585a200b40974d58096065801e515872e5a2828207c93550a0c15e550953a52a887647f88a620a41f3550953a52a887647f88a606298b5065c01e0429455025d5424d5801e515811a551879e28f809600b8a9a036828276894e63559c6e3158dfe04f84562d4805654e88da0998a8e217a0a9025d356550954628f8096539a2a652a8dfe3608195025c72e4d595425518a3e1e787a252a80960658dda311813e0338a9e1a7853e1fa91b647f818a0fc888262841971c99f05025ca3e47f818a0fca3422208dda3799c8e31f8b5209681f1011d356007910a51581024f5809671c804670482d228592da0bd8c1266c4097007945602583e200b4097550801e515910a0408fae02583da4f582f60408a164b692be12884063338cb66f1819670499a1151cd3a39a450359582b5125c3da2bb448f123893224b9259123d42e250926511fdc126b1442312c8a79025c4ca025441f55093ce804934d0ffc86e0ff404709c9c7251e9ffa026809e01143f72c88d490f8d3d64d58ca655042df132913e026a0510b4d10a55193d64d592be0bd84a22d38a3e293954200b9c7203888d505dc79e71a401f05d801d05aca2a28e9d760f2401f05a801d065c72e92b401f0b48fea06584960b7801e0fd82d206583e21a890ea1c690622ca9dee22090a50f8c01e0b481964419c963868d827b990a50b7c1960b48985065c16a06584220b490610b2c9362b3855618f8dbe3318d368159f0d065c16a0b482de06586a243a8792007871a44282ca3fa906211f8a7e43fa35a27e90be435836e42941970b4903a0b7910a0b28b36395801e0658fea4188ca643a83e243f8a422fea07a2b29e3e2289ff50f8c47e2ac8f6e29f8ce21ae9bc90b2c01e0b483e213b900e12384da0b29a3d0b7c16a0b4841e0b78fe9107c01e0b483e22ac91061e7910a3948e4e19d827215190620478b2211f841e14090ea3388ce61cb80ea32b8cc672398be1049cfa2d682fe22c8a2a28d9cd275d90be1d6996243f896615890d612086c658d83ce212894519de32605a82d244182d200783e2403848e1408ce233190620479c49151c16a00782d2441906219d90390b4c1760b48a6600783e2947847a112801e151a21e3898cf214082de3a19dd9151d83e04981023548545299c2d22ed810213b84de3548a628098011298c09e02382b23d242d305d82d10bec47a94742d30b4a5220408fae77542d305d82fa0b4a326112801e2e98196007844a2988b3613b84661a883ca8c983e22998aea11e9e41299e3260f898fa2298a6683f9a45298c4ee8c98b890b4c01e11282d204092da2f3856a2a08bfa93a86a200783e28c984ee63e812a2984a8300783e28c9997d0b4c44a04092da8c984ee11b99820078bce2a081fa0b44a8300783e249092ba2ac841e110929d298ca820078a622f791364a3929e0db927d2f7c1fa06a91792f3e32613b84662e942fb4af82ca28582fa04092da13b84de6614bb32b59a5d2e9c3e268e4b8b11b8c2e69a4aeb2ac871a1408cea3608aea2e2a0fe47c4b8b1c68a7e7b994a10dbc71a220853218b9c790b4c4424ed924245e81aa0b4848e0db8bfa29de4ea644436f007871a0db93d228e8a752d8c7ca149852a027a23a02386262f781612d5c7a275d4b435299ee647e4b1b06a83c12b8cb1e8f0426f01688ee09b4a831e4879a2a04a7f8e09bee3db4a770f89e062b848df16088dd107c78e107473f300873d1adc6b69274a5b334a0491abcc0e1ab4a534a08eb9289c71a79249fb0428d9d005c5a600549932ae8a2525ccc063d741972b48195252deda25389568fe809e714451f)) (q (ReplayFast.packedGroup 6 0x3819c9e3668bba1f389b21798a1536acae237c9c9e38a8dca4914d571e093ea2ac8102488802e4e58a3a7134a5b2c881ce1e0841611b8d5636a8ab67188e167238a5a4b88e2a4b04dab482954e0408ab20f9922233c802d355cbee35587222c88e2a8e28df237f8cc63608fc28e09141355c78248482e223aa3d652c4a5b8ca8a17110802d05ac7a205a44a713b846d073c46e129a1fe25c8e4687e81ce4908eea36aa1964f282ce4f488ea227917a5248d55073c46e129a1f2391a1fa0e2a442929870e113a1fe86089722af8c062278dce1fb9492285922e12b81ce02b80a22c598224ac8a5a1e24e4711b84a6113846e129a1f20e28c0687e838e25ca44287f8abe1cc9caa929a1821a38dce1c087ee5248a1648b84ae02b80a22c5862251f982205b86bd382c2ce0b89129380c71285f4cb31cc8cb137dc16e4134de30b1997d377df9a03e474f707874d25fc64224d897d34fca022f58a0d345c01e5144cb719a878e359419f1e0819d2d5ca2a2d58d1523fc8f2016879e1f38d8e3489c8e7bf9fcd1aac0ea1aa487b28a8a3a377459303380ea78c802d129c5921298fbe21ea06e446487b16484a605b953d129c592129887a302a4466c4816e4068d3e1af487b129859221e8ef681b957d21ec592378887a23f8fb681b911123fccb614188fe0408162023809e81b48ff40686be12888fd32dc512134901a2fc86bd21ec59294891121af887a32d4de305b84a716484a63029b124ae8d3e47e44a7164953612992ba0b392ba47e83e606aa14686098f9129d3d23eaa06e44184a654d84ce47e88ff0b883e668f45931648de223f8ef24f38f5258a48ff3788c0a1e78592105811e2c888fe911a2aa6c4847a05b90163f08cd63318d9a37ca27e2d690c6236866228190ae258a12243748ff0478c0a3e78f52440a2aa6c4847a4ad9c4a3358c66842806601c94f619789628cd88fe02c4de31648de23bc93ce81b9629378c592378816e37d8fb281b910d37dc79e8e28e063669d0242b84d20408d528098f460044de32c8811e164841654c8f9e81b9102129a3c22cc8df24ad8c5a33184ce842841201981f60adc2b659582bd2fcc3e63784af303380ea721802d164c5922bc8c0a37da4466c490023f481b62fc4df72bc8c0a164879e9119b1237d8e0200b872e06d86be2948d31380c7222c88e0137ddb122c8900e3f08cce3608df600b80ea1cb9b0e06d86be2949fc20734df728e90a684486bd377cb5600b4af337d85923778e0a1e7906623a8fd227d8af24144e137139051382d0623baa06d377cdf637787222c885921e78416382802e03a872e1af89f62ac9dca3b18dda28a9c8e7348ce22d64e0b1c88e031058a3a8ca8dfe3609e1a1af4ddf3778df713492d5377c59219f90fd233c4a22cc459316488ce05ba4d2490917a34fc1b690648cf05b85920508f3e9348d3e1cb81b60098a52074a22e08383e63aa84ae07c88cd073c1fa0b1a09665f81ce6384d3f164a4d22c887be050879e00b866a1c68a3a03d8ab20098d9e49fa1123758d3e3569d2e16085527c5928d367cfc274f9d79164c59205b93ca45ea0fe32dc8a60b8a141164c16e2c88142164867e4ac8fc23338cb675e8025164c142133867e129802622994a20f9859119fc8ea19f802e1cb8a5200988a683f81d20b881c25249a9119fc8ea19f8a3a83f802622982e26a4a2da6a647971e5992d357c08e199870205846e72588a0506bcc0a2599f721339f7a06b875e1b946ab1e886a910ac1fa10a4d5706a990d34fcb220478d6d120c62e1208d1e2664d03007946533fc01e5174cf7007909133cca3a1e39f6637da03d33ae25a3204ce771894212c9d06a2c990f1338c8ea23c90c1336cb2a1044cb30e28cb132ec2666184cb385b8b0d329c5523c44a4b007908128cc01e41d451f2928a3219a87161479f11327cb16176416b2b481691d2c74a31f44232ca8421326c4b612c9005320e17656942df24a82dd2c9c78e2c9441f239841d17bc78e17b4c7f1e3a329315c78e28e871a7584beb49a927249b925e1e38be31c685e5218c7d62f846e71b988612f8c7e62484b4b2d2864618c93f52f7c6e21bfa1252f3c01e8584ba70079459121c486421478b51c8789297c52614a8a5d2e2c816066461756a961e09295710d3c6160d385667cf4b4b4ff862e50a445700f84560664aeb00792652b2c4d239a4a8707681d66bb4a831d8a5290a0c8f20a04a7f007919929ec01e5124a67007926128dc3ae65549872618a366bb81ce62d4a430d498860c9979d0d4c3220d497e128de0d62614a176c98be1261d94a60781ea64944c312a84c241949472138822228492f65599461a097b1168c5a21be48ff15d8a59153c9ca15348d700a829e00894c1233c816248486f2169e29219d26206a9195212e32e465944a0b5926120ad41650d85324ff478b84c948619294bd1d2ca3a897441f1e5a3c90fcc3f21079535177dbfe17485de15287da70646c72338b49179caae) (ReplayFast.packedGroup 6 0x6d855e16dc20e86aa22e074455f05b9996407451f14181ce9478503298807d080caf25b5409b00581fe026851e08042af85b8026700819a0e7882e00b89fe25e8c360ab8501156e13e2c1838e6c3451f14180260d8840e0e283860de9c02066a16e0e787d600b81c225e8c36140c1ee075996d103cd320a682310d8c0ae0d8a16e8328a0d0d8cd3234e8a090bfc73264180260afc1c234c838a938420300581fe1448c1a02681ce10580260ad84aa0af838a0e1837a700819a85b86f20e787d61f6a2f220b95d20708a8e1eb8ca208042bf1e09f8637ca3ca23691260968cb90adc0a202b82b682d85010adc2be705a3b270642b32678a0107fc09a07384ea07f423308c962257f41ff005809a93685127ee802607f82b20ad81b602c88aa27c81d286a82010adc01614481ce869806200e804206d81f60e283860de819a85b86f20e7a2f2574a0ed0acc51290781b600d81f6066a16e20b82033dd8bda07781ee64041ff00581ce19881fe0ac80b286981b607d83860dea0ca066a16e7008b161f587da2809e36267876255841f707d8bc907fe41e0288362700819a2418a8d026ce2a02641f727a81d1026c10200581ce298809a06e838e0df9dc613041bb04092da110802e01f83be14181fa687999e28e82c63a3409b040841672a8c1a936838e11e809a0ef414342d863a439409b07e86ea2c192da22381ba71899c663ca422385407b25a88fa1584017005809a4f480160268d1600581ce026954612a807a54f9e863868d822d0407b005809a2c095121e4866a073954612a95361bb814244180f62ad811e2ca87ba3e98fa21059c623858e1a3878e2274e8d663718c66336840e160a10a07f82020bf806652987163588552155855a15794fa01e861a1898c3e18a865a24a89260fc887227341434ae8faa1d0409b00581ce02693d60738016026851e2c881ce005809a54e81f6550a3c237c8cc63f082b6050867d0add2be3eb874244241f702681ce005953a0478b223eb84168f08df23168cc63f092be56c910a8baa10a104806607d82b614185b61c1a13e32c8d3a47f45b772a838e0e191fe34e8b05147c01e515409b026846d0a4c01e421409b026801610585b643f93ca12d851e54ca27a05d8e1621e9c8e0a4451f16d801602690fe2c0851e542412303d866a04887161558d628bf8c5e17fa109147d3ca2ad812212d8f962c787ba1059c627dd8e1674e9c8e32d8cda89081fe080851e52845b7026801616d90628a38ae116dcae27e18df1026c0160268a7a005809a07393ca110950a2769532307a202489409b026846d0b7c01e4dc409b00582de2b89c6602642df110802e1e391e10a4e242536409b2c78ab6372898a7ab92420b793a5005c292026801605b8cf50a4c1ce02680160a482fb007946d0a4c09a0058cfe007809a005937e026801600787860a494662ab8b2a0738416110940a19488768438ea20be8be90a4c01e3caa4b9026c016073809a648809a005a46207385b6307809a005957e2ca878605b911a2ab851211e829116dc09a00581ce648809a005a46255f8b0200b877a2ca816e2ad84aa0a4e10e42c409b00581ce0408292307809a55493ee38a92ce4b6a36d026c292005841602693de552811e2ab921a38a92c5026c102488802e16d93e6026924a0b38ef601f939211e8c4d026dffa026806606393ad16dc1021bb83be0588066063a51e02392950a4c016073873216d85e60a48fc676145e71cc80163ed9d8516dc7323bd9d850a4c29204083be05880a271c8e620e184aa0d842931059eb224c81fa0b384b23858e1e6239d3a3238291130cd522988011005c4a607385b600584c2179869a2d58d5521add0241445e7179886a3bba4b921acb1e2ad8b0200b8ae237c8e067278d9a3728bba1a583be24a862a334807d179cefa92e44c316d801637d849b3b6a4b9005c5b61e08416005849a1798bee1309c623858e2274e9c8e366a3ca2c0802e1a5862a9298b2205b9f0e3388e5a4799011179c7821059c6212a8e163119d3a723a3ca71c80ce0478a46336449b073849a2968b221e0816e8f0858b3818d9a74090b5126c1ce1268fba92e449b126847a2cc83bd126e4a6040886a38a88ce12640170738016320a1ba86f8b221e08ab68438b45005c1ce30985b600580333c6a4b9005c5e60478b221058ab671884aa28b8e1674e8cda005871225b80f9005c782723a3ca22c9bde311a10e1ec8e0e190896e04080fa72a8cb60338032162813e7708cfa00545e73cba4b916dc5e616d8c56355c16e4194c57073869a2d5c16e1e08a1757b8ae11a6c16e41c45b717981ce1e084161a68a1616d9c623859c8e711a3ca21e816e33845b77188e16723a38a16d4a175b58a16296c16e4454a171c8a38a37f8d828e080251a6c1ce1798c821e0841686e9ed23859c8e7118aa202d8b561a645e70738416296846e17993e24f68102488802e31583e645f45e71e084163558b1e36a8aae1c888ea8f28df2))) (q (q (ReplayFast.packedGroup 6 0x589ffe023936901ac0161a8810206e818e0808d521188416073806a01e81560498f3e004407b00586a204081ba06382021058462073806a4b680162fe89fa07e807a02e81f618e80aa68041f70058bfa118812a4fc40bb01686325ba80a6680407b0058bfa11894264fd812a503853215099f501ac01611881fa04092da13784a246881b601e400308080161188e021ec84164de8f1e3c8943e501878607e811e19a84a207d8b3627e8bfa04a9432507863a1558586016853216b84827c98d1e3498b2e3318d363439c6e7b18406180860615c9dc21b480ba24f806a20180d600041f74de84a2137946a0588ab6336808e74e81f650c4203005846249a925e494820227e8bfa04a925a8669255080d232137927205884aa019808e1cd9259063c1ba00584621a882021e183ca06393764de93620b388768e4897e23b936a4d9808e16382f9063c1ba00586a20f28786080846204092da0638d5209082ae02381561db82ba0be83030408d523c682ff023a4090bec2ce21d86527408d923658dc6780892a18985527c642bb04982b73bf80110abc0161188cbe1a58d923658d8237182ae0ad82ba7b991990aec2ce24d9e010adc01611886a2380942e8e0918d0abc0161188cbe1a58d9236086a238094028e09189090c78607e8ba65018ee21288652740941e3628cc634d9f0e1d1863650c808e196858e058861e2f59a01080c0161188aea49a92521e18ab219488767e383e644a418f30a84de05880660238996063820267c9381080c48e12f9b89063caea49c925e0639259073c7861ec81fa2ca84b204792e233686c22ab8cd674e94063668d72385a1221608bc229a943106ec01604092da1189caa78483861378162028922e2e18231069cb168d2407b06a98e9005c07a06e8d1606e807a4f481ce55180160808e2a44184b62ca81fe53e94a606995121e48121069c1ba01e80160808faa38a9106103953e529872603d81ce5518aae4f484b60478b2a10580ea48880fe47ea0420f988820699d4637582f22b98a2a0e74203005807a07381ba55193d22ca92ba9329d3a38584b2080914e7a0953d080c07a07381ba55193d22ca92ba9329d3a38580162ad84b22ca860e5db892a0c094f906ec1ce06e807a64881ce06e807a0be81ce06e807a080955601e81ce4fb8e2a4b381fa04092da48583e6378420307381ba01e8fc692e41bb129807a06ea18e06e8202090878605b801601e906e4468b2a2ab872207f90e212a8e0e18e90b1090c51e005420306e807a863807a00581ce453841605b906e406969644641bb06e82ea00541bb11b810201e922200b877a06e924a2ad807a3bda4764e49ffe4eb41bb073841608081b907dce165db41bb2988eb201f407b00781ba073807a0ab954200581f607f94fe09094e6016858652a8726155862e3a58d2647f8d0e7d14243073807a06e801651581f607f94fe090910a03d82ae5508ab28ba87be1e793d60478b22105887a52a91fe1c9855684483e63758dda3318d5a7238412584822a2d741f707381ba01e94560ab9542090910a4f592be07d8a125458cc628e8df273e42af06e81ce01e94563eb801610383b5090c1ba073807a51581ba073807a09095424f58b2238a92be11094aa5458fc247f8a3a3338d82844424301e81ce12781bb06e846d07fc562754809225a9bfe71082b9048c71604841bb01e85e606e8b1e073841607f93ce418a2ea7988176385887a7239fce4e741ff005807a17981fe10584aa09085924899e6205d802e3858a2a1a1839d090c1ba12a811e1e78b1e10591022ad9c621659f763858e220bc8a2a3119d3a7238c66336a2422d6a10a09094de019813e19880ce02c83a20ad85060ab41f701e81ce1b580161cb8a5213a802606d851216d81f506ec41638a844200b878e0bf93ce4e281ba45e42ff0bf8fe24ad45ff04097e5179c5e611b455b0078f15103cc1a1cca4a6156a196224840d179c0160ed851f3068732929855a86588921478562024896a6ff82b9147c09e103c01281088f6254a5110edc01630681ce144851e13a438b24a89420c09429048c0f62ad866a1ee812279542ff105820304796ad01ec1ce01e82fe08086990dfc01e425420300782fe01e801605b8b1e1e08416413820241a8aae1c8a14a41488823b1887a415864623f42ff0bf81ce01e8efa92e93ea776846e493807e1418bf246142ff12984420bf437b18e94310bfc2fe11b84161e0802e0058e2a2ad87122c7837a11e85067b48e0e385862a06d9c8e8f28c7e2368e8e2818a0e2518d310dece2a07385010bfc07a0bf84990d8c3b67ff42ff040a4a60738e2a130420330682fd06ec8822f8407b01e846d026c1c234c407b06e802601e837e005851207384ea0268b2210582020d8840e0e2837a0ab437f0bf801506ec1ce0408e2a1578a6235481ba0e3837e807455f38a851f298a4b901ec5060058c1a0268782073851e009855e01e816e050d11e42d81422ac888294e455f) (ReplayFast.packedGroup 6 0x8e391464b992ea0f98a25054c7860d8a38e0e181524c9a1224ce43872ac843e28e838628d8cf10d8c7863a381aa0d8815215243631c487860fd843e0e1935e4cd93220d89925130ca6211e807d0bcc4668824133000850a13281b6014851630681024888c160ef847a00b8786298a47613080de77188d201980a20bc855e04c93ee4e487364eb413328e813235195f24ec939504cc13604c81765c783e6461455f4e393ea1ce93a90bcc2f21e18386054854a15781aa0f997ae04d9925157d1da46e873648543871c4878662f85960e18cd628e8d9a541a11e52c454b52ba12254041533628d927278d8271895564859ee652d405301488a638a81b6054854a1578192074455f457920a804917d152c0522298e2a054854a1e181b606481d216c8be60ef855e459921246f8ab20f68069157c2ce1bb9182313916d054ce2a29881023548002054801223480a215745d32699a89157c1024b68397066882e08e415338a8a6205480020e588d23ab9239152c0523078231102e222217a08908cc466145405315780521cc81021f29c728b98c120e28e2a3548e7a0828232055877204980ee29b9bf62278b0508cc0a208c4053157810238a8052055812613040530408e2a2988d5236b80a202a808e38a8a620409c721f280ee01fa42e17880521eb85d2176840a1529c0684a87da2c19f3a1419fbd178c7321fa8aba0e74053028a2e617786c60148775177c4660649fbd174df9e6fc846648e45b73468c621be459b3018aa50b6c722210410719782da1c0810616642db0238d520b645b3144815e14245af1198509164c01e4de843e34045872428bae6c98239147c76273a44e3007845e10d937d134d72e2b5976512dd7ee6be44b3000a209129c4d20ab449f1c58c39123c002838439700083950d4c0022a243470d183510f8c0020f84483000804511dc50668e447300b8a4911bc0020c4446b0009d190e9c0020e943ab00083a90e6c0020e644670008471118c00211944430008469104c5ca7cb440f2ce89910edc00257743a33048851031c006031439f19e84750e3c002064438b2b09db9005c016885438710f8b4d09ec10a09e43030c6959d0bed6e6568417f076817d0b2dfbe37496a90afca5e01f42bb0f98b190adc11e10d92190abc002142426f0008515080c7aa6ffa2b6083820a869804e17887da1008549000c01e000801611882ae09b8202505801e005846200093fe09b86a250d82ae784944e1e489fa0af426f0058462000801e0ab9e12513826e9488cc109bc016118800200782ae784944e3308016118801e000937229981fa29e82ce1a8943610582b6505805a23b826e3228d2e16c93fd0adc016118801e0008a6629e93fe0058462000801e4dc82ae1289e1251388760b3855a76186e219982ca50a42af0058462000801e4dc94562ca84aa0ad86a250d87920ab90860ae81fe50a81224ff42bb000801e00584620ae944e4dc8b2a2998d9e46542af0ad82ae0008016118855a77642bf50a836e46542af000801e00584620ae944e0ab94550aec016118801e00086a250d9372047855a10588121cc9b0e34a80ce50593fe203a07d0adc01e005846200094564dc8a7a1a894360ad944e1c69c623868d828e091950adc016118801e00086a250d8792515937229e84aa2ca855a29ca4a60ad908613893fe048942a0ae941620a854223b864a6de8b8671f42bb1ea8b16163865a7ba42b70058462000855a92e42af0078a662ab93722caa4ca74e8e1612c838a1834203005a2760e39b0e3d941f718a8cbe1639ee906ec6524d8412b49481fa4d84003007812a005846205b800206e908a07f907e41d86a2292878637d81f6423a19a848907a362a35a72790963209e8507dc0161188c0e1ab82be3f541bb005846204a816e1e181ba42390767408d923609ee63f541bb005846204a816e1e18df6784909641d9d02063df86362412b007812902ecb2a02e412b00082ea04a413f7b9916904ac10200586a21e18002118a522947983e3548e0211e812604a813e2ac82b606e818e4dd8876194a3567e341bb9488ab25188876194a35e7e3418f00584621a88e022ca8e0e843830232f413f4de945a51a9406194a4cd04ac00260f81261db81161d88102354a52200586a211884161269caa033807a00c87867408d8a3639c9e311a07e04f8ce60159eea196809e00440bb1949d028438d922aa86ca3439ea901ecefe92e4003007800101ac876353400301a8016118800237d96261a8816e292807a4259e1227e8bfa423907e04a907a8668a3101ec016118900607e811e1058c9a3368cd674e8c523859e8642387322049b0e34a80ce81f907901ac016118800237d806a78486a21e1816e0f2908a401908e07e82ce41d8876194a39225f88da23b907e41e865a16387aa17785d284a99f901ac16e425908a1bb9005000c0161a8810206e818e0008202118878601a93624db8ab201e89fa2fe812a4daa19a4d9407b1379382)) (q (ReplayFast.packedGroup 6 0x41b8c12576a0ae0b8a14901ec16e014802e1c4803201e904a0fd912230495da0bd9ac60f58ff901ec03201ea01240f407b2ca80321e1a0122ad969a843902901be0124114053014a49600080321a6816e00c8786419906e21a8d8a727850a11e9ed1014c0020148c1290c85367d78ac22274053014a4a605b802e1c480324489116399843e36190ce2c5a43a43980860ec405300b8052063a4a605b802e1c480321e187ce18a806e396808642a864644b90c101bc7861c487ce18aa4a605b803281a865201b809229780b22c5909901bc00200c8315014c16e00c87867188e223668052436a12242a40531e187121f3816e00c9d02190909d00cc0ba0418032014801e4e0806e15a936901bc07a00c8052041801e4e084464b4806e4de80fa02e87861c893628488d92360a3627c1937e28a8bfa89d8edd03ec06e00c805203e80ba0008112007805200c810601b937a4e09c9a4db936615a936a8669361044c032014806e007867604193824de80ba1e1856a4da936218e8ab28d59f9102ec032014801e4dd878601b8032014801e4de872206e87ce3648d8204f936101bc1120418032014801e4e08bf62cd806e02e41130418032014801e4df9382110849a94881b64b4916a48c845a0f58c6d041cbb603540fb007937a4dba38e4b440d700c80520078eda1a4407b01e803201481021e1801e3b68d520bf936a4de93628488d923df9169034c646846407b007805200c849901bc7322529d8100cc032041809e90480d200c807a041806e1c880521e1801e035a5220448dde4fe80fa50992fa49782f60f687ce10b84a23628cae3318d360f084060a29eed044c1061c880520a88112090a2b1044c01e8e392f1035c07a014801e03592fa8049445035c032041806e01482ea1e1801e03593f25039422495863a3a840d71c887860078b4a1f38d8e6f79da24bb92f648784224c340d300c807a041806e2b48052040801e19882ea11884364b680d2726a2462a69b52678812a07ea399034c10200c92da0148436118801e16780fa01e806e04780d20448b6a01580d5044c06e2b48032014801e48781ce4c340d71ea890a1618c321f440d32b4a2462a68c226dd407b00c805204082ea4b6807a3cf80020408d52004812605580a20e59fbd01ec2ea137850101bc03201b8106027a41101bc032014801e380806e01e80d2501943e03683f68049e6e340946a507846272640d310b80321cc8106027805204087ca11882ea0348abe3d58c020448371034c4de01f407b00c806e041805204087ca1e1801e4c18ec24bb87324bd914a8488d8a7279c624c38abe9488f5630081b6487811206a95d61c2406f014801e01b80d201e940650f9e6e507407b01e80d679b8f0a92e40d73c0a4b9034c002040803201481321cc80d2056a20e36d40d31d8877219ca4b901bc002014801e380803204781021e180ce72a8f1e3c8940650f866a03580d204c941e191a0721df85323628d8e3648d367278d223439c6251aa52215a926a50c85567bb853a0dd899a15c883e24e8b2e00a806e8ed4133014801e501803204082ea198926a10d92da07381fa51a99d215a837900cc15201481023548182007930210b8f1a00c811e04c8dae014801e5008ad20f2a28a2da80da506805677387aa07d42a3007a38e4bd415306080320408d521c88ad201487ca1e1801e22981520d883ca19b872e7179c128c482a21f38d9236082e636b42a30a8a5350d8c01e01481522b488a61e182421a59d020a89ebe6c742430078d8e3649bde3609da28d941332b4801e110813230b88a60549b61060c1023548182037805200782423c68011090c01e1e1805200c800206080ce2b480ea0f2815222982420d8a52200784363829a5d0d8cad230a815a2ac851e28a8f05090cc2e10d9b61060c24200080322b48052040801e0608c2e1a8836218a8cbe02381620558bd61db861d0d8c0322b483ca0148c2e2cd801e05488a6948872204087861f38d923608d0e0e18a2a0d8838a04d969202b98010e2d7fa1a085426cf43872b68ade1b2857a7af43631ea8bae4b6890e06698450b9ddca39c42a318a8cbe8de808e163861e7028d5d090c0322b4805230a81830008ad200788a6602815306094ee500413310b89e500cc132014801e00ca52249a81024b6824104cc13200c8b360b941130408d52184a40902ecabe1cc8b12716868d00cc0521e1801e00c945a51a8b2a2ad84aa843940500cc132014878600780321cc81020448692003852284b80ed00cc7322c08a7200ca4ba3c28f2e3bf871212a80b904cc0520078442054813204080523098c2e3ad8b6292e810279385fe049815602882a21774153007859210f842e1cc930a3ca9d8504cc13251694063a388a621f9b6104cc73259d81021f281126be838a1a381c22ae995a83783ae6b640530148e821298053014810a0408e2a3548a6236b823204c8e2a01482f213081b60418a621e1802e2a6807e0ef8506054855e) (ReplayFast.packedGroup 6 0x5b240bb014806e00c816e0099042397807a43180862c8843e02e910e42b80d23628cc68049d0e44784a206b901502ecd861c790ad009c08610f816e01b807a00c80ba038805203a80021cb8e9200c87861459e22703802630282ae1d69a4211e84ea28a856205d8141038c002229802627d83e66bb40bb000805200c90c61cb80ea3a490ae70380d26908d8e28a9e95021c03205b806e41a807a4158086414813e37a40874149ee6009406f014803201ba4c61118c06041808605b906e411901a87f95da71681c68ff8ff5021c06e02e80529318c062a9816e87c8a2a0548f3e02140bb01b8c06014a4c611181061ca807a00c816e4158e3687f95da0219c5a22f906607188e66c89aea0eb997101bc03201b957e01b807a02e82f2038413f36680d1038c0321e1816e415907241990222c788e611695ee2d6406f05b80e200c80522c0806d038c16e01e82f202e8032038813e804911504fc43e00ca0124338d861c790b5038c03240b903e28b904902ecb0201440870a5a1f101ec16e021805201e872200c878641b905202e9066198813e408845a28f82da2ac83da41c9fca8058c0a18e88da1b9905902ec03201490521cb87221e19d0221d86523648d823439bc203aa362408408705b805201e8ad262a87a200c878602190b202e813e411806e30281ae0f682f6406847e06740bb42c872e1e8911202e88761948d922bb8d823439bc203a83da411408701e808639d80320148ad262a813e063872e1e8a062060904a30281ae3ff819e03886be1028df9067cad22a787de1fa86be06d88a22208ea5060c0322c8843e1cb87221e8878671884aa385817680e9c8e28a863a2d69cd240c88da03881a5021c07a0148b2210f8ad262a80321e181820638e761cb87222b487a240f9bea8189d021948ec63648d9628a8d0e371a4e6734852e0388572021855640c418f39d9029060c00203a922203f89f62298b161224087163865a069808678b861d01ec05200c807a060818e58a816e014818201e803206398aa06b83de302911a405843e2c8826e41087663fc418f302a4c687ca1fe30c8545060c07a00c818258a8032916816e00c87864a1910d060c0529318c06111a1fe716805236e889d054c11e11e80321e1843e35e9cfa9288e063669d0210c902901ec03201e82f25b5807a0bc803258a805201e82f200c816e04fa012410413f1cb80021aa80ea0668e9104cc25a696407b00c81325b5813205b803201e906904cc13205b80321e1911641c9122162a38904cc16e00c878604c906e285906504cc132014846636e803280487a20d08e3207c83b904cdd260144107133859902ed11274090b1026ca3a04c406b1cc8069014c02e014809a05b871200c810a41b80ba40880da2939fae6f78dda041a36241a410704282f102ec03202e810641c40bb00c810a41b87127d6902200080ba41a8a3a142847a04ccd4604d817502ec032042906e1c49f5a12c9021026c16e014810a02e809a00b871200c813e04ca38e411413300c871204f83f6818813104fd0420fd911902ec16e014a50201480ba041cc0a09b40bb0268052000802e00c850a11e80ba44691227a18e1a36086be7b990b102ec032000850a13a847a1c4878610f8b2202e911e28e8ab23b186be22090b502ec0321e19c624898e2236690ae84881fe437409b05b805200b80ba30680320418f56255a1f230c809a0428e69041c032041810a01b41071c483f60f8a20901bc06e44840bb12c805300b810602e805205b8032408a38e41a405301480ba1118c06044c9727b7a1fd02ec106014802e05b811200c90661e1906e02e906a28e8ab2384410705b8052041802e1c48032054903e0fd91122ffa38e443897204fa1fd054c10601481520608bfe00b803206380da2ffa26e8e382f640582ce26b418f0f88515060c02e00c86b6060911a41180da3c38ff5060c71200c87860fd9cfa3818d9a2f441530148106301897287f805204fc4467b74107014802e041816e02e803244381122ac803244481335dc83e61af410705b8002014810604acbfe1454107041805204a8032446800210d82ae133901a0b381320f98ff504cc4766be412b00b871204a8b2210f871200c8c7e37f86be27d8d82772412b10f8d862c880324318b260678df24378cc68f18fc240541132ff826d041c05202ecc0609b406b0e88279014c16e01a805200c907200c802e1e1906a2ab90664149d0221d86523628d9234d9c9e34389123cc905a415865a3f488a60b89a8101ac05200b806a05b803202e81068e39049041c0ba00c81068e3903d041c0ba2ab8b2a00c878604184aa84341078e3902903ec512057846502ec03201e911d01ac16e014803202e911e445803242d8ab200c878601a83e63fe40bb014802e1c480321e1807a2ca8002142847a7188e1a36080ba42a9ee63fb40bb2aba10e8e08fd901ecb2a00c87864438ab612aa10e42b405305b807a014802e1c48032419902241c9f5a)))) (q (q (q (ReplayFast.packedGroup 6 0x7f8e2a042a2f220088367009a4211e89a20378b161eba37e041d63a00b80020148f4e0928105037da4200b800203780521e4810611797ce2a1892d041c02e4f4810655194a604894f9083c00a13a820e91d823a267a1b5092c45e28e961e598957a05f95cd06cc45e0e2410f1f581c1025c1920258516142800700185067ef96aa23189f2005cb3e08540070028c1a141810a02b824a001867a03f8dae0058cca08588ca8ec40170288c1a141841227789ea705984607483c627881b207a81ee71081c28c4986661d976a18887d61fa8fde043856e17d80160c288864c4424b00280122c5803e33289ea218890108cc16e089c31a068420b007907907dccbe4ff942a18f944906ec01e85e41af1cc8b0d010ceaa06b81ba0d683566ee81f6010979107ddbba5ee97c20d59f9e5e341971b786f62c2415f00793fd025c10a1194043089968d00ec3e2025804200e81f6000846615d815e0c48da22888b9e1e983820c398d20d684ad025c04200e9c1a1fc857611b4043000803a45c81f648b403b07d809648b809607d800260c84ae876832a0c998d20c38382018846600e80422db840256495ba08a9599025c0fa02581f614184662e58b6e065824a0829ca63b582765ea420b0659bfe729955e08c8209092dbfe565959a0ce820b1dd804e91984ca0824197729824a0a0826606596f10a0da2e0c89a49092c24a58042770c98e8908cd5964809559025dca607d8c4a37b85ba025972a0cf96a507dc002247815e2dc8b9a2e4814607d88c6840a2fa6ff8dd22468cde5789bf655d41f724782322e4815e7f981462dc800207d8146221815e00081ba3b7838108cc0027e741f76ee836906ece3a3b441af0be971261e418706e8a4104bc75e80d409f00792fe00c902501bc146895806e064810a22982d901bc12e0278146895810a7e788a601b9c165ac409f04b809e05180527e7866e1e98d1a56b9fbe2d98b768df85ca090412f051a256027805204b872e5a28cc904be26e38a809e05180521cb968a5aa96321e9803e14f806206b803e1cb821604b87e6061839d06be3a625d8215027c01e4bf809e0518129048cb2a048409f01184364b74017066848d003e4ba002c09e05b801600287a6148a4e628a809e1e180320ec860a00381ae3998e5a90f8e3d068c452011409f005800a1e983b21828eea10d86a2011400f00281ae04280b6149809e14a9f167548a62002810a09d400b00581f662a800a1fd87e2248a0d23ea8f5a11788f201684665cf400b003800a068803205ba229068c01607d81a262aa0d1068c016027852214a87f61f881a21e88379068c03211787f61f8892208c81a2000816e0a08e4108cc032117878206b87225aa800205b8e4238c8ab20f6a02106bc1f63e78032914401706b801600783ad06bc01615640cb2b59aa5005c2320148faa11781f63e780ca00b87fa1f88a92003801600080ee3b381a276880da71b97a61a78dfe0998b51005c01608c80523ea845e07d8f9e03287fa1f88a921fd9b763028f9a2459e1d005c2320148faa11781f63e7802e1c680ca1f8804606b85ee033819a005423307d801e08c8f9e0148f2508cc01e08c8f6a0e582330e4809e1fd800e149800a1f8866604282310e4c032156421b0e482190e5c05235d43770dd84fa13f9af10ddda6213d9a4908cc91a834823107dc1f683483761fd87e2246800e002823386c839507dc3b20dd809e1fd800e1fb865a2978cd207d898e08c87aa18242330ec809e1968cd20dd87f61fb800e29781f62638c0608c43b3007855a0ebc032589437700785260279d523cf8a620dd914e3cb437700785260279d5238b8f3e298865e14a83ae3958f16131810a0dd8faa03d8b1e0468f110ebc01e149809e7548f3e298914e58943a31c7a0650e6c26261f43971f8823a48b80020684393369a3aa5c5438b01480450e1c4462b1437b8f385d619589150d2c34a109999e08f9aa90ddcab63eb437362383fd0dbc78289c42f30bc82fd0d8c25608a99d66788ad666d434b10982220959a150d1c01e5054343422816e512431f4bf842e4dc43170c59a826a489aa6a543170c589be26c9aa10c5c5d26a142ff6e689ba2719bad0bcc9b62729ba50bac032011412f6ff803e705812e901963210042e76c982010b6c06e611a1a65ac42a35249cd508dc23668e428b700839109ec7a2209426f83f826e45e91ae4709c623868d0e3cc426f0f9a38277b8de62ca8d124e78f324e242431e8a4e507dc0921ed41f3046a345073dc2a73f830906ed7de0d1834a0c7979506bc0523eb41a70c29c2a2878b09067c9be697418f0b09c120cd41831e780da293a4f5054c3aa0308399050c13e1424027009870d04fc4161204107014910503ac42e01140e31e4836d02ec45a011408701491f501ee38e456406f4c791624d6887e4c8402701b8032009816e446807a43287862ac8ff642c83e622086467e3402701e816e021802602e80e200ca05e06340e300c8e76) (ReplayFast.packedGroup 6 0x33297860af9c56706a1a60a69b6622b994e072828d098c1d201b96a908dc1d201b98ba69880062f381e208d406f074a16e6d6800601b86626d38192700826e6d0805e15b801228c80b692982610c9c1d26db42cf07481fa0b399828ad9a610c8c1d234642c733b8e0a49982c646642b307482b10c7c1d25aa431b0748239090c24203b43171079bda81a42f30bc914a0f993050c4ccea007803251584aa0b7423f70696a9067d98a08f9a59043c10e271819d043db4a2709a59012da626d689b66d9403b00e83120d8804a043431369982560889a110c3daf207b9b590c1c9be2729a61087c21e28043032f5a18a657420f193820d0bfc26202d8a310beccca82d96a90b9c02a01d424700c886508cc03237d4227007822506ec2320b981b908cc01e465410b0428232095824663242f30f483d60f6919d0b9c032465418706197dd0b0dcf22c4425f0b08616094825e56542db23288ba33242d327ba1010b0c616559824655640c30ac815203082c20a242af0ab88c220c891a2d985c10acc3aa0cd82890abcb82173891d0aac4d25d742a327b96a90a5c0324bf428b001809d002cac61da8c02258865e7c5873e2f780090a0c01e864415b001815909dc1da15341070a282d1032c27e235402f286802d002c00a04140c719e80c5000c002032426f700a0ca1764267007845e1149309098c01e50140bb0c680b9092c24a56595b609595a9092c24a091826258b424b599824e58742336a1826261a422f5d482565c0422751382162a841ff114843607f4213084a37d087c2aa02c421700c944d084c7a60e0420f19293fd082c03205b820907dc01e07d407f259807d07fc01e4b441f3112a395077c01e4dc843e51441bf00181bd074c00611841c30c582f227082fd035c01e035831e01141571ea9c02066838e04ba26101bc662070806e01780b101bc662070806e055a0ca7008a81070e0ca19881c24b5a16e34f41c3198808e022819a85b87d61f682b106fc01e00c945106cc20a05b8345069d45200ca18d065c0060078342035813d063c006062ca7a05b814700781420019089050c03204fc00629e41238c68011006c01a048822208795a9048d61e08b9595044c2565d6410f6bc8ad66d6403b00e810e08f9a662ec9a39043d99a65f8ad6663410b6d398b20939a59002c00a0d34107002a07503ec00a0c140e70028295033c00a03940cb0028519026c00a2c54087002835d01fc00a3e2407b002992901bc00a799406b0028351014c00a793404f0029cbd00bc00a1ff40130028011009c3ee7184007026802e0018026014879201391f219a806a38aa26e0508fea47f813e11e87be04680f62ada25645e80867a18b2a1c68e163868e223598d62319858215481f217e91ce17c865a09b406b0028026001809a0149136032806a013806e11e84ba01f8fe901bc02e021807a00091f283f88a646b91360b380ce76b91fe2ff980901ac00a0138c1201a806e0898b3604440cf03391ae47c91360b3802e1e48086229807a83f8ab276b80023c191fe28a8bfe93a86da837a535032c052009809a001804e47c91360b391ae032863e47387c203e91fe2ff917a0b9a29103ec0060138105014c052026c00a009800601386a201ba412026822608c8e7e852409b89b88e20268fea45e913610a91f5026e26e026816e3f2409b823847a2388bfe85284520bd816e3fb8ff20b383da0dc402716b800a03e804e00180260efa412026810701491f21bb917903ec0061198aca142409b01491fd013c04e0428006026850a0aba2aa10581b20baa155026c04e042802e001847a11985168828c0a021805247e809a47f404f002810a904804d032d1ae470864a47c404f0018025012c222681403b6a480ca69240170a98211001c03a145850a001819a1f6882e208804a03e80167068106013810e663823e697410f043823e63f81de11d410f65f81de638404f692804e6a4410704181d62a181da0959b19041c10665a81ee64d4107095822a6394017005823903ec0ae32180fa07b81d65b1825a65a40fb03781de63f990e09a96c1037da92697826a5c140970028c9d013c1de643404b00180430438199001c03a14280060108cca5aa803e08587da1f9804a22781d1012c29a06f4043001804252481c20a881d1010c03a1458b76010818e01b404300e85162dda256001848e1fa8a96240403b001838e03e8506119804a2e4809600e87aa2dc81460628302013890e00080421fa81c2074889a1cc81a6103404300280420c28b1617080be221409706588a60f1404f8ad958a828404b0e3800600e846603e8506012804e6c9a186080404f0a68d31012c466051818a03e85060e38365001c09600082ae145800606687d6070809600082ae1458c0a001819a20887d61f6882e08381fe38a810a8bc880220d9c02690847a26895ca037823a2a39bfe085804a1eb804e0418775037c00a02580020ab8516302800606688221f587da20b820e02895ca)) (q (ReplayFast.packedGroup 6 0x22083e6081863a19180be3f38371056c376021404302180420dd8141010c006056800207781be1e78b22031872606e88827728dda7238b5a23683e61d294362ac8ec628a81ce75d9a421d887a2703804259b41cf001800206f81ba021815a03180fe00a82f2050888228f850d057c0061384143001801e085408700780869488191021c00206f814223a8272021815a0b38141021c00206f843a056406f9298011000c006007a522064815a01b80022fd82162ac80c61c98086050887606e824622983e60b59dca0c08dd63798dea32b8d123718d9a0ae83ce2b382f61b380be03f86b21a883720e8849e50d400300180862cd815a031800223887a611a830e03f81ce057841a0bd8365057c00605082160bd88766b84003057801e00180862b4830e2cd815a1f180c60508876076835607f8002064820207e9a0d0d5c0060d59b960cfc03220a430f2cd833e225415f0018086056801e085814276281921d3a36d021c032001815a0d68bfa0218356007882a10d830d02fc00602f415b00180320b740c700780c5049c0520498159031c00605780c62d1415f001815d06ec01e06e4377113802906ec00606e42c316785320d5830d064c00600c9261031c00603141870c79c1a00840ef06481d1039dcf20c7402b1cc8c022af87c60a283863d589562539ee22c280e62c2802a0e782c203b81850dcc00600c8345099c0060994333001a37a193865229541f700181f50afc00602d41f300181f1013c04e8fd426b169826a09682fd074c0ca05241731f68331052c1d205281720af414b05285bd074c17e0529aa9043c1d2043423f074823d067c1d206740c307480c1097c1d2097424b07482490b6c1d20b642a307482a1006c1d2006403b0748039042c1d2042436b07485b5037c1d2037434b07483490b2c1d20b241cf07481cd0d9c1d20ff436307484b5086c1d2086435f07486f9021c1d2021435b0749c99061c1d20614357074a0f10d4c1d255a434f07495ad0d0c1d267f433f0749f5d0cec1d25ce433707499490cbc1d262d432b07499410c9c1d25cc430f0749b450c1c1d267342ff0749a550bec1d26ce42ef0748bad0b9c1d22e842c70748ba90afc1d263042af07498950a9c1d2590429f074965d0a6c1d259c42970749b490a3c1d269742870749aed09fc1d263f4277074985d09bc1d269642630749925093c1d2672424307499d108ec1d267542370749a3908bc1d25d042230749b55076c1d26d841d70749af9072c1d26dd417f0749a69012c2520124173093801504cc172074817e04c973505fc26a08b41730059a860949751052c2560e640c700c93fd02fc01e00c9429027c1d200883222d98b7602783b67ef801a170809a0ed80be03183a5051c58e8d4409f074809e051814a065414707483227ef81d233281d2268828a2438b762d985ca56b801a05182ad052c90a332412b0749fbd027c1d204a81d22cd9fbe332801a0c88b7602781d217287c6170814705182420cd414707480c602f832d03fc01e0a540cb07485a1025c076025856e6a78222683409769f822267d40776a38222680406f00c8a6612882dd012c25a005404307480a25aa402f0748985008c1d233240170748022698801600182c5008c1d200b802201096aa6d99a6226e80ae6d34043074802e62e80226d99a620109786005804a6d681e601b9b4e17d91d28e791b2471864604f406f07480ae5aa404b01280160018a7d012c1d200b98ba69881ca865994d00bc1d2698802e65381d6074802201281d201097860089b6685a8c723249a620a183760bb402f0749a62005802e08e829a6cb806e01d800613c919901dc1d2008804b85b804901bc1d2698801621b830d00bc1d2698a16e6d6817e074802285b804a6d681d200580ae6d391b2700856e6d040230748022595994d008c1d2008a16e0be402b206802d008c1d26d6802208e80ae0749a6201097860058029008c1d269880425e19b5a005802202b802b6d38276272806e04f40230749a6201097860a78c76310827e00880165cf802a032807617a814a6cb82a62658bd66db404302a81d201080066d39a62005818a26e83066d99b5a213881e22740430749b4e05183066d69a6226e9b666d083260018016599966a18481f602380422bf8af61c2837603f820e025a37a505404301082fd051c016063406f05c8145010c1d2005856e2299b59005c1d2005806e02b80425aa406f07481da280806e85b96a901bc1da280806e074a16e08d41db595801505fc1ee6bc4017074806e268994e05f9b427649b5a69881da280826202897863259c0213c8cca0059b2d098c1d205f9b4270096a9076c1d202b9c0e5aa417f074994e09881d26d69a6205f978602880aa087823905fc1d2076880a21189a2008827e0a78c9605f8c7631e84ee3108d7e222856e6d380ae5cf80b60b94263074806e85b8cca72996a9075c1d66bc42377298cc901bc1d201b98ba1989b4e2688236098805e0289a62) (ReplayFast.packedGroup 6 0x88576043807606380ce01082be031805206c86460a44023006802200f803a02b8155008c04a00e801a00d802230c885e0bb80ae04b404b00e805e901801a00e80360b1828a114802d006c03a006805e374801a243819a027401b00e8062729a0ca00d834e0069bbe2d9832100ec056012a16e06e803a031887e220818e0338041015e0ca012c25e0d4831e04a80368288b660da403b037804a044833900dc7aa015803601a803a0c6862a08780b2016818d00ec7aa00d80c22de9ca6015806a01d818e033803901ae16e02340370238b8e2e087aa00d821a84080ce010a16e01a4037023882e2e38b821e987aa20e80561d69ca600d80a60338042031862a85b80960d840a718a818e7b0861e1e2408f1ea875e1d58752023831e052803e2de82120ac408f2e080c901dc0c60cc864a0b0405b1e2808e08b81b1015c05a01580a60c787a61ea805a02980761d880aa20e80f209a966e06c40f304e8015029c05a0158b82832835d01dc05a01d8b8208882526a34077016805604c405b1ea805a03c80a6043805a03c80a61ea8b8201d40a71d880a659b40f31ea805a03c80ae01dc2227298075043c15a04340f3016801e2e080c61ea9ca6008804600a82be01080ce06381ba85b80f1056dca605682560d0405b05c87aa1e9801e0c7883a05e805a063818600581f2067c032054418723b804505ed6fe5d382560c9405b03380421e9801e1ea805a0af823105cc7aa2e08b8e5d5821a0d782d284080ce0aa8041056c19e0d0415300781e9042cc5a7278bc22ef892a1b486c205388de35b40ef0078159033cc0e0338a7203b40cf30382e60748b8a2c140a302d82b900fc0220c7803e02b80a205e8a020048186929a22d028c31e00880ae06380a205c81c1028c31e008803e02b810a0289ca603381ce0528afa0548011073c31e00880ae7298a820c78022729824a07b81ce1eaa2c9033e12a17181f605180ce6fe41ef080814907ac16e00a41cf0738149079c2be01041e3117829505fc01e082417b00881730b6823d043c01609b822a7298241030dca60d2402f078810e005802e85b9c0202b80c608e822a115817d00bc10e07881ba008803e018866200b80120308afa88b818500bc02200b817a280410f0638172078801602b810d05cc1e205ca16e06141e306e80a2078a0ca06380ae031841207988162279c2e215885a627862207d41e70b88239078c9ea07981e206e41e783282760a381ba07a8235078c9ea07889ea832832e07b82ad078c1ba07881e60a1423b09b828e15b82fd048c8d2048422f19280c507ec01e083417f0c1824215b823a85b89ea00840db0638002036835a0af8029036c15a00082be00a80da36480c63609ee606e40db0af878206380c6848820e258a3c67d3828208ba41e05f80da07e84360934007001831103fc00603f42df001848506cc00606c428300182810b3c0060b742930018291035c00603541df00181dd0b0c0060d142bb001837d0a5c00633d42670018849096c0062194247001882908cc0061a9422f0018491089c00646542170019415083c00641f420b0019429081c00650d42030018c2d07fc0064bf41db0018c25073c00630a41bf0019231069c006421418b001908105fc00641341430019095038c00613940db00184d9034c006515406b0aa83620948db100ec03a010405b001833d00ac006011829201a902600a817e03180d2420805a0628bfa050837d016c7a61cb80c60e88d92191805a1258041016c05a00a40d30369e6d01ac06a03481b901ac0062c080460a480c619181a6062806a05f40d303886a20348159038c006031804222080460a4864611c86a6038907e0699e6e0628136197829676482f9069c00611c86963648d0e1c480c61a981ba21f857d034c006010829201180c647580d105fc0c6001815a0a48046191871e23f405b01681b902dc006859405b0018bf602d92ca0018046303818a05f8bf60c4805905fc006083405b0018046303805a062414380481270018df60b7405b2ad80c621f88ee016a24e8bd40b700380b62fd8125039c00600c945502dc02a011c006082941500ac0060a2802a10b82de001828a00a842e08c402b001802a167828a011803205b80e60df80c602d8142010a12e29b9f2e0b941430e88d923608aae27481b9039c28a111859e031871e0e88d9236080b63b788e228a9f0601040b70b08471011c00600a8046000908602d804223894360b080c500ac0060a2815a11680e6050804600a804202d80020a4414300180e60a2815a116879a00c816e050909600a804205f83a2031417f0018a3e3639c8e80f904d050c45a1e68b1e03186460e8822236380ae723822e05f825a2d640e70a2815a11680e6050415b00181a5050c00606280460ba816e0df8cf6031871e0c540e7001818a111826606e80c6083887e08881da02b9c5a0fe80e5021cb1e03d9f122ad8ca5010c006089400300781ba021800203181be01087820568142))) (q (q (ReplayFast.packedGroup 5 0x82816600a40571a8800600086aa749804208080fa00ac2be0a44007001829200a86a2076896e079400700780d2063805a03580061a88b0203b81de0108a2e05d816a0114023007804a08180020088b0201082be0158291008c01e00081fe01480420af8292016a522008405300080ce01f80ba03b404b0078032012872e05b8189012c03205b8472006805a00c81521e8800203b843e041804a020805e02c812a0c7866209e8051012c2ca00b81d1000c002007819201240630c782a2735405b007800206f8126015c1020228121014c01a8f4404b000828100fc01a057403b006949100dc566260402b00781a207f402300c80ea03f400f7238ae1000c01e000802200d8042036804a2ac80021e1803200a800e0ae403700d804a00080321e1802a0dd82ba2ad800f7ff80c5000c04a00d802a007829200080d212f803e3868d8206e805201080ce0038039014dee6031400301280020a4404b0468036007816e00a84ba01c80f60538c6a389803e01480d100fc9422f14037008818d00ac0c600a803e00d8022007804a069813e014c376079404b00a803e00d8022002c01e063816e07e80da002804100fc03600780a100dc01e00080e500ac02a00d403b03b80ba03f402b00a8ab600c82b60b3402b00e82921c7801a12f8ab60a4801e2ed8272038802206580ee0db802a18a858e25681e2071832a06a81b900ecbb609c80e20088196007816e00e87261c5804208180ce2c080ee02e81fd00ec01e131811a00f8216195858e00e80ee117829e021403f1e684c604687ba197803a03b8b1e0428df27f3403b03381e500dc17e02f816e07e4023008801e00d80e63728e16723801e039801a2b880ed00dc002008c03a05b803a00889a209c801e099825a0af804200d8bf629d403726880360fc80ee09c801e0968266089803a031807621f89d636f8dc232b8d226f79c8e75e804200f8b0206d81fe11680160cda2de735403f031801e0858206091a21204d85a900dc03a26882720af804205b801e089826609681b6007801a03b803607f845a0f5826100de4a6026803500ec27200681ba0b581aa07881b609f403709f813a5b0402300882ba0a48dca3888d9a1e19d02031402309c80e2268801e04680f612e802200d8dca3888c6605b814e019807205f858e196861e03181468c58f862278226096887e657403700780b5008c01e02d84ba268827224c816e00681da0fc9b8a6e18f866c5401b00e80ae00e801a) (ReplayFast.packedGroup 4 0x6e887e15e8d06342a21a6f79c8e03481822af828a929801201780b200381ae28a9cfa016400f85b831e00e8061002c01e00680ee001879200c816e0028142008818e740800e363402305b8032007801601180027d4866208380b218e803e009400b00680ee00c801e00580460018022063800a0dd866218e804202c95f204d802700b8221008c01a03b80061e49d023639c8e009a3c1005c59e067801a03b8006000801e00582920af804200880d201f818e1a280272c88059008c29204680061c5801a03b879219a801e2c7868a0638b1e2ed87be0b79c927c48e161558d6608285821978085005c01a03b80020078102058805a13580260344007007804a0818022006800600a818e005805600781fe11180ee36e806a8ef845a1e780020169c120478b220bd83ea2df847a561406b1e7800228a807a0168b7e04788b5015c02a00781fe03b845a01082020f681d5005c01e07f80ee11683f2005805601082028138a3e072405700781fe03b845a0fc80168b182160638abe016801e07f845a111800204782f62c899620c28df20a98cc61e59bd2082847a7cd402b001801e1a8805a0778056085802a2af895d00ac18e03b811e000801e01082020a68796)) (q (ReplayFast.packedGroup 3 0x38042000800a0248082022801a03b80061e4801e05b820e8488d8e6f7818201b8289003c0020028092022806600680ee001879200782be0a4820e8488d8a3638d366f79c8e32a9c25002c00600680ee1e48002007800a0038102058966e01681de11e84d604580d2718922638580423119d3a7239caa3368d6a8f2400f007800a00580460a482be010800e063805219880b20a2805e01b400f00282920af80420078016011801a03b8002268800e082858e19680367a2a39e18680ba07689761bf804e0a2400f155863e268800a0a482be010801e0058046001871600680ee) (ReplayFast.packedGroup 1 0x3180061c5801a03b8002007800a0198082024800e0108012082806e0a28182352805235087460638d361ae4013))))) (ReplayFast.packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z531:=zu 10 0 [14,26,42] (by decide)
  have Z532:=zu 10 0 [2,26,42] (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2278:=zu 43 1 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3009:=zu 58 0 [59,42,26] (by decide)
  have Z3018:=zu 58 0 [62,42,26] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  intro h14 h16 h22 h27 h64 h68 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u4 := (R u68 (m.sepC 3 (by decide)) 68)
  have u67 := (R u76 (R u72 (R u68 (zu 3 1 [2,7,11] (by decide)) 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 (zu 3 1 [1,7,11] (by decide)) 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 (zu 3 1 [7,11,19] (by decide)) 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 (zu 3 1 [7,11,35] (by decide)) 68) 72) 76)
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27092 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1477,(R (zp true [31,35,55] [] 0 0 (by decide)) u100 100),Z1477,Z1477⟩,⟨Z2522,(zp false [9,39,51] [] 0 0 (by decide)),Z2522,Z2522⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R Z1647 u64 64),(zp true [38,59,61] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2771,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2771,Z2771⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u22 Z1051 22),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2017,(zp false [20,51] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2889 u88 88),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩,(zb 61 3 (by decide))⟩,⟨⟨Z1279,(zp true [25,31,55] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3099,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3099,Z3099⟩,(zp true [31,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.1,(zp true [14,25,59] [] 0 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u14 Z1531 14),(zp true [31,41,61] [] 0 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk49.2.1.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z724,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z724,Z724⟩,⟨(R (R Z1779 u66 66) u100 100),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R (R Z1779 u66 66) u100 100),(R (R Z1779 u66 66) u100 100)⟩,⟨Z2807,(zp false [18,29,30] [] 0 0 (by decide)),Z2807,Z2807⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u22 Z1105 22),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2057,(zp false [24,29] [40] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2960,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z2960,Z2960⟩,(zp true [14,37] [32] 0 1 (by decide))⟩,⟨⟨Z1317,(zp true [25,41,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩,(R (zp true [35,55] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R u72 Z329 72),(zp true [14,31,41] [] 0 0 (by decide)),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1574,(R (zp true [35,38,41] [] 0 0 (by decide)) u100 100),Z1574,Z1574⟩,⟨Z2648,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩,(zb 21 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u93 93),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1890,(zp false [9,17] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2832,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2832,Z2832⟩,(zb 44 5 (by decide))⟩,⟨⟨Z1155,(R (zp true [22,35,59] [] 0 0 (by decide)) u100 100),Z1155,Z1155⟩,⟨Z2175,(zp false [39,53] [40] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2989,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2989,Z2989⟩,(R (R (zp true [19,47] [32] 0 0 (by decide)) u84 84) u112 112)⟩,⟨⟨Z1343,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1343,Z1343⟩,⟨bk45.2.2.1.1.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3198,(zp false [30,53,57] [] 0 0 (by decide)),Z3198,Z3198⟩,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.2.2.2.1.2,(zp true [14,37,55] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u27 Z1591 27),(zp true [37,38,55] [] 0 0 (by decide)),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 27 3 (by decide))⟩,⟨⟨(R (R (R (R Z986 u67 67) u81 81) u84 84) u91 91),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),(R (R (R (R Z986 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z986 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z1979,(zp false [18,20] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2853,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2853,Z2853⟩,(zb 55 1 (by decide))⟩,⟨⟨(R Z1199 u88 88),(zp true [22,55,59] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(zp true [25,31] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1381 27),(R (zp true [28,41,61] [] 0 0 (by decide)) u93 93),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,20,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),(zp true [59,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(zp true [14,22,55] [] 0 0 (by decide)),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1490,(zp true [31,37,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(zp true [14,55,61] [] 0 0 (by decide)),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2781,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2781,Z2781⟩,(zb 35 3 (by decide))⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z2041,(R (R (zp false [23,27] [40] 0 0 (by decide)) u88 88) u92 92),Z2041,Z2041⟩,⟨bk49.2.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(m.conC 6 (by decide))⟩,⟨⟨(R (R Z1305 u81 81) u93 93),(R (zp true [25,35,38] [] 0 0 (by decide)) u100 100),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3103 u92 92),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.2.1.1.1,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u93 93) u100 100),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨Z764,(R (zp true [19,25,38] [] 0 0 (by decide)) u84 84),Z764,Z764⟩,⟨Z1784,(zp true [55,61,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2817,(zp false [18,29,54] [] 0 0 (by decide)),Z2817,Z2817⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u22 Z1109 22),(R (zp true [22,31,35] [] 0 0 (by decide)) u100 100),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2066,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2066,Z2066⟩,⟨Z2970,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),Z2970,Z2970⟩,(R (zp true [14,47] [32] 0 0 (by decide)) u112 112)⟩,⟨⟨Z1321,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1321,Z1321⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3180 u64 64),(zp false [29,39,57] [] 0 0 (by decide)),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(zp true [37,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [14,31,61] [] 0 0 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1578 27),(R (zp true [35,41,55] [] 0 0 (by decide)) u100 100),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2665,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2665,Z2665⟩,(zb 23 0 (by decide))⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u84 84) u86 86),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R (R (R (R Z930 u66 66) u81 81) u84 84) u86 86),(R (R (R (R Z930 u66 66) u81 81) u84 84) u86 86)⟩,⟨bk109.1.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2836,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2836,Z2836⟩,(zb 47 2 (by decide))⟩,⟨⟨Z1170,(zp true [22,38,59] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z2180,(zp false [5,9,51] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z2993,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2993,Z2993⟩,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1353,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u100 100),Z1353,Z1353⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3202,(zp false [33,39,53] [] 0 0 (by decide)),Z3202,Z3202⟩,(zp true [41,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u14 Z466 14),(zp true [14,38,41] [] 0 0 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1608,(zp true [37,41,61] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 28 3 (by decide))⟩,⟨⟨Z993,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1990,(zp false [18,51] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2865 u64 64),(zp false [20,29,39] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1206,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1206,Z1206⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,20,24] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3052,(zp false [24,29,54] [] 0 0 (by decide)),Z3052,Z3052⟩,(zp true [25,55] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1414 27),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u49 Z2505 49),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 62 1 [63,60,30] (by decide)),(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u14 Z1522 14),(zp true [31,37,62] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,61,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [41,55,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2785 u86 86),(zp false [18,24,39] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u22 Z1097 22),(R (zp true [22,25,35] [] 0 0 (by decide)) u100 100),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2047,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2047,Z2047⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(zb 62 4 (by decide))⟩,⟨⟨Z1309,(R (zp true [25,35,59] [] 0 0 (by decide)) u100 100),Z1309,Z1309⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩,(zp true [31,59] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z1558,(zp true [31,55,62] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨bk43.1.1.2.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2821,(zp false [18,39,51] [] 0 0 (by decide)),Z2821,Z2821⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u22 Z1113 22),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u72 Z2091 72),(zp false [29,51] [40] 1 0 (by decide)),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2978,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2978,Z2978⟩,(zp true [14,61] [32] 0 1 (by decide))⟩,⟨⟨Z1325,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u100 100),Z1325,Z1325⟩,⟨bk109.1.2.2.1.2,(zp false [5,53,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3184 u64 64),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩,(zp true [37,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R (zp true [14,35,41] [] 0 0 (by decide)) u100 100),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u27 Z1583 27),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u100 100) u112 112),(R u27 Z1583 27),(R u27 Z1583 27)⟩,⟨(R (R Z2678 u84 84) u100 100),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,(zb 25 2 (by decide))⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u86 86),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R (R (R Z934 u66 66) u81 81) u86 86),(R (R (R Z934 u66 66) u81 81) u86 86)⟩,⟨Z1953,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1953,Z1953⟩,⟨Z2840,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2840,Z2840⟩,(zb 48 2 (by decide))⟩,⟨⟨Z1188,(zp true [22,41,55] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2204,(zp false [5,17,24] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2997,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2997,Z2997⟩,(R (zp true [22,35] [32] 0 1 (by decide)) u100 100)⟩,⟨⟨(R Z1357 u92 92),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk109.2.1.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3206,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3206,Z3206⟩,(R (zp true [47,61] [16] 0 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R u76 Z489 76),(zp true [14,38,61] [] 0 0 (by decide)),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨Z2745,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2745,Z2745⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1000,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1000,Z1000⟩,⟨Z1994,(zp false [20,24] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨Z2869,(zp false [20,29,57] [] 0 0 (by decide)),Z2869,Z2869⟩,(m.conC 8 (by decide))⟩,⟨⟨(R u22 Z1214 22),(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3075 u64 64),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R u27 Z1420 27),(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide)),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.1.1.1,(zp true [14,25,38] [] 0 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1526,(zp true [31,38,59] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk113.2.1.1.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1742,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨Z2796,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩,(zb 37 5 (by decide))⟩,⟨⟨(R u22 Z1101 22),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2051,Z2051⟩,⟨Z2952,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2952,Z2952⟩,(zp true [14,25] [32] 0 1 (by decide))⟩,⟨⟨Z1313,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1313,Z1313⟩,⟨(R u107 (R u76 Z2278 76) 107),(zp false [5,29,33] [] 0 0 (by decide)),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨bk45.2.2.1.2.2.1,(zp false [29,30,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩,(R (zp true [35,37] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨Z320,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z320,Z320⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (zp true [35,37,38] [] 0 0 (by decide)) u100 100),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨Z2640,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2640,Z2640⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [19,28,38] [] 0 0 (by decide)) u84 84) u93 93),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1858,(zp false [5,29] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2828,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z2828,Z2828⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1148,(zp true [22,31,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2985,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z2985,Z2985⟩,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1332,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1332,Z1332⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3193,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z3193,Z3193⟩,(zp true [38,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (zp true [14,35,61] [] 0 0 (by decide)) u100 100),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1587,(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),Z1587,Z1587⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨Z959,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u84 84) u100 100),Z959,Z959⟩,⟨Z1966,(zp false [17,51] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨Z2846,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z2846,Z2846⟩,(zb 54 2 (by decide))⟩,⟨⟨Z1194,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1194,Z1194⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,17,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩,(zp true [22,59] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1363 27),(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3210,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3210,Z3210⟩,(zp true [55,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z512,(zp true [14,41,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u16 Z1633 16),(zp true [38,41,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u22 Z2754 22),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(zb 31 5 (by decide))⟩,⟨⟨(R Z1015 u4 4),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2000,(zp false [20,29] [46] 0 1 (by decide)),Z2000,Z2000⟩,⟨Z2880,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z2880,Z2880⟩,(zb 61 0 (by decide))⟩,⟨⟨Z1254,(zp true [25,31,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3080,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3080,Z3080⟩,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨Z1428,(R (zp true [31,35,37] [] 0 0 (by decide)) u100 100),Z1428,Z1428⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide)),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [14,22,31] [] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1487,(R (zp true [31,35,59] [] 0 0 (by decide)) u100 100),Z1487,Z1487⟩,⟨bk49.1.2.2.1.1,(zp false [9,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1655,(zp true [38,59,62] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨Z2772,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2772,Z2772⟩,(zb 35 0 (by decide))⟩,⟨⟨Z1084,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1084,Z1084⟩,⟨Z2018,(zp false [20,53] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2890 u88 88),(zp false [20,51,53] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩,(zb 61 4 (by decide))⟩,⟨⟨(R (R (R Z1301 u81 81) u91 91) u93 93),(zp true [25,31,59] [] 0 0 (by decide)),(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3100 u92 92),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩,(zp true [31,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(zp true [14,25,61] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1532,(zp true [31,41,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1780 u66 66) u100 100),(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),(R (R Z1780 u66 66) u100 100),(R (R Z1780 u66 66) u100 100)⟩,⟨Z2809,(zp false [18,29,33] [] 0 0 (by decide)),Z2809,Z2809⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u22 Z1106 22),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2060,(zp false [24,39] [46] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2962,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z2962,Z2962⟩,(zp true [14,38] [32] 0 1 (by decide))⟩,⟨⟨Z1318,(zp true [25,41,61] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,30,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩,(R (zp true [35,59] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R u72 Z330 72),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1575,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u100 100) u112 112),Z1575,Z1575⟩,⟨Z2650,(zp false [17,24,29] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 21 3 (by decide))⟩,⟨⟨Z883,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),Z883,Z883⟩,⟨bk45.1.1.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2833,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z2833,Z2833⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1158,(R (zp true [22,35,62] [] 0 0 (by decide)) u100 100),Z1158,Z1158⟩,⟨Z2176,(zp false [53,57] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2990,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2990,Z2990⟩,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112)⟩,⟨⟨Z1350,(R (R (zp true [28,35,41] [] 0 0 (by decide)) u93 93) u100 100),Z1350,Z1350⟩,⟨(R u45 (R u14 Z2333 14) 45),(zp false [6,29,53] [] 0 0 (by decide)),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3199,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3199,Z3199⟩,(zp true [41,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.1.1,(zp true [14,37,59] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1592,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1592,Z1592⟩,⟨bk113.2.2.1.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 28 0 (by decide))⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R (R (R Z988 u67 67) u81 81) u91 91),(R (R (R Z988 u67 67) u81 81) u91 91)⟩,⟨Z1987,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1987,Z1987⟩,⟨Z2856,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2856,Z2856⟩,(zb 55 3 (by decide))⟩,⟨⟨(R u22 Z1202 22),(zp true [22,55,61] [] 0 0 (by decide)),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨bk43.1.2.2.1.1,(zp false [5,18,51] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(R (zp true [25,35] [32] 0 1 (by decide)) u100 100)⟩,⟨⟨(R u27 Z1382 27),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(zp true [61,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zp true [14,22,59] [] 0 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1519,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z618,(zp true [14,55,62] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R Z2782 u86 86),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩,(zb 35 4 (by decide))⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z2043,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(zb 62 1 (by decide))⟩,⟨⟨(R (R (R Z1306 u81 81) u91 91) u93 93),(R (zp true [25,35,41] [] 0 0 (by decide)) u100 100),(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3104 u92 92),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z247,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z247,Z247⟩,⟨(R u22 Z1537 22),(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨bk43.1.1.2.1.2.2,(zp true [59,61,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2818,(zp false [18,29,57] [] 0 0 (by decide)),Z2818,Z2818⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u22 Z1110 22),(zp true [22,31,37] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2078,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2078,Z2078⟩,⟨Z2973,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2973,Z2973⟩,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨Z1322,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1322,Z1322⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3181 u64 64),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(zp true [37,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z340,(zp true [14,31,62] [] 0 0 (by decide)),Z340,Z340⟩,⟨(R u27 Z1579 27),(R (zp true [35,41,59] [] 0 0 (by decide)) u100 100),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2675 u100 100),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R Z2675 u100 100),(R Z2675 u100 100)⟩,(zb 24 3 (by decide))⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u86 86),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u112 112),(R (R (R Z931 u81 81) u84 84) u86 86),(R (R (R Z931 u81 81) u84 84) u86 86)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2837,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z2837,Z2837⟩,(zb 47 3 (by decide))⟩,⟨⟨Z1173,(zp true [22,38,61] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2201,(zp false [5,9,57] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2994,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2994,Z2994⟩,(zp true [22,25] [32] 0 1 (by decide))⟩,⟨⟨(R Z1354 u92 92),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u93 93) u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3203,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3203,Z3203⟩,(R (zp true [47,55] [16] 0 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R u14 Z477 14),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1618,(zp true [37,41,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2731,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2731,Z2731⟩,(zb 28 4 (by decide))⟩,⟨⟨Z994,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z994,Z994⟩,⟨Z1991,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),Z1991,Z1991⟩,⟨(R Z2866 u64 64),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(zb 59 0 (by decide))⟩,⟨⟨Z1208,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1208,Z1208⟩,⟨(R u43 Z2225 43),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(zp false [24,29,57] [] 0 0 (by decide)),Z3067,Z3067⟩,(zp true [25,62] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1415 27),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 62 1 [63,54,30] (by decide)),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [14,25,31] [] 0 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1523,(zp true [31,38,41] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u93 93),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [41,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2786 u86 86),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩,(zb 37 2 (by decide))⟩,⟨⟨(R u22 Z1098 22),(zp true [22,25,38] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2048,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,⟨Z2942,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩,(zb 62 5 (by decide))⟩,⟨⟨Z1310,(R (zp true [25,35,61] [] 0 0 (by decide)) u100 100),Z1310,Z1310⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩,(zp true [31,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z300,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z300,Z300⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(zp true [31,59,61] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z776,(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),Z776,Z776⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2822,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2822,Z2822⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u22 Z1114 22),(zp true [22,31,55] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R Z2096 u100 100) u112 112),(zp false [29,53] [40] 1 0 (by decide)),(R (R Z2096 u100 100) u112 112),(R (R Z2096 u100 100) u112 112)⟩,⟨Z2979,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩,(zp true [14,62] [32] 0 1 (by decide))⟩,⟨⟨Z1326,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1326,Z1326⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3186,(zp false [29,53,54] [] 0 0 (by decide)),Z3186,Z3186⟩,(zp true [37,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z383 72),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u100 100) u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1584 27),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u100 100) u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R (R Z2679 u84 84) u100 100),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,(zb 25 4 (by decide))⟩,⟨⟨Z936,(R (R (zp true [19,35,38] [] 0 0 (by decide)) u84 84) u100 100),Z936,Z936⟩,⟨Z1962,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1962,Z1962⟩,⟨Z2841,(zp false [20,24,29] [] 0 0 (by decide)),Z2841,Z2841⟩,(zb 48 3 (by decide))⟩,⟨⟨Z1189,(zp true [22,41,59] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2205,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2205,Z2205⟩,⟨Z2998,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2998,Z2998⟩,(zp true [22,38] [32] 0 1 (by decide))⟩,⟨⟨Z1358,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1358,Z1358⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3207,(zp false [39,53,54] [] 0 0 (by decide)),Z3207,Z3207⟩,(R (zp true [47,61] [32] 0 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z495,(zp true [14,38,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R Z1623 u91 91),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R Z1623 u91 91),(R Z1623 u91 91)⟩,⟨Z2748,(zp false [18,20,29] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 31 1 (by decide))⟩,⟨⟨Z1002,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨Z1995,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1995,Z1995⟩,⟨Z2872,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2872,Z2872⟩,(zb 59 3 (by decide))⟩,⟨⟨(R u22 Z1216 22),(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨bk107.2.1.1.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3076,(zp false [24,53,57] [] 0 0 (by decide)),Z3076,Z3076⟩,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R u27 Z1422 27),(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 62 1 [63,60,58,46,30] (by decide)),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.1.2.1.2,(zp true [14,25,41] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u22 (R u14 Z1527 14) 22),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1754,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨Z2797,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u22 Z1102 22),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u93 93) u100 100),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2052,(R (zp false [23,54] [40] 0 0 (by decide)) u88 88),Z2052,Z2052⟩,⟨Z2957,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z2957,Z2957⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨Z1314,(zp true [25,38,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk45.1.2.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩,(R (zp true [35,38] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (zp true [14,31,35] [] 0 0 (by decide)) u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (zp true [35,37,41] [] 0 0 (by decide)) u100 100),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2645,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2645,Z2645⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R (zp true [19,28,41] [] 0 0 (by decide)) u84 84) u93 93),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1859 u4 4),(zp false [5,29] [46] 0 1 (by decide)),(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨Z2829,(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),Z2829,Z2829⟩,(zb 44 1 (by decide))⟩,⟨⟨Z1151,(R (zp true [22,35,38] [] 0 0 (by decide)) u100 100),Z1151,Z1151⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2986,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2986,Z2986⟩,(R (R (zp true [19,35] [32] 0 1 (by decide)) u84 84) u100 100)⟩,⟨⟨Z1333,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1333,Z1333⟩,⟨(R u109 Z2328 109),(zp false [6,20,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z3195,Z3195⟩,(zp true [38,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.2.2.1.2,(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1588,(R (zp true [35,61,62] [] 0 0 (by decide)) u100 100),Z1588,Z1588⟩,⟨bk49.2.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R (R (R (R Z983 u67 67) u81 81) u84 84) u91 91),(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u100 100),(R (R (R (R Z983 u67 67) u81 81) u84 84) u91 91),(R (R (R (R Z983 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z1967,(zp false [17,53] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2847,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2847,Z2847⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z1195 u88 88),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨bk43.2.1.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩,(zp true [22,61] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1364 27),(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3211,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩,(zp true [55,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u43 (R u27 Z531 27) 43),(zp true [14,41,61] [] 0 0 (by decide)),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u16 Z1637 16),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2762,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z2762,Z2762⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1042,Z1042⟩,⟨Z2006,(zp false [20,33] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2883,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z2883,Z2883⟩,(zb 61 1 (by decide))⟩,⟨⟨(R u27 Z1255 27),(zp true [25,31,38] [] 0 0 (by decide)),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3083,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3083,Z3083⟩,(R (zp true [28,61] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨Z1431,(R (zp true [31,35,38] [] 0 0 (by decide)) u100 100),Z1431,Z1431⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 63 1 [62,61,59] (by decide)),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [14,22,41] [] 0 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1488,(R (zp true [31,35,61] [] 0 0 (by decide)) u100 100),Z1488,Z1488⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2774,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2774,Z2774⟩,(zb 35 1 (by decide))⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z2020,(zp false [20,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2891 u88 88),(zp false [20,51,54] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩,(zb 61 5 (by decide))⟩,⟨⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(zp true [25,31,61] [] 0 0 (by decide)),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨(R u107 Z2241 107),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3101 u92 92),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩,(zp true [31,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(zp true [14,25,62] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u22 (R u14 Z1533 14) 22),(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1781 u66 66) u100 100),(zp true [55,59,61] [] 0 0 (by decide)),(R (R Z1781 u66 66) u100 100),(R (R Z1781 u66 66) u100 100)⟩,⟨Z2810,(zp false [18,29,51] [] 0 0 (by decide)),Z2810,Z2810⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u22 Z1107 22),(R (zp true [22,28,61] [] 0 0 (by decide)) u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2061,(zp false [24,53] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2963,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z2963,Z2963⟩,(zp true [14,41] [32] 0 1 (by decide))⟩,⟨⟨Z1319,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1319,Z1319⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3153 u93 93),(zp false [29,39,51] [] 0 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩,(R (zp true [35,61] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R u72 Z334 72),(zp true [14,31,55] [] 0 0 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1576,(R (zp true [35,38,55] [] 0 0 (by decide)) u100 100),Z1576,Z1576⟩,⟨Z2651,(zp false [17,24,53] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 21 4 (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u100 100),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1913,(zp false [17,18] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨Z2834,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z2834,Z2834⟩,(zb 47 0 (by decide))⟩,⟨⟨Z1161,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1161,Z1161⟩,⟨Z2177,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,⟨Z2991,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2991,Z2991⟩,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1351,(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u100 100) u112 112),Z1351,Z1351⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3200,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3200,Z3200⟩,(zp true [41,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z455,(zp true [14,37,61] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1606,(zp true [37,41,55] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z990,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z990,Z990⟩,⟨Z1988,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1988,Z1988⟩,⟨Z2859,(zp false [20,29,30] [] 0 0 (by decide)),Z2859,Z2859⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u22 Z1203 22),(zp true [22,59,62] [] 0 0 (by decide)),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,18,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(zp true [25,38] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1383 27),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 62 0 [60,58,54,46,30] (by decide)),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [14,22,61] [] 0 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1520,(zp true [31,37,55] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zp true [14,59,61] [] 0 0 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [41,55,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2783 u86 86),(zp false [18,24,29] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(zb 36 2 (by decide))⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z2044,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zb 62 2 (by decide))⟩,⟨⟨Z1307,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1307,Z1307⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,24,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3105,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩,(zp true [31,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u14 Z1538 14),(zp true [31,55,59] [] 0 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨bk43.1.1.2.2.1.2,(zp false [5,17] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2819,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2819,Z2819⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u22 Z1111 22),(zp true [22,31,38] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u72 Z2079 72),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2975,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩,(zp true [14,55] [32] 0 1 (by decide))⟩,⟨⟨Z1323,(zp true [25,55,59] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk109.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3182 u64 64),(zp false [29,51,53] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨Z346,(R (zp true [14,35,37] [] 0 0 (by decide)) u100 100),Z346,Z346⟩,⟨Z1581,(R (zp true [35,41,61] [] 0 0 (by decide)) u100 100),Z1581,Z1581⟩,⟨(R Z2676 u84 84),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 25 0 (by decide))⟩,⟨⟨(R (R (R (R Z932 u66 66) u81 81) u84 84) u86 86),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R (R (R (R Z932 u66 66) u81 81) u84 84) u86 86),(R (R (R (R Z932 u66 66) u81 81) u84 84) u86 86)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2838,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2838,Z2838⟩,(zb 47 4 (by decide))⟩,⟨⟨Z1185,(zp true [22,38,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2202,(zp false [5,17,20] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2995,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z2995,Z2995⟩,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R Z1355 u92 92),(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3204,(zp false [39,51,53] [] 0 0 (by decide)),Z3204,Z3204⟩,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R u14 Z478 14),(zp true [14,38,55] [] 0 0 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1619 u91 91) u93 93),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1619 u91 91) u93 93),(R (R Z1619 u91 91) u93 93)⟩,⟨Z2734,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩,(zb 28 5 (by decide))⟩,⟨⟨Z996,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z996,Z996⟩,⟨Z1992,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1992,Z1992⟩,⟨Z2867,(zp false [20,29,53] [] 0 0 (by decide)),Z2867,Z2867⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1210,(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),Z1210,Z1210⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3073 u64 64),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R u27 Z1417 27),(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide)),(R (R (zp true [14,19,35] [] 0 0 (by decide)) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.1.2.1.2,(R (zp true [14,25,35] [] 0 0 (by decide)) u100 100),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u22 Z1524 22),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [41,59,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2787,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u22 Z1099 22),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2049,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2049,Z2049⟩,⟨Z2946,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1311,(zp true [25,37,41] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [29,30,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩,(zp true [31,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z316,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z316,Z316⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [31,59,62] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R (R Z1833 u67 67) u100 100),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R (R Z1833 u67 67) u100 100),(R (R Z1833 u67 67) u100 100)⟩,⟨Z2823,(zp false [18,51,53] [] 0 0 (by decide)),Z2823,Z2823⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u22 Z1115 22),(zp true [22,31,59] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2983,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z2983,Z2983⟩,(R (zp true [19,25] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1327,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1327,Z1327⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3188,(zp false [29,53,57] [] 0 0 (by decide)),Z3188,Z3188⟩,(zp true [38,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R (zp true [14,35,55] [] 0 0 (by decide)) u100 100),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u27 Z1585 27),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u100 100) u112 112),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R (R Z2680 u84 84) u100 100),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,(zb 25 5 (by decide))⟩,⟨⟨(R u27 Z941 27),(R (R (zp true [19,35,41] [] 0 0 (by decide)) u84 84) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1964,(zp false [17,29] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2843,(zp false [20,24,39] [] 0 0 (by decide)),Z2843,Z2843⟩,(zb 48 4 (by decide))⟩,⟨⟨Z1190,(zp true [22,41,61] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2206,(zp false [5,17,29] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2999,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z2999,Z2999⟩,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨(R Z1359 u92 92),(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk109.2.1.2.1.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3208,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3208,Z3208⟩,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R u76 Z501 76),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1624 u91 91) u93 93),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨(R u22 Z2749 22),(zp false [18,20,30] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,(zb 31 2 (by decide))⟩,⟨⟨Z1004,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1004,Z1004⟩,⟨Z1996,(zp false [20,29] [40] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2877,(zp false [20,30,51] [] 0 0 (by decide)),Z2877,Z2877⟩,(zb 59 4 (by decide))⟩,⟨⟨Z1219,(R (zp true [25,28,62] [] 0 0 (by decide)) u93 93),Z1219,Z1219⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3077 u64 64),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112)⟩,⟨⟨Z1424,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1424,Z1424⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide)),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.1.1.2.1,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u22 Z1528 22),(zp true [31,41,55] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1755,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨Z2803,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2803,Z2803⟩,(zb 38 2 (by decide))⟩,⟨⟨(R u22 Z1103 22),(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2054,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z2054,Z2054⟩,⟨Z2958,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z2958,Z2958⟩,(zp true [14,31] [32] 0 1 (by decide))⟩,⟨⟨Z1315,(zp true [25,38,61] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk45.2.1.1.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩,(R (zp true [35,41] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R Z323 u8 8),(zp true [14,31,37] [] 0 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1572,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u100 100) u112 112),Z1572,Z1572⟩,⟨Z2646,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2646,Z2646⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1862 u4 4),(zp false [6,29] [40] 1 0 (by decide)),(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨Z2830,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z2830,Z2830⟩,(zb 44 2 (by decide))⟩,⟨⟨Z1152,(R (zp true [22,35,41] [] 0 0 (by decide)) u100 100),Z1152,Z1152⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [30,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2987,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z2987,Z2987⟩,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1338,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1338,Z1338⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3196,(zp false [30,33,53] [] 0 0 (by decide)),Z3196,Z3196⟩,(zp true [38,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.2.1.2.1,(zp true [14,37,41] [] 0 0 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R u27 Z1589 27),(zp true [37,38,41] [] 0 0 (by decide)),(R u27 Z1589 27),(R u27 Z1589 27)⟩,⟨bk113.2.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 26 3 (by decide))⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u100 100),(R (R (R Z984 u81 81) u84 84) u91 91),(R (R (R Z984 u81 81) u84 84) u91 91)⟩,⟨Z1968,(zp false [17,53] [46] 0 1 (by decide)),Z1968,Z1968⟩,⟨Z2850,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z2850,Z2850⟩,(zb 54 5 (by decide))⟩,⟨⟨(R Z1197 u88 88),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(zp true [22,62] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1368 27),(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),(zp true [55,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u43 (R u27 Z532 27) 43),(zp true [14,41,62] [] 0 0 (by decide)),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u16 Z1639 16),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2763,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2763,Z2763⟩,(zb 33 2 (by decide))⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2009,(zp false [20,39] [40] 0 0 (by decide)),Z2009,Z2009⟩,⟨Z2887,(zp false [20,39,51] [] 0 0 (by decide)),Z2887,Z2887⟩,(m.conC 7 (by decide))⟩,⟨⟨(R u27 Z1258 27),(zp true [25,31,41] [] 0 0 (by decide)),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3089,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),Z3089,Z3089⟩,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R Z1439 u12 12),(R (zp true [31,35,41] [] 0 0 (by decide)) u100 100),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 63 1 [62,61,55] (by decide)),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1489,(zp true [31,37,38] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 63 1 [61,59,55] (by decide))⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(zp true [14,55,59] [] 0 0 (by decide)),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2777,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z2777,Z2777⟩,(zb 35 2 (by decide))⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z2021,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2021,Z2021⟩,⟨(R Z2892 u88 88),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩,(zb 62 0 (by decide))⟩,⟨⟨(R (R Z1304 u81 81) u91 91),(zp true [25,31,62] [] 0 0 (by decide)),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2242,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z2242,Z2242⟩,⟨(R Z3102 u92 92),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.2.1.2.2.2.2,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u14 Z1535 14),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 13 3 (by decide))⟩,⟨⟨Z750,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u100 100),Z750,Z750⟩,⟨(R Z1782 u66 66),(zp true [55,59,62] [] 0 0 (by decide)),(R Z1782 u66 66),(R Z1782 u66 66)⟩,⟨Z2815,(zp false [18,29,53] [] 0 0 (by decide)),Z2815,Z2815⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u22 Z1108 22),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2063,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2063,Z2063⟩,⟨Z2965,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z2965,Z2965⟩,(R (zp true [14,47] [16] 0 0 (by decide)) u112 112)⟩,⟨⟨Z1320,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1320,Z1320⟩,⟨(R u45 Z2312 45),(zp false [5,33,53] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3158,(zp false [29,39,53] [] 0 0 (by decide)),Z3158,Z3158⟩,(R (zp true [35,62] [32] 0 1 (by decide)) u100 100)⟩⟩,⟨⟨⟨(R u72 Z335 72),(zp true [14,31,59] [] 0 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1577 27),(R (R (zp true [35,41,47] [] 0 0 (by decide)) u100 100) u112 112),(R u27 Z1577 27),(R u27 Z1577 27)⟩,⟨Z2659,(zp false [17,24,57] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 22 3 (by decide))⟩,⟨⟨Z907,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z907,Z907⟩,⟨bk109.1.1.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2835,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z2835,Z2835⟩,(zb 47 1 (by decide))⟩,⟨⟨Z1167,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1167,Z1167⟩,⟨Z2178,(zp false [5,9,17] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2992,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z2992,Z2992⟩,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨Z1352,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u93 93) u100 100),Z1352,Z1352⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3201,(zp false [33,39,51] [] 0 0 (by decide)),Z3201,Z3201⟩,(zp true [41,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z459,(zp true [14,37,62] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1607,(zp true [37,41,59] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 28 2 (by decide))⟩,⟨⟨Z991,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z991,Z991⟩,⟨Z1989,(zp false [18,29] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R Z2861 u64 64),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(zb 57 3 (by decide))⟩,⟨⟨(R u22 Z1205 22),(zp true [22,61,62] [] 0 0 (by decide)),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3047 u91 91),(zp false [24,29,53] [] 0 0 (by decide)),(R Z3047 u91 91),(R Z3047 u91 91)⟩,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112)⟩,⟨⟨(R u27 Z1385 27),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R Z2456 u64 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 62 1 [63,60,54] (by decide)),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,22,62] [] 0 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1521 22),(zp true [31,37,59] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [14,59,62] [] 0 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [41,55,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R Z2784 u86 86),(zp false [18,24,30] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩,(zb 37 0 (by decide))⟩,⟨⟨(R u22 Z1096 22),(zp true [22,25,31] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2046,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(zb 62 3 (by decide))⟩,⟨⟨Z1308,(R (zp true [25,35,55] [] 0 0 (by decide)) u100 100),Z1308,Z1308⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩,(zp true [31,59] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z277 72),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u22 (R u14 Z1539 14) 22),(zp true [31,55,61] [] 0 0 (by decide)),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (zp true [19,25,55] [] 0 0 (by decide)) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨bk43.1.1.2.2.1.1,(zp false [5,17] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2820,(zp false [18,30,51] [] 0 0 (by decide)),Z2820,Z2820⟩,(zb 42 1 (by decide))⟩,⟨⟨(R u22 Z1112 22),(zp true [22,31,41] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u72 Z2085 72),(zp false [29,30] [40] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2976,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩,(zp true [14,59] [32] 0 1 (by decide))⟩,⟨⟨Z1324,(zp true [25,59,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3183,(zp false [29,51,54] [] 0 0 (by decide)),Z3183,Z3183⟩,(zp true [37,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (zp true [14,35,38] [] 0 0 (by decide)) u100 100),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1582,(R (zp true [35,41,62] [] 0 0 (by decide)) u100 100),Z1582,Z1582⟩,⟨(R (R Z2677 u84 84) u100 100),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(zb 25 1 (by decide))⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u84 84),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R (R (R Z933 u66 66) u81 81) u84 84),(R (R (R Z933 u66 66) u81 81) u84 84)⟩,⟨Z1943,(zp false [17,24] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2839,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2839,Z2839⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1187,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z2203,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2203,Z2203⟩,⟨Z2996,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z2996,Z2996⟩,(zp true [22,31] [32] 0 1 (by decide))⟩,⟨⟨(R Z1356 u92 92),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [9,17,29] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3205,(zp false [39,51,54] [] 0 0 (by decide)),Z3205,Z3205⟩,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R u76 Z488 76),(zp true [14,38,59] [] 0 0 (by decide)),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1620 u91 91) u93 93),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,⟨Z2736,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2736,Z2736⟩,(m.conC 5 (by decide))⟩,⟨⟨Z998,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z998,Z998⟩,⟨Z1993,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1993,Z1993⟩,⟨Z2868,(zp false [20,29,54] [] 0 0 (by decide)),Z2868,Z2868⟩,(zb 59 2 (by decide))⟩,⟨⟨(R u22 Z1212 22),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3074 u64 64),(zp false [24,30,53] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R (zp true [28,35] [32] 0 1 (by decide)) u93 93) u100 100)⟩,⟨⟨(R u27 Z1418 27),(R (zp true [28,55,61] [] 0 0 (by decide)) u93 93),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide)),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.2.1.1,(zp true [14,25,37] [] 0 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u14 Z1525 14),(zp true [31,38,55] [] 0 0 (by decide)),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u100 100),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1731,(zp true [41,61,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2795,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩,(zb 37 4 (by decide))⟩,⟨⟨(R u22 Z1100 22),(zp true [22,25,62] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2050,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z2050,Z2050⟩,⟨Z2949,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z2949,Z2949⟩,(zp true [14,22] [32] 0 1 (by decide))⟩,⟨⟨Z1312,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1312,Z1312⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨bk45.2.2.1.2.2.2,(zp false [29,30,53] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩,(zp true [31,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z319,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z319,Z319⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(zp true [31,61,62] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨Z2628,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R (R (zp true [19,28,35] [] 0 0 (by decide)) u84 84) u93 93) u100 100),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1849,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨Z2827,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z2827,Z2827⟩,(zb 42 5 (by decide))⟩,⟨⟨(R u22 Z1119 22),(zp true [22,31,61] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2984,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z2984,Z2984⟩,(R (R (zp true [19,28] [32] 0 1 (by decide)) u84 84) u93 93)⟩,⟨⟨Z1330,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1330,Z1330⟩,⟨bk109.1.2.1.1.2,(zp false [6,18,20] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3191,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3191,Z3191⟩,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R (zp true [14,35,59] [] 0 0 (by decide)) u100 100),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1586,(R (zp true [35,59,61] [] 0 0 (by decide)) u100 100),Z1586,Z1586⟩,⟨Z2681,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2681,Z2681⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u27 Z954 27),(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u100 100) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1965,(zp false [17,29] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨Z2844,(zp false [20,24,53] [] 0 0 (by decide)),Z2844,Z2844⟩,(zb 51 5 (by decide))⟩,⟨⟨Z1192,(zp true [22,41,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(zp true [22,55] [32] 0 1 (by decide))⟩,⟨⟨(R u27 Z1362 27),(R (zp true [28,38,61] [] 0 0 (by decide)) u93 93),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3209,(zp false [51,53,54] [] 0 0 (by decide)),Z3209,Z3209⟩,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u78 78),(zp true [14,41,55] [] 0 0 (by decide)),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1625,(zp true [38,41,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u22 Z2750 22),(zp false [18,20,39] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1007,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1007,Z1007⟩,⟨Z1999,(zp false [20,29] [40] 1 0 (by decide)),Z1999,Z1999⟩,⟨Z2878,(zp false [20,30,53] [] 0 0 (by decide)),Z2878,Z2878⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z1226 u8 8),(R (zp true [25,31,35] [] 0 0 (by decide)) u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3078 u64 64),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨Z1426,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1426,Z1426⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide)),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk65.2.2.1.1.2.2,(zp true [14,25,55] [] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u14 Z1529 14),(zp true [31,41,59] [] 0 0 (by decide)),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 6 2 (by decide))⟩,⟨⟨(R u14 Z696 14),(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1774,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨Z2806,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2806,Z2806⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u22 Z1104 22),(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2055,(R (R (zp false [23,63] [40] 0 0 (by decide)) u64 64) u88 88),Z2055,Z2055⟩,⟨Z2959,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z2959,Z2959⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100)⟩,⟨⟨Z1316,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [29,33,51] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩,(R (R (zp true [35,47] [32] 0 1 (by decide)) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u72 Z328 72),(zp true [14,31,38] [] 0 0 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u27 Z1573 27),(R (zp true [35,37,55] [] 0 0 (by decide)) u100 100),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨Z2647,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2647,Z2647⟩,(zb 19 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u84 84) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1863 u4 4),(R (zp false [6,63] [40] 0 0 (by decide)) u64 64),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨Z2831,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2831,Z2831⟩,(zb 44 4 (by decide))⟩,⟨⟨Z1154,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1154,Z1154⟩,⟨Z2155,(zp false [30,53] [40] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2988,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z2988,Z2988⟩,(R (R (zp true [19,47] [16] 0 0 (by decide)) u84 84) u112 112)⟩,⟨⟨Z1340,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1340,Z1340⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3197,(zp false [30,51,53] [] 0 0 (by decide)),Z3197,Z3197⟩,(zp true [38,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u27 Z1590 27),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u27 Z1590 27),(R u27 Z1590 27)⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 26 5 (by decide))⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u100 100),(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨Z1969,(zp false [17,57] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2852,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z2852,Z2852⟩,(zb 55 0 (by decide))⟩,⟨⟨(R Z1198 u88 88),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(R (zp true [25,28] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R u27 Z1369 27),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),(zp true [59,61] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u107 (R u76 Z542 76) 107),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u16 Z1642 16),(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2768,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2768,Z2768⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u22 Z1050 22),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z2012,(zp false [20,39] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨(R Z2888 u88 88),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(zb 61 2 (by decide))⟩,⟨⟨(R u27 Z1267 27),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3095,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3095,Z3095⟩,(R (zp true [31,35] [32] 0 1 (by decide)) u100 100)⟩,⟨⟨Z1471,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u100 100) u112 112),Z1471,Z1471⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [9,29,57] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zu 63 1 [62,61,31] (by decide)),(zp true [14,22,25] [] 0 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
