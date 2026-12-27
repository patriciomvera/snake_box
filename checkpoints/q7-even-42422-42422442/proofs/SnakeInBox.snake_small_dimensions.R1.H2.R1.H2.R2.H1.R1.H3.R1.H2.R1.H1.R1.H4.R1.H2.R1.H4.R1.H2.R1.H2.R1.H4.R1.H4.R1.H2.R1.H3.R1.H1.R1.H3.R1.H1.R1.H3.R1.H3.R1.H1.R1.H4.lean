import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s20560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918836583665713168) (lf 57349) (lf 57349)) (node (lf 16040386703) (lf 101164465455116) (lf 16040386703) (lf 16040386703)) (lf 680011) (lf 3522841)) (node (node (lf 2885787659) (lf 1008893184392282140) (lf 2885787659) (lf 2885787659)) (node (lf 1126004372998078618) (lf 8707664933691781955620) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1990891) (lf 3490133)) (node (node (lf 99516071190675) (lf 837768490630152232) (lf 99516071190675) (lf 99516071190675)) (lf 99135754527523827993837576) (lf 13429788191944845590604) (lf 1335312)) (node (node (lf 10551960982613777399822) (lf 112163608428616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 53331750395921) (lf 17114816747) (lf 954870335869190202))) (node (node (node (lf 1597587) (lf 711652306021744664) (lf 1597587) (lf 1597587)) (node (lf 64325255864371) (lf 10738630676) (lf 64325255864371) (lf 64325255864371)) (lf 9224371956932425629850) (lf 3309861)) (node (node (lf 42334217707533) (lf 1008905279020367900) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325179) (lf 1153029267886997542) (lf 17114325179) (lf 17114325179)) (lf 6778560549) (lf 3228003)) (node (node (lf 253975) (lf 1008922871206674472) (lf 253975) (lf 253975)) (lf 5302231115) (lf 17114718415) (lf 10201096216)) (node (node (lf 1351843) (lf 123159127523406) (lf 1351843) (lf 1351843)) (lf 1990867) (lf 2089087) (lf 14228414548))) (node (node (node (lf 11074117765) (lf 900803493189976088) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025317) (lf 747687708834709540) (lf 134702591025317) (lf 134702591025317)) (lf 16980353237) (lf 3424565)) (node (node (lf 43432789811215) (lf 837756396002148382) (lf 43432789811215) (lf 43432789811215)) (node (lf 614467) (lf 104465953177656) (lf 614467) (lf 614467)) (lf 6912794663) (lf 3482023)) (node (node (lf 101715631349911) (lf 14227767340) (lf 101715631349911) (lf 101715631349911)) (lf 114912724033677) (lf 68727329300565) (lf 139651063988252)) (node (node (lf 22542605918217) (lf 13154017348) (lf 22542605918217) (lf 22542605918217)) (lf 12617996333166321254422) (lf 17249050849) (lf 1144052856904466556))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (node (lf 466985) (lf 13959954512) (lf 466985) (lf 466985)) (lf 141302345375905) (lf 3293509)) (node (node (lf 1204243) (lf 9297996769550045495326) (lf 1204243) (lf 1204243)) (node (lf 8412670172895966150788) (lf 17181818990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638233288) (lf 3506557)) (node (node (lf 3959676955) (lf 116560312827956) (lf 3959676955) (lf 3959676955)) (lf 131405666967751) (lf 7852597305) (lf 98966985670700)) (node (node (lf 59926403964965) (lf 81373255860236) (lf 59926403964965) (lf 59926403964965)) (lf 6510288969) (lf 3326217) (lf 10603446288)))) (node (node (node (node (lf 1138821) (lf 954873077803057168) (lf 1138821) (lf 1138821)) (node (lf 3959840787) (lf 129751768203276) (lf 3959840787) (lf 3959840787)) (lf 614427) (lf 3473693)) (node (node (lf 10403029131) (lf 102258474024988) (lf 10403029131) (lf 10403029131)) (node (lf 1564735) (lf 129753378816036) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 3490135)) (node (node (lf 117110136316053) (lf 12080021544) (lf 117110136316053) (lf 117110136316053)) (lf 128107132035269) (lf 1135037413930598604) (lf 878288798956634136)) (node (node (lf 8191210140627843104910) (lf 9298167929425630068808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 123709085573325) (lf 14020088513050675347548) (lf 13087752250))) (node (node (node (lf 4630585349) (lf 918817891967795224) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 9002776801278559600660) (lf 31339638464533) (lf 31339638464533)) (lf 8389402717) (lf 3227943)) (node (node (lf 81000834017446539126980612) (lf 1008908577555300380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308705) (lf 101166478721066) (lf 12819308705) (lf 12819308705)) (lf 15638241445) (lf 3211625)) (node (node (lf 10671546515) (lf 1144037459110920232) (lf 10671546515) (lf 10671546515)) (lf 1679437) (lf 16846332147) (lf 13086556188)) (node (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (lf 102762974726248130400632900) (lf 141304358985975) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 810731499300421656) (lf 13221798021) (lf 13221798021)) (node (lf 1098979476296319124) (lf 1044925284241702948) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1040479) (lf 3408183)) (node (node (lf 10671480967) (lf 1134993975837786142) (lf 10671480967) (lf 10671480967)) (node (lf 1613893) (lf 17181376568) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3424633)) (node (node (lf 101715094446217) (lf 17046683692) (lf 101715094446217) (lf 101715094446217)) (lf 130306960629901) (lf 139104664461493) (lf 10940039198)) (node (node (lf 57727112241161) (lf 1152998479547695112) (lf 57727112241161) (lf 57727112241161)) (lf 1728711) (lf 3227907) (lf 837753097467133968))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622745) (lf 16375873652) (lf 12416622745) (lf 12416622745)) (lf 9445746397716005126304) (lf 3457353)) (node (node (lf 12013707411) (lf 112160789856286) (lf 12013707411) (lf 12013707411)) (lf 98531217785703672605851654) (lf 7449960491) (lf 3408255)) (node (node (lf 12550627475) (lf 138550545711156) (lf 12550627475) (lf 12550627475)) (lf 8191291231262545068174) (lf 2056315) (lf 360483)) (node (node (lf 1351139264859242508) (lf 10738565132) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 5973286937) (lf 3293453) (lf 116553870016528)))) (node (node (node (node (lf 1138823) (lf 1135019264605519888) (lf 1138823) (lf 1138823)) (node (lf 133603213615283) (lf 1153035863212032012) (lf 133603213615283) (lf 133603213615283)) (lf 2056413) (lf 3408159)) (node (node (lf 11476787339) (lf 327708) (lf 11476787339) (lf 11476787339)) (node (lf 8523341855) (lf 93469628776486) (lf 8523341855) (lf 8523341855)) (lf 7315726437) (lf 3375457)) (node (node (lf 954862087250813074) (lf 954865381221548072) (lf 954862087250813074) (lf 954862087250813074)) (lf 128107132035209) (lf 1135037413930598604) (lf 900827138058944536)) (node (node (lf 123705863954585) (lf 9298086866831360507980) (lf 123705863954585) (lf 123705863954585)) (lf 114912791199944) (lf 1711436585663037532) (lf 1135017070347386952))) (node (node (node (lf 2483200005) (lf 711652306961285144) (lf 2483200005) (lf 2483200005)) (node (lf 11363716797751741415444) (lf 9002839851673342902292) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6241820701) (lf 3195179)) (node (node (lf 112159649513604) (lf 13690830876) (lf 112159649513604) (lf 112159649513604)) (node (lf 17248542881) (lf 101167015591986) (lf 17248542881) (lf 17248542881)) (lf 16443547845) (lf 3178861)) (node (node (lf 31337759285257) (lf 1008905279020367916) (lf 31337759285257) (lf 31337759285257)) (lf 59928551661581) (lf 2007157) (lf 112155286593564)) (node (node (lf 98967120789636) (lf 138553498501216) (lf 98967120789636) (lf 98967120789636)) (lf 8117540287063797563540) (lf 9445881521099734106334) (lf 1144037461594194016))) (node (node (node (lf 2617368583) (lf 1008889885857513496) (lf 2617368583) (lf 2617368583)) (node (lf 4228276263) (lf 1044926383753330726) (lf 4228276263) (lf 4228276263)) (lf 2089183) (lf 3359035)) (node (node (lf 9346855575561) (lf 10603560990) (lf 9346855575561) (lf 9346855575561)) (node (lf 117111747322053) (lf 17181425726) (lf 117111747322053) (lf 117111747322053)) (lf 1908841) (lf 3539321)) (node (node (lf 7969714099905612644488) (lf 8265042163909842763828) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8707854107422429315212) (lf 1135041812513980596) (lf 1144021518340046878)) (node (node (lf 57728185999369) (lf 1153012773199069192) (lf 57728185999369) (lf 57728185999369)) (lf 1630359) (lf 3293443) (lf 2953019408))) (node (node (node (lf 110511187370119) (lf 123155503644696) (lf 110511187370119) (lf 110511187370119)) (node (lf 11585104751532957909018) (lf 140753327358060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1892581) (lf 3457357)) (node (node (lf 46731190509587) (lf 116558836432926) (lf 46731190509587) (lf 46731190509587)) (lf 1646665) (lf 15906726091) (lf 107212584452112)) (node (node (lf 10478164980977407000588) (lf 9298086856935755857978) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1712209) (lf 8523833459) (lf 878304193998700596)) (node (node (lf 1958059) (lf 6567779557548658819084) (lf 1958059) (lf 1958059)) (lf 14564368537) (lf 3375377) (lf 139646432772112)))) (node (node (node (node (lf 1204363) (lf 1135030259721961488) (lf 1204363) (lf 1204363)) (node (lf 8929061900174174208146) (lf 1098966279539032078) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1728667) (lf 3522847)) (node (node (lf 24740957888523) (lf 360476) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564831) (lf 1153022670817132582) (lf 1564831) (lf 1564831)) (lf 7315693637) (lf 3514795)) (node (node (lf 1237015) (lf 1144016568389681192) (lf 1237015) (lf 1237015)) (lf 8560262138234951729288) (lf 140203773485263) (lf 1008895936929988632)) (node (node (lf 303139) (lf 138552156323916) (lf 303139) (lf 303139)) (lf 696403) (lf 1153060609606975708) (lf 954876383787122766))) (node (node (node (lf 10000343173) (lf 86871619387416) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 9002866873271107174420) (lf 99517816152213) (lf 99517816152213)) (lf 15101305045) (lf 3391789)) (node (node (lf 13691363460) (lf 15033171996) (lf 13691363460) (lf 13691363460)) (node (lf 2105505) (lf 129754318340146) (lf 2105505) (lf 2105505)) (lf 7047274567) (lf 3342701)) (node (node (lf 84628054252196339615170568) (lf 12482723884) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 130306155323595) (lf 8389566565) (lf 123158389325852)) (node (node (lf 1026919682161262724) (lf 1310803) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 729159) (lf 9408965512754617893054) (lf 16913031292))) (node (node (node (lf 11208302727) (lf 8264952076524132401176) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 12349341752) (lf 1515577) (lf 1515577)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 10035389073414974177288) (lf 98966650126366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 125908377247941) (lf 17181573200) (lf 125908377247941) (lf 125908377247941)) (lf 15638249700) (lf 3391869)) (node (node (lf 7969822190145161560200) (lf 9298077846437966217268) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100949364644900102929465414) (lf 1135041811574325428) (lf 123151745089571)) (node (node (lf 12550758539) (lf 1153022668803866632) (lf 12550758539) (lf 12550758539)) (lf 6510288981) (lf 3178761) (lf 113254932381712))) (node (node (node (lf 109960357789828) (lf 9372080980121890029592) (lf 109960357789828) (lf 109960357789828)) (node (lf 138001528610987) (lf 6567806592340562624548) (lf 138001528610987) (lf 138001528610987)) (lf 1876131) (lf 3244369)) (node (node (lf 46731190542357) (lf 9371954882630858309662) (lf 46731190542357) (lf 46731190542357)) (lf 44535120437257) (lf 15772246187) (lf 112163272884240)) (node (node (lf 1279072873654419468) (lf 9298167921729048674362) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 44535523123217) (lf 16980599027) (lf 12080930868)) (node (node (lf 1564815) (lf 6567806579146423091212) (lf 1564815) (lf 1564815)) (lf 761939) (lf 3375385) (lf 918833285130780688))))) (node (node (node (node (node (lf 90119) (lf 1008908577555300368) (lf 90119) (lf 90119)) (node (lf 1071961176328683662) (lf 1153022669072302092) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1007699) (lf 3375389)) (node (node (lf 2885804043) (lf 10603446300) (lf 2885804043) (lf 2885804043)) (node (lf 1126004372998013082) (lf 101166076067876) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1925315) (lf 3539285)) (node (node (lf 117108257235091) (lf 918833285130780712) (lf 117108257235091) (lf 117108257235091)) (lf 99135754527527676485877768) (lf 13429720636300764741676) (lf 1597456)) (node (node (lf 86441664369572064459407374) (lf 113263120072776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 53331750363153) (lf 17114816699) (lf 1008908582051905594))) (node (node (node (lf 7158066364012550996100) (lf 83565836730392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 140748226986004) (lf 29140480991253) (lf 29140480991253)) (lf 1810525) (lf 3326245)) (node (node (lf 42334217805837) (lf 12080021532) (lf 42334217805837) (lf 42334217805837)) (node (lf 140200551866527) (lf 8560226090190170095654) (lf 140200551866527) (lf 140200551866527)) (lf 15906709733) (lf 3260771)) (node (node (lf 10268893331) (lf 14227767336) (lf 10268893331) (lf 10268893331)) (lf 99740291179273090748661770) (lf 1144045712696983758) (lf 13087473688)) (node (node (lf 1368227) (lf 9298167932724164952142) (lf 1368227) (lf 1368227)) (lf 1728659) (lf 1720444884832075870) (lf 14228676692))) (node (node (node (lf 13221601413) (lf 954846689523728408) (lf 13221601413) (lf 13221601413)) (node (lf 134702322458773) (lf 828752502127525924) (lf 134702322458773) (lf 134702322458773)) (lf 16980353229) (lf 3506485)) (node (node (lf 9961593089371192508422) (lf 954849988058611742) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1614019) (lf 114361557975096) (lf 1614019) (lf 1614019)) (lf 16040927463) (lf 3252619)) (node (node (lf 101715094462601) (lf 15033172012) (lf 101715094462601) (lf 101715094462601)) (lf 121510062301325) (lf 68727329169461) (lf 918841536971112478)) (node (node (lf 57727112241189) (lf 2097363) (lf 57727112241189) (lf 57727112241189)) (lf 1777863) (lf 141304291885280) (lf 83564762955792))) (node (node (node (lf 22541666230281) (lf 9297996766251510611992) (lf 22541666230281) (lf 22541666230281)) (node (lf 466969) (lf 15570567272) (lf 466969) (lf 466969)) (lf 9445746397716005191888) (lf 3342661)) (node (node (lf 3422724115) (lf 8265042151815214858270) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 17181868148) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3539325)) (node (node (lf 10671579283) (lf 123157382692916) (lf 10671579283) (lf 10671579283)) (lf 131405666967695) (lf 206715971502168) (lf 102265520603180)) (node (node (lf 59926403964941) (lf 7674512144379207122956) (lf 59926403964941) (lf 59926403964941)) (lf 794713) (lf 3178765) (lf 1134993975837704208)))) (node (node (node (node (lf 1204357) (lf 13422362640) (lf 1204357) (lf 1204357)) (node (lf 7718002739) (lf 17181016076) (lf 7718002739) (lf 7718002739)) (lf 1007643) (lf 3490077)) (node (node (lf 11476770955) (lf 112155286634524) (lf 11476770955) (lf 11476770955)) (node (lf 4228341791) (lf 134151425392676) (lf 4228341791) (lf 4228341791)) (lf 1597603) (lf 3359067)) (node (node (lf 117110136283269) (lf 1135006070465789992) (lf 117110136283269) (lf 117110136283269)) (lf 114912455598217) (lf 138554371817700) (lf 107212584583192)) (node (node (lf 8191210140627843072142) (lf 138551887888456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 123709085573321) (lf 1711436586065756268) (lf 1135014320964337722))) (node (node (node (lf 1409392645) (lf 1008889885857382424) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 97866467393556) (lf 64325255864357) (lf 64325255864357)) (lf 6510321693) (lf 3309863)) (node (node (lf 81000834017453136196747268) (lf 12482723868) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 17248542905) (lf 104465013653546) (lf 17248542905) (lf 17248542905)) (lf 16443613413) (lf 3228009)) (node (node (lf 10671546503) (lf 16912449576) (lf 10671546503) (lf 10671546503)) (lf 59928820162629) (lf 16443662515) (lf 10939105308)) (node (node (lf 88255274378863047984037892) (lf 9298167936022699835476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 102762974726248130400632852) (lf 141304358985967) (lf 15033720928))) (node (node (node (lf 7231862348606289805445) (lf 837753097467297816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098977826827436180) (lf 828753601639153702) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 778271) (lf 3424567)) (node (node (lf 13892706439) (lf 1144001175226744862) (lf 13892706439) (lf 13892706439)) (node (lf 46734412161093) (lf 1153055657374416952) (lf 46734412161093) (lf 46734412161093)) (lf 16040911047) (lf 3449251)) (node (node (lf 101715631349897) (lf 8264979113515059462196) (lf 101715631349897) (lf 101715631349897)) (lf 8707854109071898132676) (lf 139104664330421) (lf 13087522846)) (node (node (lf 31338833158153) (lf 828750301493657608) (lf 31338833158153) (lf 31338833158153)) (lf 2023635) (lf 3252619) (lf 918817891967762448))) (node (node (node (lf 79791760605864921497911300) (lf 112160387203096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416614552) (lf 2097312) (lf 12416614552) (lf 12416614552)) (lf 9445746397715736690848) (lf 3293515)) (node (node (lf 7748434236364146507923) (lf 9298077834343338311710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13893181639) (lf 7181262891) (lf 3441023)) (node (node (lf 12550627467) (lf 139650057355316) (lf 12550627467) (lf 12550627467)) (lf 8781650092566125297806) (lf 8523849851) (lf 548908)) (node (node (lf 1400999) (lf 855771899526365196) (lf 1400999) (lf 1400999)) (lf 729113) (lf 3326221) (lf 123151745089552)))) (node (node (node (node (lf 1204359) (lf 13825064976) (lf 1204359) (lf 1204359)) (node (lf 837768498751226002) (lf 1153049057351761932) (lf 837768498751226002) (lf 837768498751226002)) (lf 1810587) (lf 3440927)) (node (node (lf 13624500363) (lf 138546786926620) (lf 13624500363) (lf 13624500363)) (node (lf 1564859) (lf 97867675353126) (lf 1564859) (lf 1564859)) (lf 7852597349) (lf 3408225)) (node (node (lf 7822230218758660702340) (lf 1008908577555300392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 128107668906121) (lf 138554371768524) (lf 918841536568459288)) (node (node (lf 15100813471) (lf 116561923440716) (lf 15100813471) (lf 15100813471)) (lf 123159329751244) (lf 141304224719085) (lf 1144024269602144328))) (node (node (node (lf 4630683653) (lf 6641539518842936737816) (lf 4630683653) (lf 4630683653)) (node (lf 101716973740197) (lf 104463537258516) (lf 101716973740197) (lf 101716973740197)) (lf 8389369933) (lf 3244331)) (node (node (lf 112159649513604) (lf 1135019264605519900) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515681) (lf 9002839868166017318962) (lf 1515681) (lf 1515681)) (lf 16443547813) (lf 3195245)) (node (node (lf 10330428896601853558792) (lf 12080021548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 100344237589254090412032012) (lf 8389566579) (lf 113262784528412)) (node (node (lf 125356406513826) (lf 139653010145376) (lf 125356406513826) (lf 125356406513826)) (lf 9003002018649834406036) (lf 9445881521099733975230) (lf 1144037463741677664))) (node (node (node (lf 4764852231) (lf 10200907800) (lf 4764852231) (lf 4764852231)) (node (lf 1396149973103820822) (lf 11409817642) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1826975) (lf 3391803)) (node (node (lf 44531361898509) (lf 6862999530218191224862) (lf 44531361898509) (lf 44531361898509)) (node (lf 112713432342661) (lf 17181474884) (lf 112713432342661) (lf 112713432342661)) (lf 7047028777) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 109963242962996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8707854109071898083468) (lf 1135041812513849524) (lf 102265520603176)) (node (node (lf 1400875) (lf 93467615510536) (lf 1400875) (lf 1400875)) (lf 2023575) (lf 3326211) (lf 98959536390160))) (node (node (node (lf 110511187370117) (lf 9371954879332323426328) (lf 110511187370117) (lf 110511187370117)) (node (lf 11585104751532957843482) (lf 140753864228980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925349) (lf 3359055)) (node (node (lf 46732801122323) (lf 9298113863140357341214) (lf 46732801122323) (lf 46732801122323)) (lf 57729259987013) (lf 15906726059) (lf 13086457872)) (node (node (lf 1279072873654468628) (lf 116560715481146) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 44535523156041) (lf 8523833451) (lf 900827139937992756)) (node (node (lf 1564839) (lf 90169349013516) (lf 1564839) (lf 1564839)) (lf 15101272265) (lf 3440913) (lf 102258474057744)))) (node (node (node (node (lf 1335435) (lf 1144037459110920208) (lf 1335435) (lf 1335435)) (node (lf 1089973376418857106) (lf 1153012773601722382) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056395) (lf 3178789)) (node (node (lf 15944059559941) (lf 837768490630152220) (lf 15944059559941) (lf 15944059559941)) (node (lf 2089151) (lf 104464745218086) (lf 2089151) (lf 2089151)) (lf 7315693605) (lf 3539297)) (node (node (lf 2080579607) (lf 954873077803057192) (lf 2080579607) (lf 2080579607)) (lf 8560262142083443769480) (lf 17114718443) (lf 1008913529116033048)) (node (node (lf 319523) (lf 139651667968076) (lf 319523) (lf 319523)) (lf 680003) (lf 1153060609606910172) (lf 1008919579315667022))) (node (node (node (lf 11074084997) (lf 9297870665461944008728) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573477) (lf 1153025968144105492) (lf 134702322573477) (lf 134702322573477)) (lf 15101305037) (lf 3457325)) (node (node (lf 1171471) (lf 16912449564) (lf 1171471) (lf 1171471)) (node (lf 140750240546976) (lf 134152364916786) (lf 140750240546976) (lf 140750240546976)) (lf 7047274535) (lf 3162479)) (node (node (lf 10330573028832560988168) (lf 1008916274136809516) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114912724082829) (lf 8389566549) (lf 1335324)) (node (node (lf 10847144904496058220550) (lf 1826976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 729111) (lf 141304359002337) (lf 17046683683))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (node (lf 3825639449) (lf 1044936279357980728) (lf 3825639449) (lf 3825639449)) (lf 1585320401457348696) (lf 3178821)) (node (node (lf 1225023080250851340) (lf 9297969747952281223198) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 117111747289221) (lf 17181769832) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542600) (lf 3416479)) (node (node (lf 1269787) (lf 113261777895476) (lf 1269787) (lf 1269787)) (lf 100948774286038799349235726) (lf 17114783987) (lf 123151745310760)) (node (node (lf 15772115115) (lf 104462731952136) (lf 15772115115) (lf 15772115115)) (lf 5973385289) (lf 3211529) (lf 229392))) (node (node (node (lf 109961364447366) (lf 86864103194652) (lf 109961364447366) (lf 109961364447366)) (node (lf 102816351084699) (lf 93469494558756) (lf 102816351084699) (lf 102816351084699)) (lf 1925351) (lf 3375445)) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (lf 57729259970569) (lf 1941613) (lf 116561319460880)) (node (node (lf 1302559) (lf 9371954898024021098554) (lf 1302559) (lf 1302559)) (lf 53331750412305) (lf 16980599019) (lf 1135014320561684532)) (node (node (lf 1958079) (lf 93467883945996) (lf 1958079) (lf 1958079)) (lf 761931) (lf 3408153) (lf 1008905279020367888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12482723856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 104463000387596) (lf 1466419) (lf 1466419)) (lf 679963) (lf 3391773)) (node (node (lf 5033287691) (lf 1134993975837704220) (lf 5033287691) (lf 5033287691)) (node (lf 1126002723126591642) (lf 1153022670682914852) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925283) (lf 3359063)) (node (node (lf 99516071190661) (lf 954862082686615592) (lf 99516071190661) (lf 99516071190661)) (lf 99135754527527676485861384) (lf 139104127639757) (lf 107212584484888)) (node (node (lf 8191075032088930599054) (lf 116561655005256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12396576851988690042896) (lf 16846250171) (lf 12482723875))) (node (node (node (lf 872488965) (lf 810731499300290584) (lf 872488965) (lf 872488965)) (node (lf 64324987412517) (lf 90169885884436) (lf 64324987412517) (lf 64324987412517)) (lf 6510321749) (lf 3162407)) (node (node (lf 80999653353768227677749252) (lf 918836583665713180) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 17114325151) (lf 97867943788586) (lf 17114325151) (lf 17114325151)) (lf 16443580645) (lf 3309923)) (node (node (lf 10671562903) (lf 15033172008) (lf 10671562903) (lf 10671562903)) (lf 13893214411) (lf 1990771) (lf 1135014318682636312)) (node (node (lf 1400995) (lf 138552290541646) (lf 1400995) (lf 1400995)) (lf 1744981) (lf 1720444884831944766) (lf 1135023667417153620))) (node (node (node (lf 11074183301) (lf 1008889885857480728) (lf 11074183301) (lf 11074183301)) (node (lf 828761849185206420) (lf 11007164452) (lf 828761849185206420) (lf 828761849185206420)) (lf 794719) (lf 3522869)) (node (node (lf 10671480971) (lf 1008893184392364062) (lf 10671480971) (lf 10671480971)) (node (lf 1630403) (lf 129754720993336) (lf 1630403) (lf 1630403)) (lf 16577798375) (lf 3375481)) (node (node (lf 88520954912905) (lf 1144037459110920236) (lf 88520954912905) (lf 88520954912905)) (lf 130306155323533) (lf 134706483601589) (lf 954870333990141982)) (node (node (lf 31338833174537) (lf 2097375) (lf 31338833174537) (lf 31338833174537)) (lf 2023641) (lf 3187075) (lf 83565568262160))) (node (node (node (lf 40133852274697) (lf 7822320290746845429784) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639449) (lf 15839002732) (lf 3825639449) (lf 3825639449)) (lf 8302034753247350751392) (lf 3342663)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (node (lf 5302198343) (lf 1153055657777070142) (lf 5302198343) (lf 5302198343)) (lf 7315742795) (lf 3359103)) (node (node (lf 10671579275) (lf 9298167918430513791028) (lf 10671579275) (lf 10671579275)) (lf 131405532684431) (lf 206715971371064) (lf 107214866432044)) (node (node (lf 59926403915789) (lf 8707529812508821061644) (lf 59926403915789) (lf 59926403915789)) (lf 6510288921) (lf 3195149) (lf 98959536488464)))) (node (node (node (node (lf 1335429) (lf 1008918473160097808) (lf 1335429) (lf 1335429)) (node (lf 92487031319405306755432466) (lf 8707745985290935238668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 104576584825608356753915930) (lf 3522845)) (node (node (lf 13624254603) (lf 113254932480028) (lf 13624254603) (lf 13624254603)) (node (lf 8523341883) (lf 17181212708) (lf 8523341883) (lf 8523341883)) (lf 8929278100447367282850) (lf 3391835)) (node (node (lf 810731505810817156) (lf 1144013269854748712) (lf 810731505810817156) (lf 810731505810817156)) (lf 128106595131529) (lf 130307833233612) (lf 107212584615960)) (node (node (lf 8191210140077751713934) (lf 139651399532616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 123709085556937) (lf 1711436586065756252) (lf 954873085252239432))) (node (node (node (lf 2483134469) (lf 10200776728) (lf 2483134469) (lf 2483134469)) (node (lf 64324987297813) (lf 9002812830075578630164) (lf 64324987297813) (lf 64324987297813)) (lf 6241820749) (lf 3326247)) (node (node (lf 81000834017453136398098436) (lf 918844280247222300) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1564833) (lf 129753781469226) (lf 1564833) (lf 1564833)) (lf 15906676933) (lf 3309929)) (node (node (lf 711652314142883974) (lf 17046683688) (lf 711652314142883974) (lf 711652314142883974)) (lf 44535388872717) (lf 16577880243) (lf 107214866432028)) (node (node (lf 88255274414891845003001860) (lf 138552693194836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 134704470204565) (lf 140204578889967) (lf 15033983072))) (node (node (node (lf 1006706695) (lf 918817891967926296) (lf 1006706695) (lf 1006706695)) (node (lf 1098979476296204436) (lf 11141382182) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1843423) (lf 3506487)) (node (node (lf 13892837519) (lf 837756396002181150) (lf 13892837519) (lf 13892837519)) (node (lf 97926681079912863791333380) (lf 129755123646526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927) (lf 3473785)) (node (node (lf 119309428007049) (lf 102266661453876) (lf 119309428007049) (lf 119309428007049)) (lf 8117504253868195217548) (lf 134705544077493) (lf 1134996726899245086)) (node (node (lf 57728185999397) (lf 10738532360) (lf 57728185999397) (lf 57728185999397)) (lf 1827015) (lf 3260675) (lf 954846689523597328))) (node (node (node (lf 79791760605869320014209030) (lf 113259898847256) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1531963) (lf 140750240350270) (lf 1531963) (lf 1531963)) (lf 876647) (lf 3391821)) (node (node (lf 1220629) (lf 113260301500446) (lf 1220629) (lf 1220629)) (lf 13490512007) (lf 16040960235) (lf 3506559)) (node (node (lf 837756402512576650) (lf 109963645616186) (lf 837756402512576650) (lf 837756402512576650)) (lf 8781650092566125265038) (lf 8389615723) (lf 1597484)) (node (node (lf 1564843) (lf 1062937482385784844) (lf 1564843) (lf 1564843)) (lf 15101272277) (lf 3162383) (lf 327696)))) (node (node (node (node (lf 1335431) (lf 14227767312) (lf 1335431) (lf 1335431)) (node (lf 1089973376486105250) (lf 9003074034455920082956) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 2056415) (lf 3473695)) (node (node (lf 1155085) (lf 139646432772124) (lf 1155085) (lf 1155085)) (node (lf 12819325087) (lf 7674647266661679644710) (lf 12819325087) (lf 12819325087)) (lf 7047258181) (lf 3440993)) (node (node (lf 954862087049461892) (lf 12482723880) (lf 954862087049461892) (lf 954862087049461892)) (lf 8560262142083443769540) (lf 1957999) (lf 927848735823216664)) (node (node (lf 15100813465) (lf 123158993305676) (lf 15100813465) (lf 15100813465)) (lf 123159329751240) (lf 9445872513900345131228) (lf 1008918479804039244))) (node (node (node (lf 4630814725) (lf 7822131139562495524888) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740181) (lf 134150351650836) (lf 101716973740181) (lf 101716973740181)) (lf 6241755165) (lf 3309867)) (node (node (lf 13691363466) (lf 13825064988) (lf 13691363466) (lf 13691363466)) (node (lf 2105529) (lf 104465550524466) (lf 2105529) (lf 2105529)) (lf 15369543845) (lf 3244397)) (node (node (lf 10330573011789929414664) (lf 918836583665713196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 100344827939109294114947084) (lf 68727329415253) (lf 116559171977244)) (node (node (lf 125355399856260) (lf 139654889193596) (lf 125355399856260) (lf 125355399856260)) (lf 9002984002601856041108) (lf 9445881521099197104318) (lf 16912449571))) (node (node (node (lf 9597689991) (lf 1143997876691894296) (lf 9597689991) (lf 9597689991)) (node (lf 1396146674166186006) (lf 11946688562) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1843297) (lf 3522875)) (node (node (lf 44531361898505) (lf 7822230222052832739358) (lf 44531361898505) (lf 44531361898505)) (node (lf 125908377215173) (lf 127557308317776) (lf 125908377215173) (lf 125908377215173)) (lf 13282128667113555558440) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 9298059832039456702516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1695823) (lf 1103514964915290292) (lf 107214866432040)) (node (node (lf 10994736873683535806474) (lf 97865662087176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 9076798002143725928598) (lf 3350935) (lf 102258473926672))) (node (node (node (lf 83572078723204) (lf 138548666662936) (lf 83572078723204) (lf 83572078723204)) (node (lf 11585104749883086422042) (lf 91270471270436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990885) (lf 3457359)) (node (node (lf 15944596496389) (lf 123155906297886) (lf 15944596496389) (lf 15944596496389)) (lf 57729259986953) (lf 16040943787) (lf 107214866432016)) (node (node (lf 1279072873654468620) (lf 9298113878533520130106) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 53331750412365) (lf 8523833403) (lf 954870335466537012)) (node (node (lf 1368207) (lf 91268860657676) (lf 1368207) (lf 1368207)) (lf 15101272217) (lf 3457297) (lf 123151745122320)))) (node (node (node (node (lf 1597579) (lf 16912449552) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 17181032462) (lf 1482805) (lf 1482805)) (lf 1663131) (lf 3195173)) (node (node (lf 24740957921293) (lf 900818886352863260) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325151) (lf 127554489745446) (lf 17114325151) (lf 17114325151)) (lf 7852564549) (lf 3162467)) (node (node (lf 204823) (lf 13422362664) (lf 204823) (lf 204823)) (lf 8560262142083443753096) (lf 140203773452495) (lf 10200834072)) (node (node (lf 352291) (lf 116562057658446) (lf 352291) (lf 352291)) (lf 1745107) (lf 1139548161054703836) (lf 13826023502))) (node (node (node (lf 13221568645) (lf 810731499300388888) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573461) (lf 9002893894868871446548) (lf 134702322573461) (lf 134702322573461)) (lf 16980386013) (lf 3277107)) (node (node (lf 17043571204107) (lf 17046683676) (lf 17043571204107) (lf 17043571204107)) (node (lf 565315) (lf 17181327410) (lf 565315) (lf 565315)) (lf 7449927751) (lf 3244399)) (node (node (lf 10330573028832560971784) (lf 13422362668) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 130305886871693) (lf 8389566517) (lf 1597468)) (node (node (lf 126455045701766) (lf 116011228725310) (lf 126455045701766) (lf 126455045701766)) (lf 680007) (lf 17249067261) (lf 17046683715))) (node (node (node (lf 11208417415) (lf 7379535382582227583000) (lf 11208417415) (lf 11208417415)) (node (lf 466997) (lf 12751994942) (lf 466997) (lf 466997)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 1225023080250851336) (lf 8264979101420431556638) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8412634141899923931268) (lf 134156257230956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108541542600) (lf 3441021)) (node (node (lf 2080612379) (lf 9298086853637220974644) (lf 2080612379) (lf 2080612379)) (lf 100949364644900102929465358) (lf 17114783975) (lf 1597480)) (node (node (lf 1053944578863022218) (lf 17180983304) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 729173) (lf 3227913) (lf 86864103194640))) (node (node (node (lf 109961364447364) (lf 810734797835190300) (lf 109961364447364) (lf 109961364447364)) (node (lf 855786745484361882) (lf 97867541135396) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990887) (lf 3391829)) (node (node (lf 46731190509573) (lf 139648580960286) (lf 46731190509573) (lf 46731190509573)) (lf 57729796874249) (lf 68726792478765) (lf 123158389325840)) (node (node (lf 10551960965571011592206) (lf 138550948364346) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750395977) (lf 16980598971) (lf 1144021519816441908)) (node (node (lf 1958031) (lf 97865930522636) (lf 1958031) (lf 1958031)) (lf 1007709) (lf 3424537) (lf 12080021520))))) (node (node (node (node (node (lf 1106053) (lf 1135009369000722448) (lf 1106053) (lf 1106053)) (node (lf 3959857203) (lf 107761535320076) (lf 3959857203) (lf 3959857203)) (lf 1007691) (lf 3440925)) (node (node (lf 9597722763) (lf 98959536488476) (lf 9597722763) (lf 9597722763)) (node (lf 9224227823600260169882) (lf 104464611000356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990851) (lf 3424599)) (node (node (lf 117108257235077) (lf 1008905279020367912) (lf 117108257235077) (lf 117108257235077)) (lf 128106595147913) (lf 139104127590605) (lf 734173610880778264)) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 114912858317001) (lf 2072701) (lf 12483584058))) (node (node (node (lf 2483101701) (lf 837753097467166744) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412501) (lf 1153012774004375572) (lf 64324987412501) (lf 64324987412501)) (lf 6510321741) (lf 3211559)) (node (node (lf 81000833945388945089052676) (lf 954865381221548060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564857) (lf 8707664936990316838954) (lf 1564857) (lf 1564857)) (lf 15638241477) (lf 3178857)) (node (node (lf 10268893319) (lf 1135030259721961512) (lf 10268893319) (lf 10268893319)) (lf 8634004080183119200394) (lf 7852679219) (lf 107212987154460)) (node (node (lf 1466531) (lf 139651802185806) (lf 1466531) (lf 1466531)) (lf 64327135043605) (lf 1720444884026638398) (lf 1144030866671910996))) (node (node (node (lf 13221666949) (lf 10200875032) (lf 13221666949) (lf 13221666949)) (node (lf 1098979476296319140) (lf 936838893184614436) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 778319) (lf 3359031)) (node (node (lf 13892706443) (lf 10603528222) (lf 13892706443) (lf 13892706443)) (node (lf 1663171) (lf 134152767569976) (lf 1663171) (lf 1663171)) (lf 15638257863) (lf 3408249)) (node (node (lf 119307817394325) (lf 16912449580) (lf 119307817394325) (lf 119307817394325)) (lf 130305886822541) (lf 139104664461525) (lf 1008913529518686238)) (node (node (lf 57728185999399) (lf 76974940848136) (lf 57728185999399) (lf 57728185999399)) (lf 1777815) (lf 3195139) (lf 83565836697616))) (node (node (node (lf 40134926016521) (lf 8265042148516679974936) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541145) (lf 15973220462) (lf 3825541145) (lf 3825541145)) (lf 9445746397716005191840) (lf 3424585)) (node (node (lf 10403094675) (lf 8265060166213724373022) (lf 10403094675) (lf 10403094675)) (node (lf 6912794631) (lf 1153049061915164752) (lf 6912794631) (lf 6912794631)) (lf 7315742763) (lf 3383707)) (node (node (lf 12550660251) (lf 9371954894725486215220) (lf 12550660251) (lf 12550660251)) (lf 8781650092566125297862) (lf 206715166064696) (lf 123158389325868)) (node (node (lf 11068532857727317475340) (lf 828750301762093068) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 729161) (lf 3244301) (lf 102258474024976)))) (node (node (node (node (lf 1597573) (lf 13690830864) (lf 1597573) (lf 1597573)) (node (lf 102816485367955) (lf 1153029266142167052) (lf 102816485367955) (lf 102816485367955)) (lf 1810635) (lf 3359007)) (node (node (lf 10403045515) (lf 123151745089564) (lf 10403045515) (lf 10403045515)) (node (lf 69823216705567) (lf 8560226089090658467876) (lf 69823216705567) (lf 69823216705567)) (lf 1876069) (lf 3318163)) (node (node (lf 954846693886673028) (lf 900822184887795752) (lf 954846693886673028) (lf 954846693886673028)) (lf 128107668971721) (lf 138554371817676) (lf 878304192119652376)) (node (node (lf 10805829785) (lf 113263388508236) (lf 10805829785) (lf 10805829785)) (lf 1008921229322191048) (lf 1711436586065690716) (lf 13423370312))) (node (node (node (lf 4630618117) (lf 711652306692849688) (lf 4630618117) (lf 4630618117)) (node (lf 11363716797751741530132) (lf 101165002326036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8389369941) (lf 3162411)) (node (node (lf 9463480452) (lf 13422362652) (lf 9463480452) (lf 9463480452)) (node (lf 2105535) (lf 17181261866) (lf 2105535) (lf 2105535)) (lf 15906676901) (lf 3342697)) (node (node (lf 1253401) (lf 954862082686615596) (lf 1253401) (lf 1253401)) (lf 59928820162573) (lf 16846315699) (lf 109964249595932)) (node (node (lf 88255274414894044026257412) (lf 139652204838996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9003002018649834406084) (lf 140204578824383) (lf 1135030264486920288))) (node (node (node (lf 2617319431) (lf 927825091356885016) (lf 2617319431) (lf 2617319431)) (node (lf 4228325415) (lf 936839992696242214) (lf 4228325415) (lf 4228325415)) (lf 1827023) (lf 3522871)) (node (node (lf 927828394254614662) (lf 1008893184392396830) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97926681115943859833552900) (lf 134153170223166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 3506553)) (node (node (lf 6789122479188201341064) (lf 9297996781644673400884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8707800064226900869260) (lf 1135041812513980628) (lf 1135014319085289502)) (node (node (lf 57727112224777) (lf 1153011673687425032) (lf 57727112224777) (lf 57727112224777)) (lf 2023623) (lf 3285391) (lf 10200743952))) (node (node (node (lf 79791760605869320014209028) (lf 116558433779736) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 34638576115755) (lf 1044949473497514064) (lf 34638576115755) (lf 34638576115755)) (lf 106994141370981130044981282) (lf 3440973)) (node (node (lf 15944596496403) (lf 9298086841542593069086) (lf 15944596496403) (lf 15944596496403)) (lf 8486430125394151096454) (lf 16846266603) (lf 3539327)) (node (node (lf 1279038238836817932) (lf 112162668904506) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8781650092016033906830) (lf 8389615675) (lf 837768497676632116)) (node (node (lf 1400975) (lf 140748226920460) (lf 1400975) (lf 1400975)) (lf 14564368585) (lf 3293455) (lf 138546786926608)))) (node (node (node (node (lf 1597575) (lf 15033171984) (lf 1597575) (lf 1597575)) (node (lf 1089970077883973778) (lf 1153051256375050252) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2056403) (lf 3490079)) (node (node (lf 15944059559947) (lf 102258474057756) (lf 15944059559947) (lf 15944059559947)) (node (lf 17114325179) (lf 101166210285606) (lf 17114325179) (lf 17114325179)) (lf 7047258149) (lf 3490145)) (node (node (lf 954862087250813060) (lf 1135009369000722472) (lf 954862087250813060) (lf 954862087250813060)) (lf 8560226109437932765320) (lf 1648378493627318350) (lf 954870333587488792)) (node (node (lf 123156108132504) (lf 9298167931624653324364) (lf 123156108132504) (lf 123156108132504)) (lf 123159329734856) (lf 1153060609606975724) (lf 13691805772))) (node (node (node (lf 9463472261) (lf 8264852997332330070040) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025331) (lf 17181081620) (lf 134702591025331) (lf 134702591025331)) (lf 8389369885) (lf 3326251)) (node (node (lf 112159649513604) (lf 14227767324) (lf 112159649513604) (lf 112159649513604)) (node (lf 17248493729) (lf 127555295051826) (lf 17248493729) (lf 17248493729)) (lf 7449944167) (lf 3309933)) (node (node (lf 10330573028832560988180) (lf 1008908577555300396) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 100344827939107644646129676) (lf 64329148440629) (lf 116561319460892)) (node (node (lf 1026919682161262724) (lf 9395920908) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 7822230218754297856024) (lf 10134560903) (lf 10134560903)) (node (lf 1396149973103722518) (lf 140749435043890) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 44531361882121) (lf 8264952079822667284510) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111478853765) (lf 129756331606096) (lf 117111478853765) (lf 117111478853765)) (lf 128108541542600) (lf 3375485)) (node (node (lf 7969822190145161576584) (lf 112162266251316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 61028331806735) (lf 9298262528114529304756) (lf 116561319460904)) (node (node (lf 10994736881380117200906) (lf 101164197019656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1777753) (lf 3547567) (lf 112155286536208))) (node (node (node (lf 900803497552822404) (lf 139648178307096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015911211163) (lf 1153012775078117412) (lf 105015911211163) (lf 105015911211163)) (lf 1876163) (lf 3539279)) (node (node (lf 29139004497941) (lf 9298167906335885885470) (lf 29139004497941) (lf 29139004497941)) (lf 57729796874309) (lf 16846250155) (lf 109964249595920)) (node (node (lf 10478164980977407000588) (lf 123157785346106) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 44535523155985) (lf 17114833147) (lf 1008905283517022260)) (node (node (lf 1958055) (lf 1153012773467504652) (lf 1958055) (lf 1958055)) (lf 14564270233) (lf 3522833) (lf 360464)))) (node (node (node (node (lf 1335443) (lf 17046683664) (lf 1335443) (lf 1335443)) (node (lf 31339638579237) (lf 1153055654555844622) (lf 31339638579237) (lf 31339638579237)) (lf 2056347) (lf 3227941)) (node (node (lf 42333143965709) (lf 954862082686615580) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325087) (lf 17181229094) (lf 12819325087) (lf 12819325087)) (lf 7852564517) (lf 3195235)) (node (node (lf 2080563207) (lf 13825065000) (lf 2080563207) (lf 2080563207)) (lf 1663051) (lf 17114718439) (lf 10939990040)) (node (node (lf 417827) (lf 9298113889528636407886) (lf 417827) (lf 417827)) (lf 1728707) (lf 1153060609204256988) (lf 1008922877850550356))) (node (node (node (lf 10000375941) (lf 837753097467265048) (lf 10000375941) (lf 10000375941)) (node (lf 101716973625493) (lf 9003056024455457079316) (lf 101716973625493) (lf 101716973625493)) (lf 14832804045) (lf 3391797)) (node (node (lf 17043571204103) (lf 810734797835272222) (lf 17043571204103) (lf 17043571204103)) (node (lf 581699) (lf 8560226096787239862322) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3342703)) (node (node (lf 88520954929301) (lf 13690830892) (lf 88520954929301) (lf 88520954929301)) (lf 130306155323589) (lf 7852433461) (lf 138551552344092)) (node (node (lf 31338833174565) (lf 14966620196) (lf 31338833174565) (lf 31338833174565)) (lf 581655) (lf 17249067233) (lf 17047249022))) (node (node (node (lf 13356032135) (lf 8264979098121896673304) (lf 13356032135) (lf 13356032135)) (node (lf 3825541145) (lf 13154648132) (lf 3825541145) (lf 3825541145)) (lf 1585320401457315920) (lf 3227973)) (node (node (lf 1225023080250834952) (lf 102265185058846) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8412670170696942895236) (lf 17181802604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638249672) (lf 3473789)) (node (node (lf 3959660571) (lf 8265096207105371308084) (lf 3959660571) (lf 3959660571)) (lf 100949364644900102929432590) (lf 139654554599654) (lf 138551552344104)) (node (node (lf 24741897609229) (lf 8560226073697495678984) (lf 24741897609229) (lf 24741897609229)) (lf 5973385241) (lf 3293449) (lf 1008893184392282128))) (node (node (node (lf 1006739467) (lf 837756396002066460) (lf 1006739467) (lf 1006739467)) (node (lf 1126004372998078634) (lf 7674647265562168016932) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1892547) (lf 3424597)) (node (node (lf 46732801187861) (lf 360488) (lf 46732801187861) (lf 46732801187861)) (lf 99135164195684672269221896) (lf 68726792233005) (lf 286736)) (node (node (lf 10551960982613777399830) (lf 139650460008506) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 44535388905489) (lf 17114816755) (lf 900827140340645946)) (node (node (lf 16040419471) (lf 8707664920497642422284) (lf 16040419471) (lf 16040419471)) (lf 761883) (lf 3490073) (lf 900822184887795728))))))
set_option maxRecDepth 524288 in
private def p20560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c09d4aef88960a445774c3584c21592302c6930db618140ba4c3389a630ba618c045036930be13085668d031a6434045f78cb217da616c5f90ce71b9c3394c2b811a30a601b80ae827b17cc06e4133827a0eec0994b6b889a06445b54c2787320f7407f853f08620eaa5dcc39d177118961ce86248607134c1f3806705ca0de41814c2585aa0eba300c39d0882152c3004c238d321b3c2b34be987be2fa25efc39d08822f7a610c11d04aa072409d4c1f873a2f7a605c56518161b625ecc43701ee2f6460ecb6f026d306e2ba8c19851e2c062248b0098230fac6084bfd97fa1592600c39901f2300260bc53d17f530560af8bd89827027c0b84c11826e2da42b24c0f8c0605d2606c0ff086214fc5be4c0b8db61b1a305c60b0d321b82604c56f0a7a1632580cb0102fd301e1f8815297db11442de8bec980b1044209828098070e64600c53b07552ffe21b83eb0a762e8a5fecb170d8d2fee22283e308522dea324c25304e21924329c6db0ca5191e373864697f3146c5f94bf797261b125fac2e50d0b1b9c34283c097e7156c2ae848c97e3102c5c743b387e20eca5f7c5310ac919d6360867495db2bb4204817497db15dc2d94beb8a9611042cc4be981f204da5e4c44b05222f225f3c09f13d92bde12e8af697cb0f8c215845a97af11245eb4b97888a15d41468b9697c717045f04af988a60a8c57c4be1887a119a5efc10907652f7626484da97b715ac5c74bd981ee05ca5ebc28d0b492f5625481b297a3114c5e84bc98ad62f245774bd387c20e0c22c4bd1852a2be25c6c42b17192d661ce8b58979f2e3408d869b02fe186632c86188c971b2c3254bcd88560f945c6813717971a542fec6cb0bf92f2613f8b8e978f10f45e2c57d0b312dae14f8b6a9787114414e8187083e16ca5cccb990c1d2f062c0857f09192efe2288583054616e25dec39d087e0eca5ddc39d07652ee616883ae976f128c2854bb5873a0eba5d9c6990d2d2ec60af8172975f05cc5b7cb750bf52c0e0ae811b16de05fa03ecb03026d01ee03d800700f92eb621e85989757130c5d4c4a309b52e9e1038abc974b146c28f848c974703e45bec39916f9155e2528556974315bc2c64b9f840e29525cec44515e21a44373860f15dd2e6e2248b9697331b9c3484b9788b61a4437386e50b492e56103815897030f7c1cc8b808c9f19643274b938dce1b925c8c0d102e12e3e22482910b492e361f2845a971705842b78b8988960484103828b04e2194c36d861102fd2e1e36d86d8970b1a0434c86e10b1919fe365867e97070e641ec83ab16322bc25c0c3ab026e19f633e86db0bf52dfe224856b16e21b6436d86e90b492df61d5867f0d96181c0b94b7b8b1a116c587cb0f0db12de6298858c8c2f1a6430b4b77962205ca5bac6db0c092dce34b86990d9d2dc62b5858c96df05cc5b6c60f0dce180a5b5c12515f1144e226851282cb05940c341ab806a06aa312c43f05a20ec2267c06b0c4a1b4c2ec44cd899e13341ea4b5796ae14ac010848c80bf068c267805e96d31b3c34c85fe96cf12c41d6855896cb128c2864b6389e6022c0ee40b98956166205ac0b5001202e25b0c4a309921362599c1a716652d7e258855096bb13a45ad4b3381d208f45994b5b810607525acc43907652d5e0d382370a56085a330c68f0cc12d56314861a96a711d4240850c96a30cf41a4842085db0bb40114b4f810202aa575c1a715d52d3625184d880bf017c0de46ab8d861aaa5a5c4ed0a152d260b5816900452d1e149827c8bcb1b542f24b458c660d945964b4382d20a022e3c5c700092d06257850a8d731b0c35a462f857a12741d382ce8c030fbc1d945d78276167e2eb86008b2f165c208859e85c30b0c17045c589ce067404083310b8906e60d081b88b8b140c35885c50c5e07522eac5d50d7118a636986248b97130c26c43658b9618a202dc2c500b60d9426582ee967f13bc27884208c7b189c318c6d50c61173e2e7863c967b0d4c2f14b3b8586012425a82dc85bf0b0c02484b505bd0d4e369862e869f0d4c207834e96731adc2f4c68f0bd12cde2f38b358d86197a599c52b04312cc60d08049096a06d230fc6c30c3d2cbe24d8031035d13e627c809303b906e6259852b0432002c0dc46a18b961a84237451388720fb4232450f8a1e11cc2894b2d833a01440dd4b2b8dce183a594c4ad0b292c9e1e086130d961a1a4c1c52b047615521b9c983164e203c1b988129307202c4c0837713052c9e1bf8379131d2c9602784bb03752c8e049842089c313844724b218d8219a2270c4d3118d137e270847109bd2c362278b0c963f022c057431d82ca008a18bc31d07860c5a58ec3f702a92c6e1fb815696331a4c58bc6db0cf92c560b8867f0d96181a589c42b02e21164588c605161f1b6c349433386420cca1c3c44f05d60c941c38368961b0bac1b64b0b8b0616d2584c44d071a10ec2314b078afa1672582c13b1607183c37385f88303112c0b0857503022c062d2827f8c2e1a64376415982be09c20a7c159078e053a13ec27f083e09f257fc4b709d2145a57ec12902c60632282c50515f7141c2464af982ce061a57bc20704a52bd6103822e95e70fac131856495e311141ec842508b52bbe090817e95db109c1c0833288af0f9422b408d811202342104aeb81d2085a574c1990355) (ReplayFast.packedGroup 6 0x2c4422d4cc3810e02ba660c5830b7132fe34a8cbd8cda32ee12e856499730c842064cb7878a0f4c0a84cb587a6054a659cb7708b131d663a83aa94df0634062c0c50192008a272c4e50819293e269856285c312d41704a4794de293c0e18a4699630efc1ad4caf851605845f14cad881205f2655c2eb072532a6276850c994f2dd40b84ca580ca31fa651c3cf06dd328634a85fd170704745c14181818206022d1c5150b45327e1e981868cfb19f41d5413b87d214c41db82c9060a04ec17f4c9d88360d4264dc09506a12fbe5f78bba9933160c2d94c97807e02ba64ac1d905052fc65958b9315df2fc457746d587da1b52649c6e9170e2df2647c3eb191d32462b584370a762e146004c8f84ca3182646c56b0b45322e5c78bf715e532260b3818c97a703e41318bd2990f00640864b6998fe2da4579413b877e158409d4c85802201da641c5750b49315e2988c569903098c2b342e385c60d7a63fc11d04c604ea63ec4ab0a1531de63b867a962b10dc07c8b15180131ee08d815d02f916262b585889633109429d8af116320ea263cc42b08b605743488c77965605f263acb170d26116a639c69308b131c61318136984304a40114bfd8ad616925f2c4b105b9156619283668aa7156423a855297a70f7c29d842f179b2ff41d54bbd89f6165a5d1c5d10d0d2e0e1318be885eb0bd43424b7d886e2e825adc3eb01f2300433ec67d02692d5e29d8af2964b2c9409d4b2f809212d40db4b258bfa1a54106435986420d62589c0ed17792c0e12f8c708dcf00e401e83b08db714c407683b48dab10e422746d384be3082365c44718e50ebe1ce83ae8d2f10a434b45f386f217ca364c43116f91b0e2228bcc8d83112c58146bf88622e8a35dc44516251ace2128b828d5f0f8c5cb46a5834e2d5a2e2c1e30b89060614781808d4711145e941ab894206aa34fc44517c91a660cd8b5a8cb30724592445f83322cba106c44508bd067e0cf820c8377066c0dd41d5833a07520ebc19d03ad0b3615e82cc859f0af416741af833206ba1adc44706b50eae1cc83aa87530e641d4445d888a11722d2c4490b49060e225818282fb112c0be45a38892168a1afc44706bd0d66223835886bb111c1ae41ad833206b232ac6590ca9191632c86448ba71a642e945c98d8617222eec6c30bb919ae36a866a8b8f1b542e3465d8daa197230ec6d50c391a7636a86b28ce31b04338463b8d8218ea2fac6c10be90f0636583c08cdb1b2c36446418d961902332c6db0cc9195e36d866c8c7f1b6c31f46398db618e2206c6e708191946373865085d3195c174468f8cae1afa346c6570d5d198e32b866286471a3c19145ef8d1e17ba2efc68f0bbd1a2636986888d171b4c35d45ed8da617b2237c6a308dd1a2634e846e8d0f1a94237466b8d3e11ba206c68b08191996346840c87831a1c1e045d38d120f02191c66b06450ba633282e8800b174c00245cd8b9a00122e4c5c9000930662ba816118312f8e090817f889605fa22cc44508b12ee61f7843f17712d7609281868b4f11242d346b988821ae20b2c45302c918be2268be2806700cc3174b0b833a2d724c1c4b3130506e611d81b888d3114458541b7834206da075c3a301d506ce0d081b2836b06840da41b1834206c20dec1a30379119e226846888cb11342334463889a1192227c44d08c50ede1ce83b687630e741d843b5873a0ed2193c2c7064d0b7616182dc86d3113c1b4446b889a11aa177c2c505dd07760d281dc86d7113c1b54367889e0d9a1b6c44f06d90dbe227836e8b7311442dc45b188a216c22dac4510b6908660d382188437069c10d4217834e085a109c1a7042508560d382148317114c0c5418588a606120c3c453030d062622981888b6711442d945b788a216da1c6c3f307192d8e0d28b6289f3069427c4b0987e62c2257ec45315f90636229818c98e705f4204835a98e3047422bc3e5088a04ec5e584568baf175c34d4c6f97ee159223ec47d09b13096214856b0d2d303e08e82568d730e742a38c248c1f183c3738c0e871b113421d838d08c9197e35c865e976310dc5d84c5f8a86317a636c15d179131ae34086e098d305740b94c678952136a632c56b086e16325bdc44516f52e362228b8c860301a41804c0187d610dc6004c5587d6099c62a4c5f886e2df222dc44508b51a5e1f18c5e8cd31a5c34c86cf186917fe2b78bfa86030e741f5826709a6308c2b383bf0d9a1b3c36086990cd217fc1808133059203b41d84c2387d6099c03484d3184604ea631c19102a50d2e21d8389069531862b584370a7a317e2b286c70db31b6c36c858c98bb1b1c2b14c5b8896046c0bf4c5990a603e44a04bd583422f5262bc0ed17753156269856698a7104c20f859c8ccf1b2c333460d8cb21832628c15d15dd2f862268be0989f11145c686910dcb1b9c3728bd78aea2f5a5cdc42b0aea057c1478b9b07762c025cac575051a2e522f9c0670be531361f18575051e2e6a5efc3f117bd312e1f18c4988562e5a1d7c3af17720b542864c4788622e0607c8b80988b13b45f945f38606037433386cb0be5310e269893c9847308c2ff4c418dce183c5774c3f8342091a61ec0ff02e530c61238c3104912df607f8b7c8ba3001434785d0987710ac0ae8bcf88962f3a5efc54b17bd30e608d813687670e7422083b2986f)) (q (ReplayFast.packedGroup 6 0x542ae87711ad536361c4844e8ee3282c0ef8aae8eab08145948d890ee215dc2de85b517da166c4ff855d002e35ac0d487549ad72a1c0de8a7584a229d23b8cd6b0ee231126c5c1950c5d200625981b28fab1f54051809d100136266c48443087a11041028b29081316f44a688ab12ee25cc402896f01fe1022452cd0f09b11f563ea80a1114936262de85770b6a2fb40f88a8103ee360c55582511521360e1378a0503c6077c56689ff150d35fe0f28a7a98e701040d84c4597da0f142de85770b6a15542cd854718892ca62de85770b6a2a9e0f8827c95032fb41e583c50aee16f422880b5088602342aa4a7984ba098c42d49ff89da12bc6c181b68b2b0f142bb84410b2a151e220854716522ed22cac595003a35fa364c15f0d9127e65ba8c728b2b11042bb8bf30a8e36242ca49f193f227c40f081df13fd27c654081e313e127e65538a7903ca27e26bfc3c51b06361c5f980171afd30761f18c1c811b023418e80ae9b130f140238bb5095a361e00f802117e5361625781b29b0700340078bf282f310e41f6846482df05bc1ff8178898b13142af4d818f9e0e044354d7f821a008c16183b09afb10a46bdc3e308b535e61ae83fb08b135de2da85b70aba2f026bac3c7176935ce213845895db1a4c32b8b7508562bb25e5c3e5070601941068bcb18fd35c60228049076135be23c800d091204342a88bba9adb160c4a646ef82420f8c14886ef19ff33fc22d4d678cda17f46b3462587de2ee4312853101da349a6b5c1a7034a09f43b744018c2a19d4309844b01820b941e0835b88020d6a653cca70c2135a62908468826f0fac09b4d6787d62bcc62b8136808f2ed40238bba8a5b0854297852d0b6535960b381969ac72eec5da80e9008f011c0864d618822104c1414bef87d632bc0b0861300fa19b40768bee9abf0a2c52e427f852209fc6284d5d87de189218ec03f00860ec2095c12903160624095831c9ab72fcc2db4d598b662fe65fc85b488af0e0c22b468d87ca116a311c4d50d1a188a2d3c12102ba0a442d3817e9aaf0a540b382809aab059c0c44d25878e0f4418c4b7395e62dcc5c64ceb85e612e467542ab85520aaa327cbd70c9e34926a9c1ff031904a60b18129030d31d62a186b2975f109463a451d8a3a0b3257dc29503111aee2768afa88130f642188381013e116435d86930812195c58b8335175e0eaa60ec11d1839190e61380ff0c85354610388629a9f1a0c2cf8b829a9b1a4c5c64c1d81ee10ac60e8c149a970d8c1c9499f8a42267a608c53118212bde1ee8c0c8c2f2bdc30b8cae9a9315f41404d47883616d26a2c43d0aab2fb42bb855b0b3215542cd4c21825630826a1c15d00f92f3607f84310a7e2f325cacb950ca61ba45eb4d4181fe2f361ee8bcc993f0f741f38864978716fc64f8465078a0f1c5e14c9f8826104414e8c9f053a16ca69fc29903152fd62238bf4970310c408e8b809a7b057462d4d3b813e10d40ba4ca587d6329257bc12115ed19362df8a728c2f185c3264d39853616da69bc53d0bfd2bde1458af6970b2e141d54d358c3e179a57ac4ff0b1d190e3218af4981714f46054c258a7a3092699c04510cf12cc0db407d823601f462d445780ca115a263c4c7098a0f521edc3d907be0f6c4334d0f894a343a698cae3157a08945464d2f895e06da155c2ab14d534b66358b7098df14f42b58c6f0b4934ae2b28b7308b134a627f8adc8ddf0ffc1fe8b008c9f193c3774d27823a3042321c6810c8534961468af69a470fcc2324d2195e62fde5fb8bd69a3f1b9436b4c0b98163022683c53b07ba1592681c15f086e05d2674c42b07c63312634c42b18d131de2158d070d3d306e674845a822f045c4a0460f8c1e314258ac0f71a05045e4298c77022e2262466c11b02ba306a08bc7f70326234458a88cd128d044608b800b022119163418645045d34761c0809f0d75346e06683869a3304743614d178862341c5784c779132214c6508942977b14ec2c646898d120bcc35384d497232df45c386108cfb046c0ae83df01f210c433e83ab0cf61a0c595860d172205f25d7c531177923361ef80f90b8210f4218819318ee098c5d78bcd02be14c45e288cc98ef05745d7c0f908622ebc5c14b158236057458a8c0116b6034463b4d1581ee344a67bccf70c05344e12d86c29a2301040574ca199422bc2687c4a30b2d3436344865a968313cc5a04b7781f210c45bb4d0b976234265888b8c9a0f1a4c5ba8c6896ef2ddc5c64d0587022c0a681c25b026d30de1338c369a032bc467fcbf10d2133f6163842099f712cc2a74cf199e2116a67cc42508b1169e5cc8af084ff09fc2d34cf7965632ba67ac3d3031933ce5788cf1851605843488b2b17c533be0b0828b18b531065798c8b0d8a102c6204ced8c9a192c30b8aef8dd62bba675c2e900091556255855499d32dcc5794ce7853616ca343c6870cc20b32672c583050132b60608cad06b9338e0ed828299c3030406c4cdf818205f266ecb87085e16325abcaf10d2a19b45ab4cdb836a132466cc0070379335e29e8af29607018c581451d8cc6188a28cc51d0a32123266ac4ad05b9334e0ae817e85df0bbc1ea4cd181fe28da667c121183133362b7840c9997180c5958673196332c40be4305874e0c12664c12102f9195613886550dc5331e30c86d0998b) (q (ReplayFast.packedGroup 6 0x367e27f88d09b3b0f0c2314d9b885633fa6c8c7d51b212e260b08b88962b047458a4d9987d630da5b4c3eb16d1365e279850c9b1f00e46c74b1987b22c62640c3eb190131fe1f58c7e86470b0419142e9857e0ba26cac4c31699363621d8d8c8eab04943aa40b7811602da6c9c03b0361327e1f58c9e835706640d54d7f824a35fa35fc3ed0d7d362e1fa8d8a9787064c5e14d33848634ca35cc3ef0d71361e2be8bea9a2f03fc68b4d83832a05e26bfc18f17a1353e0b384530afa110c2104d45853600525c2c47f08ee13622a1c54317091db63cb84ff0ed90d2e16182c7069533e61f684391769338621d846499930b0c243847707e20ec45da81090aa109de13b842098b715f42cd4c458afa1082621c0a302dd1afe21c83b08b230f7c35f458b8b160ff42c84bef8516098c5f74bff818233225fcc3fd08162f3a5fbc3eb17ee32025f6c24d09560914295854e9703001c00880b28cb3066c32c4b29834a07742418022957f01046c34a9d89522a6e02081b4952b149c0cf4a9382c2316a548c4a9151300ec0da4a8188f6143253fc15f17fd117e30f845e8b8b12642e244c98992291e02c81bc9423139c0ea49bb938a0ae44dd450389c6140a4fdc35715fd27d601c807893e31bbc43d491f96aa1e62452c04f0ec91fce27481d48f3712dc26a479980a21d9625f81ba8e8f021c067474582ba10ac0b8473386f6247a397c3d919f11c56302845c8df70fd423246bb805e0b3459b80a68d4b009c5744623896e125c31185f3805a2ba22a4c30b1675151e035852d8cc6178227ac3f5032a054a258c52b042d039e1bb8ce0811f039c047802288130f84106431b807a129c18682dc816f010405b401597da156c2de84b108120c6c2bb859b088600542da800f0042007423b80b7036a07c46b0821b13e21db2258c4b1088613d2258c4b109eb102418d848308ee1432125c72304c6092a258c5770b7a1144204831b058e2fb41e5842108ee00542da84b109ea09ec55e44b188120c6c0078477036a102418d800f003a02bc2bb85bd08a2102418d82c717da0f2c21085990a620b0c241802108ee00542ae855b07a60f142da834d06e212c44fd86a5042e086c15d8beb047a059c2968b090712362c2a485f30b2a1ca439387330de6151c39745f38eae1d1437d878d0a8e1e622cac3eb086203e46a783aa8a931c2c38487150e221bc42a3c0c10be514b60b38d6502aa018429683e30f461cf43818cf9013a2ca2296c5150e8e1ce437e8121013a037c2f88b2b0ce632b4290879a896310243b6831a88132fb42ae85bd114a102200dc00d003602ba204c1a50342003400d81a7002a102405789fa881300540d381a111fe29f420481a3034e070c5494409834e2ada18dc5bd0aee1d9418d84430a0e166a1b9cc4311fd0c6e20487650a5a16f42bb8bed078a343c00a83cf0b6a0c6c1b985490b32165c21e859486e716f42bb8bed078a151c6878015079e16d46a286bb096212cc1b946bb8b7a15dc5f683c50a8e35146878015079e16d42cb8595895e12b41b9c521072623fc18a8373152a2afc0e18a7e8637165420487650a5a2fb42ad831b188a358410a431b8b7a15dc5f683c51a1e156c1e785b50a9216642cb843d1ac212bc10d87f30026002c12688ff056609a4290807507260c6c1b98a468a5b1d945f6855d0ab616f42bb85b50a5a1aec05a89f493f729f455281df13f927d62de852d095e16543b8c771151924d612687f381d2086a296c0150b7a15dc2da859b0b2e15242598a8103e2358429689f08ecb2fb42de857717f1146e28d876513f607844f9476583c635fa28dca091512077c55644098b7a15dc0fb85b4802b16f42bb85b503ee16f42bb85b503e20052125c7230e7a2e043d140158b7a15dc2da8bed0aba00545a6824b1b061024102827d153a146c12589148a371484276855d0ab60f3c1e285770b7a134c4b687890f0e2fcc35d8549095a166418a843d0725092e2de85770b6a360c5f6826d13ea09b42de85770b6a00542768d8308122fac1028bed0aba1524257824b048e09a428c81bd0a3607743b1c0090032043a28cc0070026043a00ac5bd0aee10241028bed0ab616d42cd8597087a110c6028549016a005454887f31b221d8c3b28935126e14641c0839314212a462de84090aee166c5f685b51b06165c1028c050a9227d627a81f70a3500562de85770b36110c5f685b50812360c2cb8205180a152427a89f50faa005428d49f58b7a15dc2cd84430b6a360c05a81f713e9146e54d8a90802b15740de851b0029360e1288d8293ff007400780b689eb069427a89ff03b936463f98897013e24d2555cacd1556078c5024d8f828a01d200ac015002e2fca6c4c03b1b0f12bc0da4a9b84de2a6a4ffc01d17e51d864ff8760881310246c1c5bd15a1102620485950b7a35ae1378aae9653037c2aac5f70d3510261028555180a110c21e844108111d560c781868b2b16f42bb81f10b6915562de85770b6a07c4102827d17da16f42bb85b50b3613b41e285550a8e361c1e583d308a21d546228595003a0b1c210816d031e07f40c547558eaa1d843aa820504fa27fe10387628eab2fb42de85770b6a1d546c4820516522a046c18aaf0b7a15dc2da859b09da06940ee801d18891d566c48755188a15dc2de85b517da166c4ff8a81034a) (ReplayFast.packedGroup 6 0x28d2111c22d04462aea716c011001201d2189c037163d05360a6831300f5127e18784de8063127c1168031035906ee24b81ac800706ec00181d49bcb129c26e4dad853a00526d1c1950df52a8e3398b2b02ba2a8a16ec14f05ba144a6a9c9dd05f62b4a65bc23d15d5326621a8437132d1dd65ba869308b9155629e8de48a5b0f8c63c40db8aaa036a234c2a302ce326423483d31aa5000624a82fb000214b4166405b853a00544b485a11c5a1de402d411596222ec202dc05b078a063c092829d030e104c09480150eea023c39a800f199204523bac56f031e049414e81870826005412c86970a7632dc6648774996f228c02d8259053a10dc0c78125030e056c0b2812907c6116c349869516ea19b40b9856701da242465b8da300e6008a02dc29d002a25a42d08e2d00b636b42ff405b831e049414e8187083e16e420c841302ca04a422983f102a20f5402d877905d938b64b18bc312d5023e0ab815300aa00e40474df1834237c40db49099212134c4a94d3f824a063c69f415187e2041c0a84e2b82c20484145818293f310cc04f89f91a0538a6026802501a201aa713c49109760bf426a4e25892a1964711c2cd1c4319743134e1f829601d260fc3f1183d012e1f7804a96e318343718b709c3b065408b44f789ee0772563cabb1516087c5634e0d8c061b5c5d88b7d01da3832587caf1161e2df270dc5bf02f116ee2bb843d0b76166270cc0f70d81385e213838108b938562238427197136de0928191031536ae17d82cc9a2b046c68a4b99995e2e646be4245848a0922656c42b08b52f9e05a8be6951f03e436046758ce62cac65643b98c2a2a3c33a83b906bd368e1fb8da29acf098c6b3408d873a0232527c3e7149d1896131862488030de42004cfd994616da641c4291b6e379a487c063121d2c065c98c828c330484580435d818218641ae44098706102248dc2a119811fa63f4806512350eb61d68cfc87470b1c161835087430e8c1d0821697f314c435943ff87ca046c1488cff17f20ffc5804cfd98fa0d4260cc3e318310db61e7836c82ab0fdc692815499f70e7c67e424599f60912365c0c106f61b2a6bcc1a71b5501c60388b1c9833109460c4cb1961e163a612c265184930463398b2b0816101c65842db85b60ec2592c38300ca2c92065cd5d177203b460840c7818e032a662c65d0d5132b60608cad077e0d7a551c321018232c2547c615165619d43488d7893bf277c54781c115451d162158cc50e89384e26384d8992b0f8c6cd401f96923254011400d801a007c0864e1184c6359c577468f85b60eda316c1e114a51676347862c8a0b14142ce40eb820203aa707c15d02e938362988b5880fb03b403e4e0b834e069413e4e09882216ca66ec56f19b9381e25684ab1769381629e8cba8cef00fc08746198cee18640be4e0397622dbc61c4e01886e13fc6f9860b0b1d37fe0988c689bfb14c41da4bcf85162f3a684cd091a0537ee23d850a8d9f1b3c5d98d7c9bf312142854b0582362c140be4df78a7617fa2a1c42f0a851b665ed86d90dd12f3e2148bce98670f9c6194df587ba14ec61a49e7813e279a075c16901d537ce21a80a302e937c623b80229bdf153416c83b685af02740ba404b85ae1b9c18e8d710095300e2178c029b3b10ec1c48d9d0ab137b61c484629adf007c6b74deb85b233e26f4c56917f5379e214845a9bcb10a4695c3e31a55378e1dd856496bf0ec45af8bba9bc3182c0ba4ccb81820c846658174885b0b2c1ee842d0751377e2198af49bbb0d942f34db587e60e2c227433386ee0cca19bcdb5066d2d661f68b589087210c6d6896885db0b141764ddb8afa0a0c0ed850c9bb301945b44dd787da0c745f24dd58bca176a6dac2c90a6233e22a1c0fb0a85133e2198db4877b196402784ce86b30c84339840d077a0d626e9c4790912154232ac6551741374623b84870aa1210e6d6853f1359133626681bc8f9b11fc243855f1969135e23b847f09ad0b8642180670f99012602482e09b9f0c4426f4d2f808a34ba49ac935048d3736074821897cb0fb45ac8be50d7d0b7618586e705b9372e27981dc9b7716f46dd436b8b7e0a5c1b584649b93098c6e44db38b7e36ca601c3dd1805372613088429b8f11cc24085509b8b11cc240854e9b870f741f5886e9b8315bc2b589189b7f12cc54d4dbd8236337a666c4ab095a0eda637c44b199913065c5891284a70dd46b9419f84ba31ba036c25304ae067c260806c95df184c5774dbb8aee166a065c0cb004536e614b84689b6f2c3c5d04db58ade2bd26d9c2970575320e1478c828b1314ec27f85889b630a5c64c433589fe028419a4daf84c6349a655c31919560c5a1b5c3c519310bae1b5836f05d60e5a591c4510b062c8c141413b80ca04ea48ec7ed00ca24726d6c53b0a7a25826d5c1a104890df61be880a983314fc1d543af8b3a0fbc1d741518dce054256bc11b18312ae655c8a58959b299456f846115ad2b0e27f897c95732b0c2308ac8955b2b34556826f157132d6162839f07a91cde45784d31121048e5a684a3150103ae107812301d51cd61e28cb488df015401b807884e31ba4329827080df1cd439b802280db173c237400180da00040374da98a7a2dfa666c1611999369e12682450a56086a6d2c74d0e9e008a6d1c12700e205426d0c29f1aa9)))) (q (q (ReplayFast.packedGroup 6 0x326e732878c8db72bcc36d8c70988b362c72e4aa7852e2a9c2df8db89767085c6024b85889a0b1c1cf843d18892bd6161843f176a2bd467d49e381f21cb24e0c6930d1921960b38afa87770e4c4f143b9885605741bd80c1077219d41dd46ed81da2c42129c2530e790c561fb82c3058a2e1418a464d88a239aa129c64d08561e741f1825310ca1bb45d98e6308b12196466874b1b5a2f5c3df42538f3a19340af87b90ade094c3cb89c119361ee2129c3e30586094c432869293831c8c2ff89c1087e399a64dce5b1bee1e8a4e0cb8d13821a4a466c3e319e119363d6848708ee1cf44668d8b0f723844733854f16fa1b5c5c98bd70c9a1efa466c73d04da003c01087231cc21ee472e85c119361e8c08787bf01f223343a58299051a28ea730c73d058629fc3d186bf19f2394607685311cc1326e21e844d17863942326c1950c99270621b82c3058e2dd45c381751936163a432cb8716ea10ac0af856f1a0621942c78331138139ae6d68e509cd30a743aa475d8f1e134c3ae4e678f4614ec3dc4e658a761e42731c37b0e05398621b8bb11cbf18343718ba09cbb0b0c00780210d7e33e42a5810c943f030450f4e518aee394272dc43f1991317635f8d3319f12da62988b68958f16345c38c5c8c0b0274302422184422b1a054c2990ea900ae2b784371a062ec42c7802b010202a459ecb3d142139660b08b9c9caf15f467d454387be150a66ecd070a7633743634e5587e20ec267dc45302ce33ea203c3e3080d384621c8cc89ae302744f44cd599aa2912372c6e50c05105620b841507a9164629d85909927207c47e80c1134d30c618e8cc297b30fac1328bd8980f10ec2274bfd84d229b25aacbfd0a76324a536c109180d295e1038a568f8f30fc6184117822e1f1c4a347d18c5e0f1c5e847c7832624f46c58853023a1f4208bc9470f8e23446c5811707da35c421e88531266185c5aa89391c5e25223e8cc2311fd1f1e4a38d8b128e35144a488d1128e17040bc893d17e217e43e88a6d0f8e36865c1881494db0a4449e89470b8229b45f885f9199e3294149884a8fa3208c65287d09ae315ec08b42f5823a320417a8c7e996f072463f4c9b89f6326a528ca511c2d2c4604f8e17162205ba5aac11b1c2124fe5aa88a481cf0ddc073493d927e24f265ac0cd1b412d565aa86a4927f22641c6893f016a1fdc04f89e8830703040c14c1d8876368a433cd7110cd16460ae859082ff05746348b6d02fd29465888d3a948314ac65b49d794a2073452047f58fea01944eb4be984b63072321c53f04ba190a322cc2701fe19125b7cb6f17d111b6014846c825b005c010812d19690eee0be869107761162729c039022530de1f2811d186d1f361f88453024a34fc0a887cd0189394600e802102da33ea727c2a9002939366c288010b2d392e0c988d0951f10c45474ccb886a332a5ecc15d02362f626efc68b0a2d375e1f88bb4908304c40e888409a8f0724525462d806e330a0a1c4fb0c5a29145bc8a9d1b7e298c6a38a59056a29aa02bc057028601d254ac0e315292de65bc89e899ab18b4532403d807a3352529ca5303be29126b3c2411b091f2e2ec86290cb11f0e3e580a101461f0a3e5c7cb013a20a26a3c56114d12de653281e314a52bd62b48b788e2b2cc41da460b9812182c5d84671823a359a304c42b02be027438a435f832a09a46d9418382420a440c1433585ca0de41af432186420cd22c5c43715e9101e29d8bae866f182430686710dc6163c2c58407066d33f66f9840b1bbd2a8e0b38420938f102c0ba46e79a8e33f22f8c09f08720fb469d86070bfa04d407686e71bae271a073c09f154617c4073404b8216012a724c43101f205c2723c5c108cd18be0c9862e866710d404f8332830b107c0c24de38882108222ec60b18c905a613e828302d212c206dc0db08b9332e0ae809f06ee332a6d5c5210b6933d608c8de304b2054a565c5531595131e0928cf4860f12a4709415787aa0c1c0ab446d892a36aa1e8c1670b060a8c1414003897e13a400143cd8c520d4c596846d0d310f261e683c307a20f24263830709b52c160ae80c11609391615280cd0b72106c20f836f07a206322bdc54b0882170436a8cf90b2e1664256833f0af61432721c3e5171a1a54720c5fd162938fe06881349c7b0e4c5dc83949c7700b471cc4e7010202ac71acb3d03a9100671b8e34850f069c0d28286830710040c14e359c6a236a71bc53d0a7e23ca59bcb37015538d629d88d49bf711c46fd4dc59b8a31f2635c53b16fa31ac6014e3380c62732718cac9151a06fc54f4a838016086a112cae30ac22b6a110c225044208ac53e4225950608945584e2f852e005261ec4311879385624d81e50be52bee0c98afa9bdb13fc4a04809887637b2142c809050937960518d7389fe2822138c575051a081c1388bd699e310ac67841598ade056267ac19107ea36dc04781868cab15bc32a4c71823a31c25f2cadf151a2d160f08aae957733d42dc46e788721b9c5f2486586ea35cc70a86908d0f0af43434809852607723f4cb450d310b8617087e900d2018c40442e185c22192545c32b05f20b32515c3471b2d0e161ab838480bf29741378a5280bb017c0de805d07a9247e1868de4835b247c0d64a258022002403c422384462894545822714f9088e1118a2b044a) (ReplayFast.packedGroup 6 0x4bc2d685ab0e2e15fc2bb841108a20f7c1f686d50e1e132c2388e0707f604dc6c682d905dd04de07b85ad0aee19d421a8c150c0e17f409b83eb04ca30e45e188ee826f0d8420a8119026d19d6290899087f710441ef83ed025e15dc2bf870f0996381c23885ab026a16b428a87170ad211441aa872d16ce0d641778bc307f50bbe1f6841b082e10445848351063a043400980e505dd0fee475835d10210d660af843506b2180c60a435d8236057c33a835d0c060fec60a472d88e2105c2088047176a004c07282d505dd132e20885771ade278c2d6857f0aa22f0402384cb01ca10521efc71702be15dc5e183df013623ca1efc3df187a390430341358e2e1c6c2d5857708220dc409a872d0daa113c1eb83f30e460de44c5472d8aee26c2394c09b11ed04d638d85ab0aee04d4392c521134504de1328136826b0dc438b84110daa113c1e183d706e2057c07b857708362f0c39189a506d202ec47d811b02fa18443098b750bfa05bc06b81348e47057c60688148e371c5c2bb858317d225f2351c42b0d451c5e2bb89688df7064437d47118e221a4a389c1f1155d1c461f8870a8e1f0fb45af470d87e22d7a385c4370ad210445ba8b8702e6315c2c64705971225d2381c11119a11bf666284d48ddb125c0e184bb09a905260a48e5285f70bec37646f7914603e44b043858a7624ba089c14502250cae06a832b0709167625f87990b3a145a33cc383130118f63368c5484f313a4452863d03a909de13c82768b13009406b806a870b162417c8b350cf20e12087c0e9021d1bd617b847c8de7059c672442d8a7610b2378c96303522492376c0291c49000601480008db70e044fc467d87d22c9223ec03508f919361ec87808c930fac638432188660c822d4ce2f0c99109e2138d048b13126454542cf89420b3a2afc1930fa1089e1138a948a3b13b45db43bf885632621a5c34b00dd01b61df806c875f11041d74359888e0d6226ec4330b1105ae0b58b22859f00d416744d7972232ba23fc15d05ad11f6250851d035508fe022823f03610b6e21f82da88b30e4467083948123069409480911652005c064812a877727640e08a8486eb0dd44094091834a002400e809102550ed60d981b108e600240ee43ad89361a92190c37706410e7e4838887120220f4627890c86bf11d423e425395f20f4c5df423d8a423912096c2a50a4203343738e450b522aea067c18f0c2e23da04dc20705160584090825b1c320ff432440778862026c07e817080df1cf403b806f0f3a1a7c3488b2b02ba2ffc381407780ee1eb2058c43f075901de243807708ee02c42a882c30a9e1afc11e8e5b00de1cf40ae8aa70f722f243df40b180ee1ee43ce806f0162005c0bd801d019e14ec09685bf143e1c0a096c79d00de094c058853b002e05ec00e80cf07e61134243847f0abe04b40ca8a1901821c0a129c2c319f201bc39e815d00ee396c243802104a606541cf87a517921e9c14b836b06be2eca1cfc73d1cb61e74037807704a6111c1cc83dd073e0b941da81210d0a0f0433d8613184e31443bd835f0f810ed603780770e7a094c29d819514d10e7e1ee815d0f22317c3b9835f17921e4a129c2c319f2094c3888c9b0f1a19f437b4253858633e473380b10f72003c1618cf90042043c26b8723023603e45ad8a3d05f628fa058c2c319f21e8a03bc06f00ee1bbc72d8e2f0f7d01de03b8e5b0afa01bc3d6843d1b16166472e87230e7a1c0c298867d0f4501de2e087ad1cb601bc71786ef0f7d01be129878900de01dc1dd874b01621ce438d8cfb0f3e03e4163839f1a9e1e541f58c710bf62dd4621876681630eec037873900ee1c6c3d780b117a61e7a058c45900de01dc1dd871b04c61ce43a581670586003c00e829517a206241e386fd13c636bc1da8bb5087e30143ca80b1046a279a22cc06f00ee0eec38d82630566108e15c8ac887771d2c03b83bb02320f1c0b38b85052a2bec2118e670e7a1e8c3918263188d108e1618cf91b5e278a1ddc74b03262f4203bc74b1afe396a037c74b04a601bc6bf878880df094c03780770e1e1dfc5e586f484970474342407780ee01bc15c84550f3a11fc23b84dd0eba0e547318ae6841b2ed412183b080ef0a541618bd11aaa0f1c03b8cfb13c636bc60d8bb480ef0a546aa806f00ee306c72b4077802e003c03b84550f3a11fc23b81f509ba08343ae83951cc606d44ef420d8eae1c2c5ab875e80df092c106853107c61e74161806f07de2ee41da8bb501da108c1dd84590d2a17f439643bb86f60dd437c406f8f3a398c125800f0042007400b83bb00de1bcc2128b030e510eee1258b8d0d2a17f46d08b8d0d2a17f42158b8316061d5a125c20d0db611543ce800f058e0e7c010801d0de20dec12587170a761cbc39286931a9e195c38980b1021e1c14199809f074e0eea125c53105860fbc5dc83b50e0a1bb4389420d8db60f8c3ce824b07de2ebc382842b0de20dec10686930cae2e1c3868cfb0e4a0c8457a87129b5f0b0c60d83b1047a07bc13e4c1b83de35825d7c3ef07c60b0c60d8baf0761306e0768dae975f108c60d49e38586003c010810d1ba20ed23c0c0f9175d1b6e129870f0db61e044f182530f022bc434a85fd0e1e1cb61f18c708db71c3c1f182c307de1cb45c686950cda17f436d4e5b84a61e2267dc4411cad)) (q (ReplayFast.packedGroup 6 0xfee1fd84a5118222245ec883f032a10dc12e853d0982386c6a089108983370436c8918894b2e2c43d8b8b04ba14f41038645118610e421b8c0b172a0fac4658133105d0f561ea890687b70f6c09a83fb922e185c46443db917e242c5cc890087ab249c26088c4877b1f9c3f787e517161f721dcc56d09ca163a1b0c6931c2d0d660768648821f04440878246869b141c1a842e3970e19942c6831f0a620d4416f824c85470a8c37942d9893200bc1664223892e073c5744219809e0704035421588e22a020b9c1c901f504ee04081c103be09e207dc0250779033e25484d88137110c1a6407d88561dd40b740478a9a2eea006c09b00fa03ec09d8047013603ec067813b001a107c096817307a900360b9813b019e03ec03e809b001a0f54023c43707d60994605400d801a160c20f829b01f615fc10a804707a616dc15c818903de017a023c187031a0ae40f78414801b00342d581ff01f60a6c2bf8583042a1052006c41f05362bf40c683c70b0615fc10c800d00de2e940b9813b019e01f404d80fb02be10dc2bb841104462d7c02380ed0a620b8a111c29b0222154c11184b5095207c46c98d2502be01ec1ed82e113b6274c13789d482e72f0c09d80cf00fa026c07d815f086e0b640b942d599f237ac16a839082e715fc2bb84110e1e0ee209dc0cf01f6026c09d817306b2026c09d80cf02e6215c29d80fb0aee154c14d85bf17862b94145883282e7026c03e80fb019e04ec08886f702e50cd62bf8581174a356a0b9c361066a342c0b9436198d6215a19ac29b0b7e2f0c53f8a3b0516235209dc0cf01f601f404d857f0aee104409d833507d6258c5e1870f11b203b453c8e02866b04ec067807d013603ec42c8bc31c1a2cac1fd413b819e216c04d80fb027604dc46c400d8ef2026c07d8d37013603ec0678335013603ec067800d00fa0a6c0d28479034e15fc2bb80f70aa214f41b043358e322f0c5c5870682e7216453f895e82772f0c067807d013603ec0af84370822216c4b18b8d0d261a545ba8b870cce17f40b98ba101da1bdc19a83ef12a61ff41c1813a882f057c21b8de116f9017e02f8a54882b2b446b58abc87b70f6c62f43fb995e20ca1efc26315910f565c58d37106d0ee62bb8b8b0aa609ac71b83b90c8620d21dcc0f704ca28c21b0ca39145209bc516435d920a22fc2c8883c86b321646fb8856819f026c03e80fb0ad2033c60b80cf082204cc0af857f0aee0d643868360819f1044099896302be15dc067835c86c32bdc4d4435d908617fa1acc43701da182a19ac70b1a990bbe0048c8685c7397c0b942d981da05cc30686e3181103ee04d85831ada0b6407d897685b3160c6b6807d013610445e1813311be2f64430422f823a344a067c7110d3d01f604d8583019e01f444d88a9026b0f8c29e86cf197501f609a80cf114201f45cc809a826b01f45c5809a80fb107c03e8e69019e026c43e8d37110101f6067807d0136209469b882a819f01f404d8583082216fc5e18da3104220945c5882680fb160c09a889b019e22845e1887d02c216fc1f5812f013615dc1358263051601f444f853b159501f62bf8577082201f43874135819e04d45e188b8826b033c04d8583026a22045c588a8826b15dc09a8553013614f42df8ae2826b04d42c1887f0b7e15fc20885770e1e37345d34135882215dc2bf870f01da026c13283eb1872167c3688e04819f026c09a80cf0852104408e82631afa1f4c34a84570ce20fbc44e413782c22f3a09ac09b01f714f46f440cf825e026c2bf85770b0604442a9821504d603ec29e8265019e2acc10388a681f7026c2b4889f04c614ec34b40cf84ca03ec29f8a30813715dc45d841f013639a40678717013615dc2c18569026e16fc09a41378aee160c2b484111b4604d2099c5bf1b45033e2bb80cf11f5039625384a51769033e04d871719d215fc2bb85830ad210440ae8c69187a03b438687048137026c09980e50e2e096c2bb8583085603dc5c686c30d26046c5ba8c1511c1026e099871701ca15dc2c1809b0e5225e204dc0cf02661c5c07285bf01ee15dc2c1856907d6099414d85b7045e057408d8c390bf22cac0be80bb0dce04dc66f809b100d08be13283eb01ee16042bb85830e9a1d3c47087e317e6057c1038b150c8617ec4798b750c7e34ec11788eb0a6237aa099c0e5178615dc38b8e43136103962bb8874819f160c2bf8215019e039438b85770b0635442d58abc819f160c2bb897d0b061c5c09985ab019e15fc10a8a56826b25e45c488f6819f15dc2c18135019e25e209ac5af083e1d5428a85770b0604d416c82e301fe23cc1dc899e85c715dc17182ef18d223ca177c5770b060b8c1f182ef0d9225f2177cc691c6d0b8e303867f183226b216cc807102a0f6439141358afe15dc2c1856908221c340768135100e2e243f141358a2a15dc2c18569026a148409bc971171223ba09ac42b06f60ee4470815f07c632ca099c5ab0822368c2bb887501cb15dc2c1897d0aee1c6c09b8819026e15dc38d8725026e15dc38d815f07d61c5c60689ab04ca04d407b812f0b5e145420f856906b20d744cb88f701ca0f1c1f7818d131202ec0328335185a04ca072c5ad0b5e14542bf85770836105c208845116be132c70382d906a2025418e816f021a180c0728afd0ce60f5405d82e2826f) (q (ReplayFast.packedGroup 6 0x1632383c09f15da385a143c28714dd1c1642f8b9510b11bee1b4806e8de735747288bb88dcf2cfc2854447888e32e2372c0a310191b663fd8b9510051b0e66789768ceb07bc5574655972a25921d5cd2d07550a962248c5102422c9a11ec2a5047a04a4037812a847b0a9411e80cd07a6062a30aca2114be0e9c534414b829629aa2fdc52100de2e922fccab1152e0944560446381da2fe21bcc053124d0d6e07f8c74805709d40f1802a85c3111c1f58ca506f20b942fc867306b6092a073c3fd05ad025645b82e101ce118c6bf8095132610d440a809f1c2e1a4c5ba8e0f11e10b8617080e71b1626a22e8c3e701f90b862e889ad01ce118c6bf82e08ba3039c2e889a90b7e118c1b582971b7207c46b045d1832a26a2231c5d108c636b44d780e71b1626a4625897288c725cc07385d1012a264c2318bc3135e057c0928435172a2f5c4b086e904d22dd427a881501da304a2fac2990411174604a899301ce174440a897311e217ec6c585f48bf725cc04f89ad09cb139468145f5973626a22e8c67508c6039c04a8993102a23c44d78ccb026616fc4ce8411053636aa231c095135a20544c98973013e340c5ba86931c2e26a2073c8b70caa17ec04a899301ce064c2af8815013e26b44c9850f016a37b44f640e790de118c2fd85c1087a02544c9881511e2248c03180e7133a36d42e8446391e226b440a80951326027c23185fb012a16fc36c42e185c223c206cc6150bea036232ac6550d8617ec2e08193012a264c40a809f016a27ba361c65512e61b0c33acd45135d19562fd8655135a02544c986e5102a25cc04f86748dcb2f0c4d74655812a264c40a8973135a027c32a8d028db3264c28780b51bda285a2fdc5fb116d1b5e17583928bf721bc2fd89a88d9f280415b8a0a8d93106c20e82808d832e1c5ba8cfc8c2f103c0c0c41b0b3105660af8df2812b056436086170d8202540c0838d02b223c45e88119130a21bc61189228d8302540c0815908761b042c3857d0b82173c2cd8815068a045c4f7809d116d1b0645b80950302056421d836b08c5199621b847f0a7a2dc22e8c07b13b906060c08159012a06542e08815087615f42cc8531161221bc6ec8984830322dc04a819302b206044788463935a0b8663689ae8303064c0ca82970b0616fc2d98b09078a36344788c9f102a3724170886f160a26720acc9730cca025421d815907ea065440a8463116e1e843d189af071226740c088f1024a2e544b0860b015209a40474159812a1994360838d130a22dc43789af14d617044d68c8f12c2205403289cd02b21742360c09503261b04361cccf11e11b0633289ae8d2f027433ac6e51a05199604a88b70b7e10ec0998b09102a16fc5e1886f11e226140328665135a2da42dd4665902a21bc4c2806517b227744b0815907bd195632a8602812b0ca404a89a88c170a646db45618ac229722c7c2b9055a2b422b0c2af14d5025604a88b685c704a4062818a812b199430589930cea1a5c092818f053a062c734841d082636b40af842b088a26b42b7869f1a6e2fec349805b16ea2e1c1348d031762163c52c89b9012a03b427d8561029e0b8c1a8830d14c51a5e305869f0d22195659586548ceb182c62589ae8ccb182c437881508562e343498b750ca6250232accaf11e1194e0af82d68c7f0adc52e460b916e25cc305863f132519161b7806e8c7f35fc31f88f10242205429680bb018226bc4ce8325864a1484651891a8c7f35fc64a88f08c2f35fc4784613941618467168c288c1722dc43785fb971a1a542fe8923186e20520b7c09d02dd17461318a588b9f10f472344d389a62b1a2e6c1a5034e2d1a297c6bf06821b521d0c453042e084c1d0852f15450e1629e8384839f277454681cf15b516be5058adf03c62aba1b3c2c5058e0d9c037420f841e2d0a2d5c08b16c6164627b859a83bb022c0ee456d82ba046c5b78e488aa30e746f1453f9b16216a29cc26514b104ae062812a8a3f033403743b788820eda283c867176913ae1478a8e8033006400580ae89cb2c0430144cb83522312260c28d16a91296120880087f7147c2ae891a87b70f6c4eb8a4a87b70f6c52d81bf14910f6e0e181c714850f5652c89cd03a2298a1dec109029d0d760b3828284e70f8c65d4257808a373423a81b6844f2b045438227045608a45678b331465089e5608a87043e2ad2105c91d108d08263aa84130df50566134807a80e3049c03840fd84ba3182029c8c700a62452042cb7304c632040778c7f009a17342e885cf0c56089c32c825480a7161c0bd8b99111e0d7421b87590eb60a2c029892101fa1b04422810909ae14c465780850c220814329815881fb1d6c3ac8437051605842b7812101da135c29885330a7203f436285f90c061b5c2c78caf0c22184c329864b02b209cc102820909ce0214422826318fe320407a8d0304ae020402784bb174503f65958651152605644228205010b09a41244053886e0a2c0b0856f0242112c1cc83dd0a7631ac5be8ac70caa03f407886d70dc2082c595865118de1a143408e2b04e613ac042805309720ea424a8ba286bb0d741ed83d486bb0fec45f890b110e24040b08121051612941ae890516aa2434099843b12060ef469d8b6d19a5129648588bf120205842528bc9121912961f68439117e24040998bef1079) (ReplayFast.packedGroup 6 0x79438d87f8816303a4048812f011a03dc51b80b105de325c505809d021a206a073c0e7151902c6177811102f21b543928371151a325c50582b303ca077c55c8adf155e08ac287833909e602c4571408d81d202442e1812f011a044404a855301f2210c51a408d825e02341778c970e4a0ae4289837107da10e452289e903ca294c56684f31c0e142a046c72507da10e42268b5916be371c294852b18fa023428d82b5055e07ac13185f883d3381c373418585de325a086cc8f1031039e0d487ea812304340ae8091042603a40c280e70ff5061608682b10425043604880e9021a1b9405a81e9030a0a7c46b8767012a110422e84cb13e50a7e04880e90dca02d40c282131afe0a7c4a5828d0532281214fc09101d21b9405a8775012206146bf81e9042603a4220845d172a0a7c489410d830a0244109810d0fbe35fc36c410d8122258c0748213012206140f48231013a110c0868b950ece237404a857d07e2117446281a9137e1a3c4f943378d1e2802086c1e908860614048821301d204946bf8b950ece02541f8810708ba244c086829f835227ca118c18f11e907a6048821301d208c41df8091030a084c0f4829f11ed07a6109856b012203a411886e5030a14fc46b88e709fe162c36f863b118a06a40f442318122084c19b87fb10321d7c148818501220cdc3fd823110310cde0c28091042603a41d5829f066e23da14fcd7f053d0eae07481850122084c1d580910462130446b42318122084c074853f0ece08c404a453f81221302118c53d01fa097463283e70dba238c3208d5d01da132c11843bf8dca0efc0ae860e88bb0fc459788671bad0eae332870e830b0244438410d88a61a3c66181848123084c0748091021a14fc22e85c11b161c0c2e08d8b087a0fb46c687cf10da02740608a0b18622872086c091075604342e8860a8c5f13fc219460b832a02d46b887fc8ba306541fa8809071a04340ae89530ffa060c4ad410d821a0cdc40e43ab90b621d433287ce812302442e08d8b07561ca441943ab8756024222ec5c11b161f0c05a8a0a8757362c1d5809514f22f321d5cd8b07da18bc41c409188ba02441d585d112d2154c28788431a52255a2e8c0910ee90eae04883ab032a0e3404a8431108625a41ee856b12122b1a1d5c09507561c5a048c1950872360c39285d1016a143c048860b11b102460928d7f02a2146c15780908c1717442878e110e2e02d43058de511d1182e0ca8439024a054437145d1820e174470888d90ef202a43058163018917460838195071a38442e8871791f635fc38b45d18dc6174447246e3832a04946bf8b950f0e1dda263c87509fe21aa22ec45d0a1e1f0c05a88751ae621aa22ec85b107221d40c9838d10d20f9c53c8c60866f0574073cbf10c32180c07342e388ba11fa109c0e9042626cc43b896b0eea25ac0ca8d8b07ea0cdc40f89b508fe0b8c4cd847f0c1a1b8c30184370a260dc4404817b134e324c29e8c110b190cde04e881e85c713fc19b421392d6084c47c88731afe0b8c3bd809485c7084c43988f9031e04943d987b1098e1104171408f811e062a263c8f910e613066bf84c084271dd4263821310ed0b8e0a88776842723f46c584391c22360c0ca812502a20a6409482e3056a084c0d08dd30441131e43b8d7f11f903a626380e9128a24c4158c29104ba0aae15882ab0c7d1c3e38789648563296456482b11581131e3ad84c68c330a4430c44c79292251c63680e887bf01641ed420996023832086c2910ebd03a6104878107be24c4104878107be23d4104878107be03dc09784c704b615f414a8167050209ac0978a2f02222bac52080e9090204341d780390fea24ea3c1c12f0f050f7e2e0812f04d60f7a31fc63f15a11e3615a8789856629aa3c0c78104111c1638289b08f07025408880f9146d1e064998705128d1dfe5eb86710dd51c1612d80f70a7a349a104c2090eb61c123bbc29905c5131e26389448ec30f1c2588d628eb7161c08b4729832629aa104c2090e0b251442888cf1afe131e49b815f0eb508264a3870511a2065449e82f116d60a641048129056a084c1b984df098e1d8455b470590aa20c442481930ba224f2260c7050152104c0b187770e5202543bd829f075613044a543ab886e03fc1d5477b92f6190c4b347778f061ec45ca87768eeb1d9c04a47058e0a21ca381c70301291dce21b8b7e8ecf09745e6475f886e36a23aec5310a76307c04a475b926209c449b470785921c1a372c09d0dc91a3e05a843f0119136621f8c1e81cb039426c451f821610fc34744c79b6e147c26343ab87ba14ec1d5475992ae332c4ad4757972a21823a7c06500ce20fa3a6c2b914b91cbe2488502869b110c1a6432b80520caa396c1c91c4d095e11c82568447009c11142d986620b62083c3f1020d17c619485f08e53063c3e642f587d60bd2219c32917cd0cde219833682af0fdc0ab401f9c16007a125c3eb049511fe21b847e83070f9c0c1459d86ae1672230c46115b51c965978c5c850f308414342db82160b6a391c2c5058e191238dc33f15bd0cd619a8d588e331ff440f8b9510091c5e5ca897c88c3118456a47118a622c4a083c10705b51c3e63689668e1b23645f488388cab17ec48d429f8caa25e2143c167053e0a1a385ce1716222944383869301da102c1648b871bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x90454489dc84832a745058ae100620ca401283070952138c0f58a9f036a2f5447f8b31033612fc02281c515a628dc56482bd093209041198ae305632af4155c0330a4e343210ccadf15c200c41948a8d043227741588a0b005a0aac183ce39155d0b6659e80aa855700c45708adf04320aac4ee42b1951a126c19482ab155e0ac424d846f05e20c345698503006a197c16642ab951a126c271832903de07ac50e8a9f097e373c56c850306ae377c3584219951a126c570803105562abc10c849b065207d4158ca1d161618dc2ea85028557126c0f58219953e070449f403d85ee00f416641bb8dea2b4a0b9c7991bba029a0a0c3110a7d02b6012807f1c52375405340a5849e2b22031cd5308da00f6662879a806302b40188d89015a02d450584c1151a018c56c803d014a2b6c44c81df155e07bc50e80d30a562b4c2568ca915c22c341ab87d8814b018c56c803d05e22a340568031016a282c26084a30636365c5698aaf03be0292087c9fb0b550296250832d084500f601880b5141600f445840638fb602b4546850f00620aac22a839706162b4c05a8a0b1132077c0508aaf1b2e12ac35c8ae3132629ac1d38a370072051408785191c3d00c605689dd00622afc505806315b2050418b847c80c702b401884af0a1e1434277806300922fac5974063815a00c42578ca9055611541c9850d09e20bac18782f1042a033c56d8abf1416277465583f71132018c0b982b080c702b40188abf14161f0c4ee80a100c6222a018c9dd015a0aac546803115b202d450584c106fa0bc40528ad309421742018c9dd151a009c05680b514160c3c17880a515a612841b181df04322d4c55784ab094607bc5718adb039e287471485db0c3a06ec018821d1a622bac51b414196762b4c19682f9115902b656f80b51416132c05a8a0b15be0aac22a80ad0a5e2b6c2488141151a00ec2a48ad3005e0cc4398888b02960bc416c81e315122abc25981eb15c6165c54f88b3097613f42998686829701ec03c8059153e071c0a5414185561154056852f15b602d45058adf03ca0c1c178848106160b6456940ad815a02d450589dd15be050450e80d10fae0cc423ecb3115a505064ee814115b611f40e482b088fb0c3c1788adf02822b6c24882ab08aa352c570879b0d4e1a2c25b84e307260d5428b430f85560c1e22a8396828302b44ee80b514162b7c15589c3138a07d42948a9f06120c3c56983310fae222c03181c514d620a45648141060d02b605a8a0b13ba2b7c1558529016a282c56f82f1015a11f456944cb89962b6226ac49715b22874570835715fe1af435584d5039a38b40a5c14b1591135625b84d505e228922e5c59d143914be188839686fb0df4253c3810cf10dd61ba880e865f07040f58a9e85bb07dc57040a5951a282c4ee8025095a0bc410c80a501ae2b641b18309092e2b6a10cca8d03be365c55740a5941613045468025014a179c2f185dd06a60b7450e81f504322a7a16ecd97155e2a345058e29161607041778ae0815b2a340f289dd004a0bc41558455015a2b641848adb039e088c31085e905ba28746a5862315c102b654681e50936277401280d7065e14bc0568ae10bce187c57481cf094e172a16cc2d90cc21adc24c82ab08aa108c397807f15c2352c50e452b81a614aa211c02f166e0b3218bc2c902460c5a1b1c4c1055611541b18adb0446186c31083530bd20b7450e8d4b03de2b843f98aae86c7130415584550946365c5578363014a179c30f86a503822d8454f436381a20e4c50e83630845174606b832d0d7511f654689dd005e0cc416c81e508fa198c0e085eb153e0b742d5c1f51439166e17b82cc8a7f130c633437d86fa203a295c2f70a5514e60fe8a1c8a5f02b459c85028a570cb424a86ba8983020403f84c08a5311541cb8ad901ae0cbc407403d865e0cb456f803d15a5132e19788b0898319d450e4481865e0cc456c845d86162b4a155c2ab11710ac60fa8a9e85570aac15880b50b0e10f42be85991416045c2cd84ab1b2e2abc0ef8a8d1ace34cc5448ac9146e27740988da30f85108e0fa8ae102762a7a1dfc7db115e019441642dd80fe034405242ab85ba1ca445c425184a22af2034c7ff00d21f9a12dc25b05550eae0ef8a0a867302c447f42ef83ee2a7a16ec2dd1172065453542dd910622ac416828b04c60aaa158c50f15be226445884ff117509960fb8e30842711d4240850a82ef10c460186830cfe183436e817708162ef20c2c0190ced039e1fa80e681ef347c63240e98d7e0fb421c82dc81cf049463140b198b62b7c2d58b448123039c0588091025e03a407b82ef192e282c04e87fc81ef1e0c10987fb013a282c05a8d5d0561039e058808d012203a409780f7146e044422082ef192e282c04e818504ca2b2419c8d2f01cd0ce662d85970b36200c59984f7054e10520c2ca0b088227140bc86d507da1c9454681e503be2b7c5578e071b2e372c19c857d0aa209ec1598423043e2af2058c0b1011a17044b1410d82862992058c091056a0ae429c408d81620244046878301d204bc08687fb013a282c05a82b1030a3572158c7fb025e254403289dd053f00dc64280ae821b1b543928a8d04260bbc64b8a0b03ca077c0868adf155e33e4115c4f318f9084e3928a8d0daa1afc0868a0b0a5e02d2086c09d0146) (ReplayFast.packedGroup 6 0x105412b8a368227034c546832903ee2a7c0898ad90e5a1aa432e830682270ca41a0810f85f62b4a069c1f7153e070c0fb8a9f097607c455781e109ce1fa429c408195be000c01884c300c62a7c0288a0b021e319c069800303e22abc0f1808100620ca401282d8821f00c40018063153e01445058adf06522a340f280f31c762aba079c1f10005034e4ee8141061a0d3a055c08103c602aa056c32903ca385431085e906161c4a028c4c315be0ca454e8a8d03e22abc27381e101a609940e089dd03fa287402880830d3218cc05680350291034e54e8a8d03e22abc0f084c303fa28741e6861b075a06ac4ee80ad923e2b4a031c1f7000700c41948ae10006018c6c489dd015a2b6c0698a9f0392038c50584c1004a0bec4528ad30c4e0cfc2f28ad901ae029a071c4b713ba0ca41a38ad31aa6125437e846c81a702b456d800300c636244ee803106522afc5988a0b15a6354c26084950d7603442d540ad8006018c6c489dd095e2b840188329153a2f5450581b516621304012804515a628dc15e80ad155e067427480d3153e12fc02780e10c4e22940e28ac91ace08cc5718abd093a0aaa070c19d057a18c432e85c703ae00cc071826d15c606e455e40d380c6000c2578cda815b018c00184af036a002454e8a0b1b122774018832903de07ac5a08dcb143a2a7c221857d0482166426f8d6705e22b240e280ac80c7000c0188a8d00c606bc56d810f153e034c50e81ef155e077c5058345068e073c56c8ad30cc20bdc35686ec81a72a340d78adb021e2a7c0e184970332000c5708031065201443cc86270bca19740e78a0b098200b40dd80a7035a034c10e8ad914d60cfc56982bd059e171c1d280e101e628dc01c8112839f125c1948345068e2b6456980350b35043e57081af15b62a3424b8063000600c419481eb155e077c5058345068e2b64569803505ee0b3432d868b021d06ee56d8031065227740e780d1015a0bf46a9833f15b106be0318a8d00062b840188329094606bc54f81bb155e077c5058345068e2b64569825113ba0f242ac82191c6218b450e83571119094625080350382013c17c8e230ec906ee0188003151a018c0d78a9f15c20ca427981ef176e287402881bb141613040168241014e179c2f183650bda1e640618e3103820d541ab89dd15b20c4424f82b308b1090606880d313ba373c56c41bb8062110c0018a9f1386271419e8b6304ee15f45688b5104f609420d7c4a315c20ca40fa8bdd143a0bc40f58aaf03be020c5058345068e2b645698357006a1284166865b0bda05cc26489dc82e7013406a80c280c72a340018031065206bc56d849702e62abc0318a9f038606ec505830b1a6a17ca0ddc329068a0d1c0dd8ad880c7000c11189dd15c213a4018832900c60d140fa803709aa02ba111c0310652088c31085e90cc20c2c2368ad3068e282a0d7ca8d15c200c41948173155e13a447f81af153e38c40e089dd0432018e50584c100c5086631682a7040506be00184a315c200c419481f517ba28741788b0b0c6618d459a85e90616282c1a38ad3006a1284166417380062a345708031065207bc50e817303d62a7c47f80511c620c4c50584c1005a02ac2f385e30bda0524569833f15b20d5c06980c282932cd430f8199057a128416785c9035e0e9407080f3043a052451b4173951a277419788fe80c738d4185400395c200c41948adf09c6000c0318173155e06740f181e114162a3454e8dbf1b262a2456d8ae3166211c424784b715a60af40cd8a47046e2a7a0cdcad3057a2b7c5708adb15c60ca45238a9f04320144120417395be138c19481731522364c54481eb16622b6c24784b3153e2b4c25b81ef15c6066c15e8a1d00a2086411bc1c7159208fc11982b1146d08660cd84b709c61d94313869d0cd614cc280417395be2a340f28313141502c6028849b09c60ca43b2862701620c3c56940b18cba12fc0cc82bd006a0b3c33581ad074a14dc292821d0aae2b8a031c00315c22b7c2718031065227740588173155e06740f18a0b00822a7456d8491096e2cc45698d5300c600a434381d11b7e06c45648ae30466149c55e417393ba2b7c2718031065207ac54f821915b612440e48063061e282c01281ef143a034403f8172843307ac54f804f033600c41948a9d09522f5450581b5166200940228ad3146e0af40f78a1d01a201fc05385e706ca2cd42e487990066038c0e28ae3157a08dc56440b193ba000c5708adf09c600c41948a8d093607940f08a0b155e086454f81c101622b6c031830f868207bc2e58ad881632b8425f81c115be000c0f08aaf03ca282c013849b09c600c40f78a1d035a1e6431380b115a60d042ce8ad88163197410e8adf03ca282c24d819909c60ca415e832b059e19ac56c83a50a6e14941a18ae30162155a10ccadf00062a340f081eb155d018e4ee806315a5000e5708adf00620ca410c8adb0e5e1ac435a8353166a000c18789dd062e2a7c54484b3096a23fc5718ad3038e00cc564823f146d0c5e0f58aaf161616aa187c00315c200c4194872f0d6a2cd4183c46d08f9000e570803106521cbc35883530c522a341838aaf161628740fa8a9f0386000a185c02d169d0c1e01883290e5e1ad430f8a8d04462774358862903d62a7c0e18e150f32282c120c62d1439086656f82190952)) (q (ReplayFast.packedGroup 6 0x4940478b5c8357063c0d541ad8fe2052c44a4115822a379a0d5c12517f9067e0d083da833710a45bd40d185820e6c0684199885215bc07d41818d820d820b9cbfb029b14c429d814c82db03b40848c6b0129053626c8094829710dc3028d7c8287009404a41418a6214ec28f8094827737dc04a412b82ba0a2c5ce40fb996235f2074c14314e1038e6be86c10d25038621f8dee80ff022c03f40838106045a06bc2a11ad10356275809481a315bc0af840c81871d7417140b999ee11fa055c4ff11d1029e17283e705fd00a61c68029115d011e1fa84390212011c0744083995e135c595853b1c1a0252040c39d03d101ae148888280af07fc6aa404f825204aa026c0ed006714c429d8b59116d00a61f38291033d009e4e58d4714b500962178bbc8007013c0fa89dd0066287405c804f03d62abc00189dd004a015c56d4025809e2d84019400393ba013c50e80c315c2000c56d804d004a2b6417e89fb0102009a012c9dd009e28740618ae100062b6c019806b141600940554003809a00cc2518bdd05e207ac557808300062b641ab8027014e05ca001c08305e200cc251804d00d60c245058ad3005238a42ec85db06a6000c2748b0b03be028c54680e1036a011451b40c383ee013a05cc0d501a22b640358a0a8157277450e804d006602e4194833f15a6354c0a040a582360f9463c404f953e277401980a515b607240558ae1009e28740f78aaf0186282c07180b48187072400184c1027609e454680a31662043a027c1c9009e1e640a6862b15b2177c06a82fd004d02ae0fe89dd0392013c50e80ab15b2035417e87cb004d02ae019806b141613044ee80d10392013c019865901f618ac1788d530bde0cfc0618355071d029654f80ab03f22b4453582b3014902ae01984a3153e277450e814b15c202ac56c816d038207145468ac9169a2a746b3847b16ca2edc59880d682db0d5c06a804f0066229431585df0bde009c06182f9010613045698aaf1456282a055c0ab029b00cc0358a0b01a2130402788a50c56177c2f78e2901860bc41aa8394829700cc2518bab02960e1c654414b898613b42918d450a3901ae1a280b4804f00cc2c4806b1416009c55f8a8c817302e4287400181a200020a4c375102d05062a3846c822700640b640f3858a0b1c37d40d78886060404d40b98dae035c207841b0171035e28684f10dad034e52989e8816335842cc4033816207ac01940cf83ca282a02bc1d100ad02c656f8aaf00b202c447f878915922cc456980cf15b607444ee8a8909660892067ca9d0b8a282a058cadf155e078c5058a9d1b7e089402b4059955e2a3401982dd15be078401988ff0f122b240f081cb03e607d44ee82bb143a01646c78b0b146e18cc114845e805300a40128a068023001c00880ae815b022c68840a78bda1762019c0a70066282c00188ff013a1fb2053ca9f015627740538a9115b6071c02b40ab838a015e3c48ac880a3185404a404388223272019c03315be07c45708a9f01162c7c05a8d11008600dc0f7832900ae2a3456989dd143a0bec0e080b115b500ce5578a9f15be02d40198a8d00a2078431688ff03822772019c329153e2b7c54e80411b7e2cc456d81b515a6124417d803308e227740cd8219038e2b22028caaf153e2b7c54681e111fe38c40e182a715b6014410140578b2e110c6df805706722a3202bca8d153e27144e18e310382070c4ee8adb00ae343c0a68e12814f1e24718407f83e207b46dc807e805b121c16385fb005902062ee86bc80ff13dc2da403180a6224a017c53b012900b616286448007000c017802d1b1227740318adb006207241774031800600bc016806315b636244ee803106522afc50584c1004a07dc54f804f00fe0cfc56c80d705fa029c6ea806a80ff00c41948003005e00b46c489dd00c62b6c0fb810f153d018e26180ce805b000c0178a8d005a07dc54f81c31b2a2b6a02bc03700ad00b6546802f000600c4194806313ba01fc0798aaf0102282c01681df0616179c30f8ae90356125c5698adb061a2eaa040c1f7153e2a3419e81fd143a020456d84bb039e3884596408189da128c261851d079235141b4852280ff00bc001803106520cfc1a28ad3141607c455781df061634d40d54063951a000c01780310652018c54f804f00fe2b640798aaf0102282c0ef830b0446179c56d85dd0946130c2c482f109b50206027802706520d1c56984a105f20b3433185e100d6035429c407f951a00bc0188329067e0d145698a0b094203cc55781df061634d4352402f800600c456f808115b600cc056802f16620d3a017c00301a62774056803b022600c456f808115b600cc505832903fa07c450e8aaf00fe078c50886350bd202ac017845d0295044e018800315be020456d8033141607dc54f84bb03ee2a7c0fe8a1d03e22abc27381e30fd1034e0408adb00c62a7c018800315be00cc50580250652034c50e807f01a2029c2f383650cb1034e0fe8002815b020456d8003151a02b40e182ee815b00c40018adf01022b6c01980ad141500ce248832903e22abc0ce84e701a62a3402080331b7e06c45988ae315a60af40fb8a9f097608da019c0d3151a07c455784e70652044c4ee81f7153e12ec5988ad31b7e2b8c0fb8a9f03e22abc31681fb143a020c59686270c6219740eb803304da) (q (ReplayFast.packedGroup 6 0x337c06889a4825303440cf411f81a202541ec89b5004610ac67f88fa81a301e404a83d9073210ac22280d102ba116c34886930d2a2cac5ba866d08fe01dc0908c7919be02fc05e876b0ed2101c29d8b1901e2158c675868481a302541ec80230856116c34a866d0a7630d44634097812a0f64011842b08b61a44595809701a2253c65788da81a3025c4a6812b012e02541ec842b08b61a4c5c38023025210045be4097812e25f4095813a812f02541ec842b00f2116c3498b75027611fc080826912720f64215845b0d262dd423f815d00ee2e1c34886730ca22cac1cc8445161e04542b780d10db631bc68185310a8214d407680f10772025c124820504ea06740ea86330c6a17243508323023e0b9c365412b8256025209dc13b033f008c47d413b804604ec46f41018202025457883d900f2067c43a809500f22bc43498b7508fe02541ec807915e2214c0cfc6950bfa1a4c5ba86911656057407c811b18f638fc7244101812a10ac1ec845b0d26040458b8c0102ad0596221850482a7008c46c407980f202540a9881f1c5e2bc434a866d103a37d43f6402d88ee00b20a9c09507b2008c21585a102a61f820abc02310710406011810082a733fc40f41298046234c1ad88e080f301e440240c99802212a03cc0c900f2351404a80231bee1f8a089c2af159104060d7883b01bf098c68c407980f225fc04a85a700f2037601188de81b7008c3b388d880f30254679802300f223f2064ccf301290316011870c80f306ec04a405b88561c2a02ac079029d00ee03383048073069c61f40238072008c06f8d7f00761d9c04a8787031e0494734841302a208f201dc03901be008c6d68d7f031e049401d876f04d229b4096403b8072037c6bf894d0072037c0c7812500460a740c58e6902c6107c6d68d7f04d229b404a803b011e0f142dc820104d2070c15d403b890e1e2c10d840701da091201cc0df031e0494011829d031600e4134805b1cd210740b1841307422e7a01cc02301be063c14e82bb024a062c7348163083e35fc0f7805f0436156c2dc82010385004e536814f00f2004c6d38a8908ea086c12240278532013a011c78d0532037c0c7812508a61d54094818b02ca1064011802700aa00e40fa80c507b600ec6f840c58176031421588ff019a027439980da8073032426f402381be063c092818b01761d5420c8165025203146bf8453085629b404a8af10d3617dc0fa802700c2015406e807913ea0dc401c80c9062a044c0cf8022804f037c0c78125031607d46bf842b1636137c0898261004d031606f8d7f018a1c62064c35f098a055a062c10101be09a46bf818f024a0a6469f80c90252031403cc15307ee01e4005803b1b4d040606f818f04d2053c08080c5820a34fc38080c4825b069c23c81a10912153c12340df83a6390c0f280df03ae074c5c686950bfa19b4349865703c6059c6d6845503d2079c08e8c81170631fc13184d1012a018406583ef195625641648333025a25720f4c1e503a62e3434a85fd0cda1a4c58b80df08aa300404a8a79023a2f2c6408c7f12a6134403080cb07de32ac383895683c7074c72181d301be075c6d687fd1942078c04a41e7979625520f1c3e512d2253436d811d179629e44ab80cb12a5075e0e981d7052a059c0f1857d05060a0406f8ca1012a11040f38bc5096207bc57e41e784d6098c15c8a5883cb037c3fe41d783a62e3434a85fd07ca2c540eb81d3171a1a542fe80df08aa30dc1cf41d783a62e3434a85fd07ca037c58a87fc83a7037c0e98dad03ae07cc42d41d381be07a40f2885b052a059c3e7857d0506074c2158a7903ae214c34f87671a56027434980950a6201f431c8441045a2c1c27d81e683d307a40fd813510f107ee0f480fd10e907960f28dad03d207ec09a886283f707946d688751a6e07a20fcc3e30d3e14c465f41e581be07920f9c87514f215520f4c0df10b503f61f180fc83cb216c3ab8876838f089456440df838e037c14e8015103a21d4215892b023a109c12f8b0308ae26641bd898b1a3626920e3c0df038e0f4414e81e8838f07cc5c686950bfa1a4c5ba81c7085630dc0f241f3838e21840eb860910a5071e06f829d038e0f440f4c057057211a20e3c7cf100a1fb43fb815f0ade2ddc5c68e01012a1a54407863d0de6202a02bc25300ae0f42089c92d0d5e245206fc45501be2e3434a85fd0d262dd40f181c702260a642158c3703ca15f40b38b8318fe063404a83af0415079647f86531229078e22a80df0b862e3434a85fd08aa31fc03080028227115406f8113171a1a5433685fd0fda2e0c3248c55012a03b4300880a82270f9414c842b103a207c6f386910d261a543238b170cda17f460087ed012a099c62a856710160fbc35786d30ce220141028c0481f710a407d40898112044a0efc263181d0216042864880db0afc03641c985aa38f20e3c5310a96071a062c0cd00de03120c6c58519c5037e43b829903be0f8c3e781d70d3e1a4434a869b0c8e2e4c33685f717ae21840b3857d10a60a0c140809d040a07bc0c68119108e098461780df039209520ebc7cf03ae36020efc7cf10a602742e186130005075e1c1837b10d2346c43641cf8b8629aa0e3c64d0129070e52c874d049e29320ddc3d9189106e6348869317262dd44e385a4835f221407c883a811f) (ReplayFast.packedGroup 6 0xac1f18cad0d2a19b44a38e05126500ae064894300562264062807300462342062c02311a2001422080d10d3e1a5433683e31b362154640867107de0dca039c04b128d00ae064802b113209b44a1805380822f7c002402b81922264015894717be035a015c8990192045c04a802b113204241f8826911fe014c29880c5113203240398d7f023100ae2c3802b126d04664678c6d1289045e1d288990192035e00289428193226406b83a51c3a05a40648a6b0b7e252408b8c6d11a235fc49c40c981ae045c29d80c915e6214a064c1c901ae0e9470e893d07ba0e6408b86c50d8e2e4c58b8bdb191a10b40648c01106214544268bd11b3a04645fa884e8393035c1d28e1d127a045c0e486c7162e10b40648c01109a215421d836a8393045c06b853b07ba2bcc2b2884b10aa09646d9416981ae0e9470e81170a7610dc6358b7d01da1b8436e866d18b2035c08b856f0a7609a41fa80e719ea045c06b853b07ba1a041d4893d07322b1c17985d3089623420a8c0cd15fa1d84644413d83b20a1a06bc09501071fdc06b808311a1035e06b84390266035c0c88439024a054408b85871992115409e8bfd011904f6395802681af035c49e80831c95035e04180d7178620c41f68439060223fa06bc94901062344429806507da10e406b877f1271035e0c9851306e20fb421c8865017619c409e40838106226408b8c6d1291020e21c813301ae05a4041893882d30fb421c882317de225a06bc5bf052e36c46dc83ed0872113c2ad8e0b0b06035c2fd81c90a9a07c40b4401f8526007a0e0cb31041906fe5978506837707c406941af83e207bc39140cf95be033c54640d18b7a03420d6cd1510ed067e0ae8ca71a79067602088a282a7054c1be8816833710f42e78d23072104061338101025505ae36189b282af22f437788b882a7129c0a9415595ae21d20a9c98706fe265209dc58f0ac104ae54c89d1039629da094c4550b7e023207fc8bd01fe220a08fc23110e1035610480d482032a140e08100822b06fc4e741018572276207fcc4d115503c60b6808c80630de40208030812f333c4da4079986a331c5f1407580ea025c03c40e58b062d2414140dd802a024206dcdad117903462bb8bea818b10ac1f1866908b502fe37788bc817b2d6404a407580ea223a03cc929118a223c636892680eb27c444a407192c621c438288b88097012c002804100e201ce13481091af20fc402985450a9a19542fd8735057236e2038c04b000a042413483f102ba014c2988c6d07c635f434a866d186a06b447f4053849a014c124404b8f1a010414984550046065c00282bb0096018403d8e2d07de30a42e183fb00e6214c03889e9087e2ee46ae82db013a0394121807507be1f12039c42b04c601ca025c4550046065c0208293057617340ae8005073a170c2c183fb041e01e44298071087e05ac02584df07aa052c3e2404b887e0fbc168804b05da039418c407994b210ac346869316ea37fc4e6407387ca046c2eb868c80e3143c2638a6480a708e438a40418056008c47d88cd12fa00ae0298041005615bc07d80231b3e008c47440538046237c020cb99008205745288804808325bc015c02b12fa00ac466819e805700ac002805307e2010406e815d029624e2029c02b0046115403880dd10c22e3408d86950bfa3664029407180e61154011819700e20a6c6af40718056008c0ab80711a1101ce22a8023032e073a015c80507c633c401188fb000a00ac1f8804187c60102015c805119a008c47d80c507c6001419480230de617fc08a853101da00ac102824909be138456d82b714c500ae0af842b0d3e1a4c5ba8175170e1a44328856f005603ea020cc830e22045201dc3e10335001604b8d45000a02541ec842b08b61a443498b17184e034400280db0129001604b80ff1c5e01e404a83d90732008c215844508b61a44349869516562dd4336803b02ba01dc67f81210f761ef463c8cdf017602fc05e8c93078224b46178c33097226341748387000a266c0788d1c807710ac011809507b201e407f80971c5e116c34986950bfa2dd43488b930afa00ec359853111fa2e0c41c826900e6056c20585a505120a0c0ec88d1013a231c1308a59023e325c0578041049901ce011842b02e201c604e88d0807711542158023012a0f6407f809708b61a54336857d01da03e40808293041e20e43a5826900760fdc038801f00e6231c61a8c2f0a62134412680491955047e13082b91405040607f80970afa0a4c107809501f203b4215802307b2116c34a866d10721d2c134803b00e2007c169807302aa134461788c6807710ac011809507b201e422d86950cce19b44728383007503fe07f842b012a0f6422d8691012e04046a28bf112fd040609580ff8046237c04b809507b2008c2158d45172e23f201dc8c711ca138401d8a4e81a32fc44b54097812a008c04b821d01fe345c20086b2812f025c4b4809507b210ac03c809708b61a4c5ba80d108fe24ca068c153012f04a40ae8097023e0a5c705858301a20404075826900f202541ec842b08b61a44595812118f2337c05d802d128e02743a280ed027601c400f8073163a0f4c6608521134904ee04a83d90252048463c80bb012e047c14b8455027614841928cc1072e0db209dc079025202541ec842b08b61a44595815d0242)))) (q (q (ReplayFast.packedGroup 6 0x20042a589831a6603bc59881eb016210f40288c5b09e607bc149850d0d920aec022832901360dc405b89dd08c2043c54c8a2714362a8409881d1000102de4e48a0f13ee0bec50940b1801612cc544800280a3372c2c8404589be2c24091400b80a212bc058800b01de01142bc8054808b01442578b31036a01141db80950c2a0ae45448bad000502c65988051095e06d402283b70afa025405b861505720ab405840b79662014425781b5008a0edc04a80ef00161f1c13d81ed1bb6110c5e282b90c2901460d0859718a6014454d847108e611d415c82af01fe15f407480b7050503fe01581dd021901462cb85c118a6002c59882b9055e01440228239036a35240158b79166207c40f784f9069a03ce17586d701422982028c3b700a1002e0158e4d1b0a31cc00583b505722de2005c1b1001600240d9847508e63614629821701e503ee5068a15074e2792079c57d050a3522077c23f166212941db809505661852062c57d018901b656b815d02360fac2248263052218645f88aef19da350c20185730ae21b1407783c10aca159c249806c801f003c09e401f801e007a063c00f018d03a60078164804f003c013408f801e023a027c00f009d03960078d7681bf003c19a40db801e2d2206cc00f0919035e43b8bd31369034623c8df88197003c07240c9843a0242035c06b1179030609583bb038a0452059c3ab151902ae05588fa81532b0c4b740a1814205241bb837b132902864d083750702263a04fc02b010602a40d281a7018212140d084790166027c0508a7d03c2142c55640a98152030604182af0342069c5468abd043e0a9c08940a9815206940d3827d0f0d02ce05981a5034e09f401581a103461d4c0d48a75150d02ce0d281a704fa00ac0d08a7d03521d4a054c083005606940d081a7013e028453e81e1155a105415a85930441028604f8083034a069c13e81a104de18fc113409f810606940d081a7154a29ec10f8aa9056a1052041c09f0106228a04fc09f11b201bc4b1819302f201bc4b1809f11b2064c050885b02221bdc51040a1813e236403789631146020c2fa409f80de258c45180830ffa028421c809f12a636d45848758813f028403789631146020c36a837107da00ac0ae809f10b61ff404e811b05e20fa403280a912b636342f889568153030406c8dbc8143228c015809f10b61ff404e808d12d6258437b84310522067a04fc083005601bc4b18d8b032a30744b4850f12ae13fc21987fc811b01bc4b187fd005616fc451808d1b16065460e89690a1e18bc4ab408d8ffa00ac451809d00de258c006808d11b2113442d826b14f215b404a83ed066d02360378bc312c5020e03789630b8204a2037c08d010601bc0ce4083810623643778d4512d5023646c80838046228a037c7fd0056020c4b48429114611fc5ba89c100dd020e717896b07fe01be42d806f12d238bc6bf896b0dde2362037c85b1afe23640158d7d0d262dd423f88a280ab24d43e38a83036900c63ed8031004220b2018c3ed0876065409981ab10120e3445e8883116a22bc0b08182804300846908af3117a1b145e18b2b19de220a010c8bb023a098c1f5812f0a6214ec45b802b004222e401987db01da00bc4588bb9077e04e42cf86d10e6e3202017c329014213fc28780b5141100b61468bd70dd6192c0ef85fd17ee32dc4484021917615bc0108883003a20b41318cdd012a0074416811d04c600ac07d87db09fe19f445880cb115d008645d817b026e20b445d842904da03fc00e8883004209a4145826d08aa00b414d8ac104c200c2016c01d110600841458bdf1cb20252010c1211146193c69b88bd1a8a22ea00ecd7f003a22ac4518d37002e036c45d401d801e063c0038027035602541348d7908c600e200bc27102b602a2003c007024a35fc134810500a9003e39e802f001e11042d482c3002e0f8c0108bdf1bae14c40168cad003a1a5465e877c805b005c011874a8043005c011800f005e0b0c01080ed076e14c40168b730e1100b600e800f005e0b0c01080ed076e152c00b8023088216a43a881ad12d50086017800f088216a4010801d0f7d008600b802301be1c2200ecc95002f003c03787ac801f003c00b802b090611dc28889ff003a1ebc39c8de50f29007601782c318ba020a007c00f003a02bc0464017801e0084245801d002e027c39f80231b4a1bbc09087c1005a14b204fc09f0e790236017848308ee023204fc00f003a02bc017848308ee027c046c43f0119027e011802b001e120c23b8511010606dc0258de50e8501be622802f80de1ee401780b30f2e027c037848308ee142c1a540b38652121c23b806f0a9e120c284876d15b9027e059873c80df027c03780b3800a1eb204fc06f019235143a087270dde1ce2037c73d013e01bc068838901661be204fc09500de03441c489ff07160b0c3cb878f013e0b2c2e08a0e81a303cc0fe83668193032439e80230f590326015806f001e120c010801d08ee005c21e85c10326157c2338b2907121434074402d817600b2062c29506b902ce194800f0906007423b850d016606d4041408d8a160e8a041c1af00e7146c015c899005601cc062808d018a00ac06480830b7e251c70e8553070a29ca064c073128503166a2889900e600ac04840739132008c46886ef00e635144a440739132) (q (ReplayFast.packedGroup 6 0x1c7443b88390892057430c812105222bbc6e185730ae201e4336867f07820ea42b184b9092a1a2201dc6ff103a207c6c5855f0f9e01b43f04017810600ec40e8d8b0b8210f42bd87cf012a03e451b8763192e014400b8aae8077020c015809d00ae00ec02e80671416006405a8b09053e2774032857b012a19dc2188a370ca603e43018b0110ed019e2e08155136901766c58096807700ac04e805d002600ea02ec02b013a01742e088fb10ea064c4f487b70532013c01b8e3312550176015809d141602d4584829f13ba0174032c87500ca262a02ec02b013a282c00c857b012a19dc51b80f90e5220e202bc02b013a020c4be897f1b1617042bd8861012a03e402b88df032627bc0c28a2280af1e14036400f8056032404180070b0e003c02b805d100a25fc04e802f007625bc009843b018501760ca83f50056161c02e809d005e00ec009815d08fe0484636860313362cac4048cdf134d01766bf802b103e1f842b58b8f0dd22e1c2c58c65029a203a02bc0570f9e201402e87e103262f441e38167052a207c380802b0b0e11346488263012a10e40bc8081056a2b1427f880f05b6013a02ecc6d103d015e02b805d18da237c0158587005e23a421d88390e9202742268c91012a0fb416d8067002202bc06d808b0102043431288e5053e019415c89dc80cf27a413186ce80bb015c2b5802b0b0e00bc21b819300ba1c7c430886b052a0e3443483e7009e0504269884680bb064c015809d13d202d41c6829f139a01944b68c9110ca2f4404a8cc3078e0b6a02bc02b0b0e00bc04e8877133625fc21d805711fa0a540b3819310ca061c4f483c701ae330c18e809480af00ac2c3802f133605ec23f86030c0e2cac2fe8c7b0176324c1c38ca51319003e0158007001e015c02e8067017223f2033c697005501763e7881f01aa1f8202bc00f0192020c0038057103e1f8414785870ee603c45aa85310179015e0158587013a00bc01d801309ca105c0a6899a8077282c60e80b4801f0a64003802b032629ac2c3844d007606240c58419078e0f4c007805d03d637ec086403b800e064c53581f5001f0ad40e140079172003c4d8803b11ea001c43880571366019c64889a880cf003c4d8803b11ea00ac02b8817005e265404e800710e218942e18003053e282a02bc03b11ea01ac0b3802b001e26c440b802f132a0274033818d000e21c43d583fb00ae0f4415181d900e2098c5e982110d9e26a406c8c9701c100ee00789b100d600ac0ae8121007601dc3018b2b02fa02ec40b802f19be265419289a080ef00ac00789b108fe205a035c97700d623d4145813a80d7205c4bb800f1362001c438802b02be15bc7008995086e194c30385fd14fe32944d486f3130d019e14c88f505260a6c0b5400f9a8a26cc007806711ea0a4c36140678532003e00780b50056003c4ca88b9014627a40358067001e265445c84350056028c6a289b3089225dc2ba815f02b226dc3018b93088e10344d0831f019a168c175406b80ce05ec08f806b0056003c4ca88b9014615f46ab826314020adc11a8d8713c203e44d440679a8a26cc47a8291005622e400789950146281400780b4802f00ac00080b2801f003c00b82890275005e4bb801513660a3409d400f917238bc4d9806713761ea40078d7f04d22f7c40b88f5012a0f741cc82a508620574015809d1c5e15f42218329002e2fc430c827f0d8a180c33d84bd0ae615c403b817101da01f45e285310752158c24a82f30d0d01f615782b913d626f4615814e801f38bc4d98067043a1ea4438800f00da23d2007c87100ce098c2be8295041e03140b3802b0f56003c0f781eb102e00044928189013a0ae41598101006e280a033c06700d7037445c406780560abc0018d930de22a32022c12102ba05fc63482910c062dd44da881f16561a4c0c08cdf02fa1a8c4cd89a701760e1c4c6403b917226cc63689b0802f05ec0358291000a26ca009c00b002e001c47a802b0fc2004c2de88fb01c6052c09a88e9081605cc03740138016005c00388f5000a23f4009806f17be170a009c00b002e001c01587e1013a23d400283f10e92004c47d856b030223a4083802701da040c03e838306f6239447680c7070d009e21f8bbb1aba14c401d88e4802700ac00284410d3e1a4c34a8b750cda05bc62b8272800f008c3d580130122063c00380268027008c0158d7f12ee205c04e818f024a114c734829d002a104c20e841f02c626c421b8013011a0e8412e82070c86302c4fe89a907ae1a3a009c26902da004a00bc00b002e01142df8455005617046bf897d100a024404e82690356039c04a80ed02ed011622a800b005617040ca85bf01921f8447d88fd010610dc2b5802f11d205341c688e507ce138456340178016005c01585c10b7e1f8409488fb11fa00bc474814d01ed005e2df84550122005c0c885c1000e1edc013401783220fd42c38269035604b414c808e8017220c6bf801d115622e42e08bc3117622f42b58bd7002e1ba40418b870356050a000c00b0002164c2598a9b01de00ac15c82af16f207ac0e140098f9220fc033885c8003002c2598a890006002c2598a8915360004400854b130634cc0778b311b1610f40048d2316120ab413e8a0b082a3642004c9dd09be2b6c5648a371aa62102000c00b096606d40048a9b1512) (ReplayFast.packedGroup 6 0xacc00f8063016a003400e8017005608fc04a82b3054e007c01080090092129400a8013178607c42908aab07220fcc69184111ac216cc1e783191b2608cc0138aad0faa03ea013c0a9051602aa010c00d05660a9c010401d802a003415382b3003e00740f88072803b009c006400980120072013c01500560acc03f8cd4803b10ec00a800d054e0acc00f846503e20f1403985b31662010a004c43b002a003401582a7056601fc1b58cd5183a2c2403d8c7313ba08cc02f8008802b00341598001005600542dd843b08ca119c1e28345005e12bc14d81bb0b6d005600684ab002a05e46a28dc4802b393c15480d116960392006c0150aba00340008b0917520a6c6a280d1004e037a006c00d053600cc00e800d053600cc0158031019d00ce0d084b301bd00c614d8015078a15741e58bc308a201fc05a8011011210ec6038d8d037a0cec3a384210b5a080a009c43d1b75003600980150ab600ac14d8031126a00342da81f117c900c6009801d9b7207c402c401380260a6c01980de802b005400e803100b212cc019c4a9038d00c600a84a3004f12ac0e34015802a009c6a280d0804f06840d2801b00e500566a2802f002a009c0198a9b006100ce673857f0bf500c658485b70b620ab4021817905bd009e00e802f004e01ca017c50b169616042d84027802a10ec00e802b01be0ab4233834517c9005600e8001002a02d403940159536005200ec1f11a71005600e83ed1b6200542d8857f0a9e01540064015804e005200ec01d004f0ab406f401d88ca10442d880b5002b00ac0f8800116f1002600480690e9e243a005c4550015000600082ad002900062878001001e009c0f7801d03e203ca013c1ef003a2f840cd83c303e20dba000c50f016a0004013402d9a8a001200ac50f002a0012014c1091ca9009e069802a804b0dc40508b0d02a5008e0008b40801f0ae415a800f055e070a007c00f03d60ae4086802a801f003c0f582b90056008c6fd800101a5008e15c800f03d600ac06984af19b206d2007cabf03ee0ae415a8a5914ce29140118329068a0d1c5308a5f001e2d84531400f806a07340074023842a2e040de402188d6119c1e28e08803f16dc2da83c50822119200ec50f09e2185c255850c802f0fb421c81c1037d004e01c809e801f125401e40058016001445e800f012a004c00e8d011105004e0058005001e02542128d7b0d2a17f4009882c801f001445e800b001e01bc00b888308a60074416811d0c9e309445588bb052a059c2be84411a921544141809303b605443ed83271796189445740178016001405f400f800a002c22a800f02ae220a007c00f000a002c45d801d105a0f946f386950bfa004e3ed8c371121003e0058005003a20b445e801f0a96110400e882d08a60e740b3857d160e2cfc1d788af17961f6a002c00b085600ac009815d0242001437787bb0f7a21dc3468c3b014a1a4434986950c8e2dd433685fd18d205d407a809905160212002c013001e020c005800517be012c37789b48027003c041800b0046001447e80171072014c0848012802f002c5c686950bfa0d640058b8d0d2a17f4336869316ea008c47e8c4f11be1a44007808308560014222802b002e06e40ba828902b6101401088e90d8223ec220854b160e33346ed40219aba0bd447240178016008c015809d0fc1003e0058023001e008447e8b9511be004c72188388027001401583f100261f8404e802511f615f400b40258ad6009c02d88e88043003c0058005005634540108025136a21dc1f8881f08fe016c5ba899b0d263574204898c804b0574215802b17e231b430182d710390086005800f0dde002c0028d1510ee07e41d9400f801603b463b800f001603b41178023000a00ac47e8839172a0fc400988df0fc215f404e8017938a1a3c505400f801603b4011800f11fa03f447d400f80160114015400b800e003c45e8017005205ec010800b0be900864168193117615ac22487db00560084041854319ae14f401788b70d8a1b1c45883ed170e0e34404858d115e22d41fc82e5049500860c988bb0ad61f6c01580310cde1b7401288ab00421b345908cb5116a2244190802c806319b4010402d91620c0c01b4025917600ac2678025116200c445b4021832622ec39d826300422bcc68388ab006622dc14a810b009d00a645e8017117615ac4418029171e048437486eb162e2e1c2fe802d105a322c0268648805b22ec0ca82690cce19b4224802b005a02541cc842f0a7613741ee83c1075222c42b182f3006f0e34457402d87ea10e40238109077a144c1c68809076201841b888af116a0b24053402991761f6c0158083005e22c44418291005a0654014402d84b620b200bc8bd1b1620b400b801f805a22aa00bcd8b105a10f42e0855f178a220c2988c40801f00ac00380c90106003c00b803b013a01441348d8b032a35fc07589b511f6057430c829117e20ff42b4860302e203b427a814f024e0a4c00f803713d5014600b803b00a217044da88750f6a015c05a805d00da23ea02ec19310ca2f441c680bb078e262c40482e11349015e01d802b013a015c47d819313d1015e3da806d136901460158017007602740418051136a21d402e805711f501760c98bd113de0f1c67080b480af1ed403640518af6157c5e380950a620e6421885950e42))) (q (ReplayFast.packedGroup 3 0x240078017003e000c01280230006001c00b8b31055a07bc0f88c050d9200341a886d715b100960038021855a09f200fca9d153612cc00f800f038d007e003801f002e0aa411980ad04f9007e004801e8007007c119800f0476000c54881c6803f003c6c980028017002c003c00f003e001c01580210b5e2a746398dbf0006184413481c68043007c00384f903de07c405681ed1662003456c86d7008616d4002401f800e00ac5f2801d819e022c6148002800f00b427d8007008222ac0cc88ba802f003c535400b9c5e0012004c0090015005626680c080270a5413e400d86e20d3c01240098b7e0034004801d054e) (q (ReplayFast.packedGroup 2 0x84c10b400194d600240038003137600040168347069200441268bed09560e740148d650dcd00460048007000a000400183470692325c00d8011010e004c6bf8145027e051c01482ad007e001c4dd802d0196270c00a80748027001c0cb8763052a004c6448a411ae9001603f8004801b000c3b8802a8007) (ReplayFast.packedGroup 1 0x1e1e34001802b00022f9400480010006007401540018012002c00084f304562edc0e34001801a29ac0048007000a0084000802d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20560 : (runProg 6 (evenMask 217) (s20560,get4 s20560 0) p20560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h78 h87 h88 h91 h94 h96 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s20560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4851 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1193 87),(R (R Z6992 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2306 45),Z3439⟩,⟨⟨(R u1 Z200 1),(R Z5068 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1515 u94 94),Z7440,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2515 113),Z3713⟩,⟨⟨Z488,(R Z5341 u84 84),Z488,Z488⟩,Z1861,(R Z2755 u56 56),(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z748 u16 16),(R (R Z5792 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2064,(R u109 Z3145 109),Z4532⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4904 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1311,Z1311⟩,(R u109 Z2328 109),Z3495⟩,⟨⟨Z263,(R Z5122 u78 78),Z263,Z263⟩,⟨(R u87 Z1613 87),(R Z7551 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2532 49),Z3769⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5403 u84 84),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R u45 Z1892 45),(R u87 Z2833 87),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5843 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u107 Z2140 107) 109),Z3211,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4943 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1348,(R Z7293 u16 16),Z1348,Z1348⟩,(R u109 Z2361 109),Z3566⟩,⟨⟨Z309,(R Z5197 u84 84),Z309,Z309⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7733 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2591 49),Z3830⟩,⟨⟨Z597,(R (R (R Z5495 u56 56) u86 86) u120 120),Z597,Z597⟩,Z1982,Z2963,(R Z4188 u78 78)⟩,⟨⟨Z992,(R (R Z6573 u30 30) u94 94),Z992,Z992⟩,(R (R u43 Z2225 43) u59 59),(R u96 Z3306 96),Z4732⟩⟩,⟨⟨⟨Z141,(R (R Z5008 u56 56) u120 120),Z141,Z141⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,Z2481,Z3639⟩,⟨⟨Z406,Z5266,Z406,Z406⟩,⟨Z1782,(R (R (R Z7795 u30 30) u64 64) u94 94),Z1782,Z1782⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3878⟩,⟨⟨(R u45 Z634 45),(R (R Z5639 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2028,(R u60 Z3067 60),(R Z4318 u86 86)⟩,⟨⟨Z1102,(R (R Z6908 u30 30) u94 94),Z1102,Z1102⟩,(R u43 Z2247 43),Z3359,(R (R (R Z4780 u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4870 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1266 27),(R (R Z7005 u30 30) u94 94),(R u27 Z1266 27),(R u27 Z1266 27)⟩,(R u45 Z2310 45),Z3455⟩,⟨⟨(R u65 Z225 65),(R (R Z5077 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1572,(R (R Z7457 u30 30) u94 94),Z1572,Z1572⟩,(R u113 Z2519 113),Z3722⟩,⟨⟨Z501,(R (R (R Z5348 u56 56) u84 84) u120 120),Z501,Z501⟩,Z1875,(R Z2781 u120 120),Z4056⟩,⟨⟨Z774,Z5809,Z774,Z774⟩,Z2077,(R Z3179 u64 64),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4913 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,Z7225,Z1321,Z1321⟩,(R u45 Z2332 45),Z3501⟩,⟨⟨Z270,(R Z5143 u78 78),Z270,Z270⟩,⟨(R u96 Z1657 96),(R (R Z7588 u30 30) u94 94),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2552 113),Z3794⟩,⟨⟨(R u107 Z551 107),(R Z5411 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1943,(R u113 Z2924 113),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z894,(R (R Z5853 u56 56) u120 120),Z894,Z894⟩,Z2176,Z3238,(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4953 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1356 u94 94),(R Z7302 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3574⟩,⟨⟨(R u87 Z343 87),(R Z5206 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1731,(R (R (R Z7740 u30 30) u64 64) u94 94),Z1731,Z1731⟩,(R u113 Z2605 113),Z3860⟩,⟨⟨Z605,(R (R (R Z5505 u56 56) u86 86) u120 120),Z605,Z605⟩,Z1989,Z2990,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z999,(R Z6730 u64 64),Z999,Z999⟩,(R u107 Z2232 107),Z3321,(R Z4740 u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z5025 u56 56) u120 120),Z161,Z161⟩,⟨(R u96 Z1451 96),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2485,Z3656⟩,⟨⟨(R u65 Z440 65),(R (R Z5288 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1807,(R u49 Z2694 49),Z3882⟩,⟨⟨(R u109 Z663 109),(R (R Z5648 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2044,Z3105,(R (R (R Z4353 u56 56) u86 86) u120 120)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R (R (R Z6923 u16 16) u30 30) u94 94),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u43 Z2251 43),Z3378,(R (R Z4793 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4881 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1287,(R Z7026 u64 64),Z1287,Z1287⟩,(R u109 Z2316 109),Z3462⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1591 27),(R (R Z7492 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨(R Z508 u78 78),(R Z5367 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1882,(R Z2785 u86 86),Z4088⟩,⟨⟨Z810,Z5821,Z810,Z810⟩,(R (R Z2098 u72 72) u120 120),(R (R Z3184 u30 30) u64 64),Z4616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4922 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1333 u30 30),Z7255,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u45 Z2336 45),Z3519⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z5168 u56 56) u78 78) u120 120),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u96 Z1661 96),(R (R Z7688 u30 30) u94 94),(R u96 Z1661 96),(R u96 Z1661 96)⟩,(R u113 Z2556 113),Z3810⟩,⟨⟨Z579,(R Z5438 u86 86),Z579,Z579⟩,Z1962,Z2946,(R Z4157 u78 78)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5864 u56 56) u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,Z2203,Z3258,Z4706⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4961 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1371 27),(R Z7315 u16 16),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u109 (R u107 Z2420 107) 109),Z3589⟩,⟨⟨Z354,(R (R (R Z5218 u56 56) u86 86) u120 120),Z354,Z354⟩,⟨Z1768,(R (R (R Z7775 u30 30) u64 64) u94 94),Z1768,Z1768⟩,Z2628,Z3864⟩,⟨⟨Z613,Z5620,Z613,Z613⟩,Z1994,(R Z2994 u124 124),Z4252⟩,⟨⟨Z1009,(R Z6805 u64 64),Z1009,Z1009⟩,(R u107 Z2239 107),Z3325,(R (R (R Z4753 u72 72) u78 78) u86 86)⟩⟩,⟨⟨⟨Z176,(R (R Z5047 u56 56) u120 120),Z176,Z176⟩,⟨(R Z1489 u30 30),(R (R Z7394 u16 16) u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2506 113),Z3675⟩,⟨⟨Z466,(R (R Z5299 u56 56) u120 120),Z466,Z466⟩,Z1837,(R u113 Z2713 113),(R Z3976 u72 72)⟩,⟨⟨(R Z693 u16 16),Z5736,(R Z693 u16 16),(R Z693 u16 16)⟩,Z2049,(R u45 Z3117 45),Z4428⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z6935,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u107 Z2272 107),Z3392,(R (R Z4798 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4896 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1305,(R Z7066 u16 16),Z1305,Z1305⟩,(R u109 Z2324 109),Z3467⟩,⟨⟨Z255,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z255,Z255⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z7530 u64 64),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,(R u49 Z2528 49),Z3763⟩,⟨⟨Z512,(R Z5372 u84 84),Z512,Z512⟩,Z1887,Z2827,Z4102⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5833 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),(R Z3207 u94 94),Z4652⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4933 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,Z7270,Z1341,Z1341⟩,(R u109 Z2356 109),Z3528⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z5183 u56 56) u78 78) u120 120),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u96 (R u88 Z1671 88) 96),(R (R Z7701 u30 30) u94 94),(R u96 (R u88 Z1671 88) 96),(R u96 (R u88 Z1671 88) 96)⟩,(R u49 Z2578 49),Z3817⟩,⟨⟨Z589,(R (R (R Z5460 u56 56) u86 86) u120 120),Z589,Z589⟩,Z1972,(R u60 Z2957 60),(R Z4172 u78 78)⟩,⟨⟨(R Z934 u86 86),(R (R (R Z6257 u16 16) u30 30) u94 94),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u43 Z2212 43),Z3263,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4986,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1413,Z1413⟩,(R Z2457 u16 16),Z3620⟩,⟨⟨(R Z375 u16 16),(R (R Z5243 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1774,(R (R (R Z7786 u30 30) u64 64) u94 94),Z1774,Z1774⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3874⟩,⟨⟨Z617,Z5630,Z617,Z617⟩,Z2017,(R Z2998 u124 124),(R Z4293 u84 84)⟩,⟨⟨(R u87 Z1082 87),(R Z6847 u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u43 Z2243 43),Z3351,(R (R Z4761 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5056,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1507,Z7412,Z1507,Z1507⟩,(R u113 Z2510 113),Z3691⟩,⟨⟨Z472,Z5306,Z472,Z472⟩,Z1850,(R u113 Z2726 113),(R Z4020 u72 72)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5745,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2056,(R u109 Z3137 109),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z6960,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u45 Z2298 45),Z3432,(R Z4830 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4854 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1200 87),(R Z7000 u64 64),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 Z2307 45),Z3451⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1516 u94 94),(R (R Z7444 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2516 113),Z3715⟩,⟨⟨Z489,(R Z5344 u84 84),Z489,Z489⟩,Z1862,(R Z2757 u56 56),(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨Z750,(R (R Z5798 u56 56) u120 120),Z750,Z750⟩,Z2067,(R u109 Z3147 109),Z4534⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4906 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1315,(R (R Z7187 u16 16) u64 64),Z1315,Z1315⟩,Z2329,Z3496⟩,⟨⟨Z267,(R (R (R Z5123 u56 56) u78 78) u120 120),Z267,Z267⟩,⟨Z1614,Z7552,Z1614,Z1614⟩,(R u113 Z2549 113),Z3771⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1913,(R Z2834 u120 120),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5845,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3232 u59 59) u64 64),(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4946 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R Z7297 u16 16),Z1353,Z1353⟩,(R u109 Z2363 109),Z3569⟩,⟨⟨(R Z323 u23 23),(R Z5202 u84 84),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7735 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2602 113),Z3854⟩,⟨⟨Z599,(R (R (R Z5499 u56 56) u86 86) u120 120),Z599,Z599⟩,Z1984,Z2965,Z4224⟩,⟨⟨Z993,(R (R (R Z6598 u30 30) u64 64) u94 94),Z993,Z993⟩,(R u107 Z2228 107),(R (R Z3311 u120 120) u124 124),(R (R Z4733 u72 72) u78 78)⟩⟩,⟨⟨⟨Z158,Z5010,Z158,Z158⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,Z2482,Z3641⟩,⟨⟨(R u1 Z414 1),Z5280,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1784,(R (R (R Z7796 u30 30) u64 64) u94 94),Z1784,Z1784⟩,(R u49 Z2682 49),Z3879⟩,⟨⟨(R u109 Z657 109),(R (R Z5643 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2032,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4326 u86 86)⟩,⟨⟨Z1105,Z6911,Z1105,Z1105⟩,(R u60 (R u43 Z2248 43) 60),Z3372,(R Z4782 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1267 27),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u45 Z2311 45),Z3456⟩,⟨⟨(R u65 Z226 65),(R (R Z5080 u78 78) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1584 27),(R (R Z7459 u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2520 113),Z3733⟩,⟨⟨Z505,(R Z5350 u84 84),Z505,Z505⟩,Z1876,(R (R Z2782 u86 86) u120 120),(R Z4060 u84 84)⟩,⟨⟨Z775,(R (R Z5812 u56 56) u120 120),Z775,Z775⟩,Z2080,(R (R Z3180 u30 30) u64 64),Z4548⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4916 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,(R (R Z7239 u30 30) u94 94),Z1322,Z1322⟩,(R u45 Z2333 45),Z3505⟩,⟨⟨Z272,(R (R (R Z5144 u56 56) u78 78) u120 120),Z272,Z272⟩,⟨(R u96 Z1658 96),(R (R Z7597 u30 30) u94 94),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2553 113),Z3795⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1955,(R u113 Z2928 113),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z906,Z5855,Z906,Z906⟩,Z2178,Z3239,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R Z4955 u86 86),Z87,Z87⟩,⟨(R Z1358 u94 94),(R Z7310 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3575⟩,⟨⟨(R u87 Z345 87),(R Z5207 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1742,(R Z7768 u64 64),Z1742,Z1742⟩,(R u113 Z2613 113),Z3861⟩,⟨⟨Z608,Z5603,Z608,Z608⟩,Z1990,Z2991,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1003,(R Z6769 u16 16),Z1003,Z1003⟩,(R u107 Z2233 107),Z3322,(R Z4743 u72 72)⟩⟩,⟨⟨⟨Z164,(R (R Z5032 u56 56) u120 120),Z164,Z164⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,Z2486,Z3668⟩,⟨⟨Z455,Z5290,Z455,Z455⟩,(R u107 Z1815 107),(R u49 Z2700 49),Z3883⟩,⟨⟨(R u109 Z664 109),(R (R Z5649 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2046,(R u45 Z3108 45),(R (R (R Z4355 u56 56) u86 86) u120 120)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R Z6924 u16 16),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u60 (R u43 Z2252 43) 60),Z3380,(R (R Z4794 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1301 u91 91),(R Z7030 u64 64),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u109 Z2317 109),Z3463⟩,⟨⟨(R u65 Z239 65),(R (R Z5086 u78 78) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u87 Z1600 87) 96),(R (R Z7513 u30 30) u94 94),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,(R u49 Z2524 49),Z3759⟩,⟨⟨Z509,(R Z5368 u84 84),Z509,Z509⟩,Z1883,(R (R Z2786 u86 86) u120 120),Z4092⟩,⟨⟨(R u96 Z813 96),(R (R Z5824 u56 56) u120 120),(R u96 Z813 96),(R u96 Z813 96)⟩,(R (R Z2099 u72 72) u120 120),Z3195,Z4620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4924,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1335,(R (R Z7257 u30 30) u94 94),Z1335,Z1335⟩,(R u45 Z2337 45),Z3521⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5170 u78 78),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u96 (R u88 Z1668 88) 96),Z7695,(R u96 (R u88 Z1668 88) 96),(R u96 (R u88 Z1668 88) 96)⟩,(R u113 Z2557 113),Z3811⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5439 u56 56) u86 86) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1965,(R u60 Z2947 60),(R Z4164 u78 78)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z5865 u56 56) u120 120),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,Z2204,Z3260,Z4708⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R (R Z7323 u16 16) u30 30) u94 94),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,(R u109 (R u107 Z2421 107) 109),Z3591⟩,⟨⟨Z357,Z5236,Z357,Z357⟩,⟨Z1770,(R (R (R Z7781 u30 30) u64 64) u94 94),Z1770,Z1770⟩,(R u60 Z2648 60),Z3866⟩,⟨⟨Z614,(R (R Z5621 u56 56) u120 120),Z614,Z614⟩,Z1995,(R Z2995 u124 124),(R Z4270 u84 84)⟩,⟨⟨Z1042,(R (R Z6809 u30 30) u94 94),Z1042,Z1042⟩,(R u107 Z2240 107),Z3327,(R (R Z4755 u72 72) u78 78)⟩⟩,⟨⟨⟨Z182,Z5050,Z182,Z182⟩,⟨(R Z1490 u30 30),(R (R Z7397 u16 16) u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2507 113),Z3680⟩,⟨⟨Z469,Z5301,Z469,Z469⟩,Z1840,(R u113 Z2714 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5739 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2050,(R u45 Z3119 45),Z4436⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R (R Z6937 u30 30) u94 94),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u107 Z2273 107),Z3394,(R (R Z4802 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4897 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1306 u91 91),(R Z7094 u64 64),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2325 109),Z3488⟩,⟨⟨Z258,(R Z5116 u78 78),Z258,Z258⟩,⟨(R u96 (R u87 Z1607 87) 96),(R (R Z7531 u30 30) u94 94),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,(R u49 Z2529 49),Z3764⟩,⟨⟨(R u43 Z519 43),(R Z5384 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1888,(R u87 Z2828 87),Z4104⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5834 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 (R u43 Z2113 43) 45),(R Z3208 u94 94),Z4656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4935,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1342,(R Z7271 u64 64),Z1342,Z1342⟩,(R u109 Z2357 109),Z3531⟩,⟨⟨Z300,(R (R (R Z5188 u56 56) u78 78) u120 120),Z300,Z300⟩,⟨(R u96 (R Z1674 u94 94) 96),(R (R Z7703 u30 30) u94 94),(R u96 (R Z1674 u94 94) 96),(R u96 (R Z1674 u94 94) 96)⟩,(R u49 Z2579 49),Z3818⟩,⟨⟨(R Z590 u16 16),(R Z5476 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1973,(R u60 Z2958 60),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z959 u23 23),(R (R (R Z6260 u16 16) u30 30) u94 94),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u43 Z2214 43),Z3293,(R (R Z4717 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4987 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1416 27),(R Z7357 u16 16),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R (R Z2458 u16 16) u64 64),Z3632⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5245,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1775,(R (R (R Z7790 u30 30) u64 64) u94 94),Z1775,Z1775⟩,(R (R Z2677 u84 84) u120 120),Z3875⟩,⟨⟨Z618,(R (R Z5634 u56 56) u120 120),Z618,Z618⟩,Z2018,(R u107 Z3037 107),(R Z4295 u84 84)⟩,⟨⟨(R u87 Z1083 87),(R (R Z6848 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2244 43),Z3352,(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5057 u78 78) u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1509,(R (R Z7414 u30 30) u94 94),Z1509,Z1509⟩,(R u113 Z2511 113),Z3707⟩,⟨⟨Z475,(R (R Z5308 u56 56) u120 120),Z475,Z475⟩,Z1853,Z2734,(R Z4028 u72 72)⟩,⟨⟨Z724,Z5746,Z724,Z724⟩,Z2058,(R u109 Z3139 109),Z4464⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R (R Z6962 u30 30) u94 94),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u45 Z2299 45),Z3433,(R Z4833 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R (R Z7001 u30 30) u94 94),Z1254,Z1254⟩,(R u45 Z2308 45),Z3452⟩,⟨⟨(R u1 Z207 1),(R Z5071 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1517 u94 94),(R Z7452 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2517 113),Z3716⟩,⟨⟨Z499,(R Z5346 u84 84),Z499,Z499⟩,Z1863,Z2768,(R Z4052 u78 78)⟩,⟨⟨Z772,(R (R Z5803 u56 56) u120 120),Z772,Z772⟩,(R Z2072 u56 56),(R u109 Z3151 109),(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4908 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1316,(R (R Z7193 u30 30) u94 94),Z1316,Z1316⟩,(R u45 Z2330 45),Z3498⟩,⟨⟨Z268,(R Z5140 u78 78),Z268,Z268⟩,⟨(R u87 Z1618 87),(R (R Z7579 u30 30) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2550 113),Z3773⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u109 Z1918 109),Z2893,Z4116⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2155,(R (R Z3234 u59 59) u64 64),Z4688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4947 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1354 u94 94),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3570⟩,⟨⟨(R u87 Z340 87),(R Z5203 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7737 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2603 113),Z3858⟩,⟨⟨Z602,(R Z5502 u86 86),Z602,Z602⟩,Z1985,Z2982,Z4232⟩,⟨⟨Z997,(R (R (R Z6600 u30 30) u64 64) u94 94),Z997,Z997⟩,(R u107 Z2229 107),Z3318,(R (R Z4735 u72 72) u84 84)⟩⟩,⟨⟨⟨Z159,Z5023,Z159,Z159⟩,⟨(R u60 Z1429 60),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2483,Z3651⟩,⟨⟨(R u65 Z434 65),(R (R Z5281 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u43 Z1789 43),(R Z7817 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2687 49),Z3880⟩,⟨⟨(R u109 Z659 109),Z5645,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2041,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z4328 u86 86)⟩,⟨⟨Z1114,Z6913,Z1114,Z1114⟩,(R u43 Z2249 43),Z3373,(R (R Z4786 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4878 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1279,Z7018,Z1279,Z1279⟩,(R u45 Z2312 45),Z3458⟩,⟨⟨(R u65 Z227 65),(R (R Z5081 u78 78) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1585 27),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2521 113),Z3735⟩,⟨⟨(R Z506 u78 78),(R Z5351 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1879,(R (R Z2783 u86 86) u120 120),(R Z4064 u86 86)⟩,⟨⟨Z776,(R (R Z5813 u56 56) u120 120),Z776,Z776⟩,Z2086,(R (R Z3181 u30 30) u64 64),Z4600⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1327,Z7246,Z1327,Z1327⟩,(R u45 Z2334 45),Z3506⟩,⟨⟨Z273,(R Z5157 u78 78),Z273,Z273⟩,⟨(R u96 (R u88 Z1659 88) 96),(R (R Z7601 u30 30) u94 94),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,(R u113 Z2554 113),Z3799⟩,⟨⟨(R Z559 u91 91),(R (R (R Z5414 u56 56) u84 84) u120 120),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1956,(R u113 Z2934 113),(R Z4148 u78 78)⟩,⟨⟨Z907,(R (R Z5858 u56 56) u120 120),Z907,Z907⟩,Z2201,Z3248,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4958 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1359 u94 94),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3578⟩,⟨⟨(R u87 Z346 87),(R Z5211 u86 86),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1754,(R (R Z7772 u30 30) u94 94),Z1754,Z1754⟩,(R u113 Z2616 113),Z3862⟩,⟨⟨Z611,(R (R Z5604 u56 56) u120 120),Z611,Z611⟩,Z1991,Z2992,Z4246⟩,⟨⟨Z1004,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1004,Z1004⟩,(R u107 Z2235 107),Z3323,(R Z4745 u72 72)⟩⟩,⟨⟨⟨Z166,(R (R Z5038 u56 56) u120 120),Z166,Z166⟩,⟨Z1466,(R (R Z7376 u16 16) u64 64),Z1466,Z1466⟩,(R u49 Z2495 49),Z3672⟩,⟨⟨Z459,(R (R Z5294 u56 56) u120 120),Z459,Z459⟩,(R u107 Z1819 107),(R u113 Z2708 113),Z3885⟩,⟨⟨(R Z665 u78 78),(R (R Z5721 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2047,(R u45 Z3113 45),(R (R (R Z4356 u56 56) u86 86) u120 120)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z6928 u16 16),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u107 Z2269 107),Z3382,(R (R (R (R Z4795 u56 56) u72 72) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1302 u91 91),Z7032,(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u109 Z2320 109),Z3464⟩,⟨⟨Z247,(R (R Z5087 u78 78) u84 84),Z247,Z247⟩,⟨(R u96 Z1601 96),Z7516,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 Z2525 49),Z3760⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5369 u56 56) u84 84) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1884,Z2787,Z4096⟩,⟨⟨(R u96 Z822 96),(R (R Z5828 u56 56) u120 120),(R u96 Z822 96),(R u96 Z822 96)⟩,(R (R Z2100 u72 72) u120 120),Z3205,Z4632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1336,(R (R Z7263 u30 30) u94 94),Z1336,Z1336⟩,(R u45 Z2338 45),Z3524⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z5174 u56 56) u78 78) u120 120),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u96 (R u88 Z1669 88) 96),(R (R Z7697 u30 30) u94 94),(R u96 (R u88 Z1669 88) 96),(R u96 (R u88 Z1669 88) 96)⟩,(R u113 Z2558 113),Z3813⟩,⟨⟨(R Z587 u16 16),(R Z5456 u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1967,Z2952,(R Z4166 u78 78)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5871 u56 56) u120 120),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2205,Z3261,(R (R Z4713 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4965 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,Z2435,Z3596⟩,⟨⟨Z360,Z5241,Z360,Z360⟩,⟨Z1771,(R (R Z7782 u30 30) u94 94),Z1771,Z1771⟩,(R Z2651 u56 56),Z3868⟩,⟨⟨Z615,Z5623,Z615,Z615⟩,Z1996,(R Z2996 u124 124),(R Z4272 u84 84)⟩,⟨⟨(R Z1065 u23 23),(R (R Z6830 u30 30) u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u107 Z2241 107),Z3328,(R (R Z4757 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5052 u56 56) u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1491 u30 30),(R (R Z7402 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2508 113),Z3684⟩,⟨⟨Z470,(R (R Z5303 u56 56) u120 120),Z470,Z470⟩,Z1847,(R u113 Z2720 113),(R Z4008 u72 72)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5741,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2051,(R u45 Z3121 45),Z4448⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R (R Z6950 u30 30) u94 94),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u107 Z2275 107),Z3395,(R (R Z4808 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1307,Z1307⟩,(R u109 Z2326 109),Z3489⟩,⟨⟨Z261,(R Z5118 u78 78),Z261,Z261⟩,⟨(R u96 Z1608 96),(R (R Z7534 u30 30) u94 94),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,Z1889,Z2830,(R (R Z4105 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5839 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3209 u94 94),(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4939 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,Z7276,Z1343,Z1343⟩,(R u109 Z2358 109),Z3559⟩,⟨⟨Z302,(R (R (R Z5189 u56 56) u78 78) u120 120),Z302,Z302⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2587 49),Z3821⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5477 u56 56) u86 86) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1979,(R u60 Z2959 60),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z6262 u16 16),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u43 Z2216 43),(R u96 Z3294 96),(R (R Z4719 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5003,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,(R (R Z2459 u16 16) u64 64),Z3633⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5263,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1780,(R (R Z7792 u30 30) u94 94),Z1780,Z1780⟩,(R (R Z2678 u84 84) u124 124),Z3876⟩,⟨⟨(R u45 Z622 45),Z5636,(R u45 Z622 45),(R u45 Z622 45)⟩,Z2020,(R u107 Z3042 107),(R (R (R Z4300 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1093 u86 86),(R (R (R Z6855 u30 30) u64 64) u94 94),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u60 (R u43 Z2245 43) 60),Z3353,(R (R Z4768 u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5060 u78 78),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1513 u94 94),(R (R Z7435 u30 30) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨Z477,(R (R Z5309 u56 56) u120 120),Z477,Z477⟩,Z1856,Z2743,(R Z4032 u72 72)⟩,⟨⟨(R Z746 u16 16),(R (R Z5748 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2060,(R u109 Z3141 109),Z4468⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R (R Z6983 u30 30) u94 94),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u45 Z2300 45),Z3434,(R (R (R Z4834 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1255 27),(R (R Z7002 u30 30) u94 94),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u45 Z2309 45),Z3454⟩,⟨⟨(R u65 Z221 65),(R (R Z5075 u78 78) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1518,(R (R Z7453 u30 30) u94 94),Z1518,Z1518⟩,(R u113 Z2518 113),Z3719⟩,⟨⟨Z500,(R Z5347 u84 84),Z500,Z500⟩,Z1873,Z2777,Z4054⟩,⟨⟨Z773,(R (R Z5807 u56 56) u120 120),Z773,Z773⟩,Z2076,Z3158,(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4910 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1317,(R Z7214 u64 64),Z1317,Z1317⟩,(R u45 Z2331 45),Z3500⟩,⟨⟨Z269,(R Z5142 u78 78),Z269,Z269⟩,⟨(R u96 (R u88 Z1656 88) 96),Z7584,(R u96 (R u88 Z1656 88) 96),(R u96 (R u88 Z1656 88) 96)⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨(R u107 Z547 107),(R Z5410 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1939,(R u49 Z2902 49),(R Z4124 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5849 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2175,(R (R Z3236 u59 59) u64 64),Z4692⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1355 u94 94),(R Z7301 u16 16),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3572⟩,⟨⟨(R u87 Z342 87),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7739 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2604 113),Z3859⟩,⟨⟨Z604,(R (R (R Z5504 u56 56) u86 86) u120 120),Z604,Z604⟩,Z1988,Z2989,Z4236⟩,⟨⟨Z998,(R (R Z6722 u30 30) u94 94),Z998,Z998⟩,(R u107 Z2230 107),Z3319,(R (R Z4736 u72 72) u86 86)⟩⟩,⟨⟨⟨Z160,Z5024,Z160,Z160⟩,⟨(R u60 Z1433 60),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2484,Z3654⟩,⟨⟨(R u65 Z437 65),Z5287,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u43 Z1804 43),(R Z7836 u64 64),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u49 Z2688 49),Z3881⟩,⟨⟨(R u109 Z660 109),Z5646,(R u109 Z660 109),(R u109 Z660 109)⟩,Z2043,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z4352 u86 86)⟩,⟨⟨(R Z1120 u30 30),(R Z6922 u16 16),(R Z1120 u30 30),(R Z1120 u30 30)⟩,(R u60 (R u43 Z2250 43) 60),Z3375,(R (R Z4788 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4879 u56 56) u72 72) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1286,(R Z7021 u64 64),Z1286,Z1286⟩,(R u109 Z2315 109),Z3460⟩,⟨⟨(R u65 Z231 65),(R (R Z5083 u78 78) u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1588,Z7474,Z1588,Z1588⟩,Z2522,Z3756⟩,⟨⟨(R Z507 u78 78),(R Z5364 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1880,(R (R Z2784 u86 86) u120 120),Z4080⟩,⟨⟨(R u96 Z809 96),(R (R Z5819 u56 56) u120 120),(R u96 Z809 96),(R u96 Z809 96)⟩,(R Z2096 u120 120),(R (R Z3182 u30 30) u64 64),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4921 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1330 u30 30),(R (R Z7248 u30 30) u94 94),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u45 Z2335 45),Z3517⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u96 (R u88 Z1660 88) 96),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,(R u113 Z2555 113),Z3800⟩,⟨⟨Z565,(R Z5437 u86 86),Z565,Z565⟩,Z1959,(R u113 Z2937 113),(R Z4156 u78 78)⟩,⟨⟨Z908,(R (R Z5859 u56 56) u120 120),Z908,Z908⟩,Z2202,Z3252,Z4704⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4959 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1365 27),(R Z7314 u16 16),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 (R u107 Z2419 107) 109),Z3579⟩,⟨⟨(R Z348 u72 72),(R Z5217 u86 86),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1756,(R (R Z7774 u30 30) u94 94),Z1756,Z1756⟩,(R u113 Z2617 113),Z3863⟩,⟨⟨Z612,Z5606,Z612,Z612⟩,Z1992,(R Z2993 u124 124),Z4248⟩,⟨⟨Z1005,(R Z6792 u64 64),Z1005,Z1005⟩,(R u107 Z2238 107),Z3324,(R (R (R Z4747 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z167,(R (R Z5043 u56 56) u120 120),Z167,Z167⟩,⟨Z1477,(R Z7383 u16 16),Z1477,Z1477⟩,(R u49 Z2505 49),Z3674⟩,⟨⟨Z460,Z5296,Z460,Z460⟩,Z1833,(R u113 Z2712 113),Z3886⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5728 u56 56) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2048,(R u45 Z3115 45),Z4426⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R (R Z6931 u16 16) u64 64),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u107 Z2270 107),Z3388,(R (R Z4797 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1304 u91 91),(R Z7033 u64 64),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2323 109),Z3465⟩,⟨⟨Z249,(R (R Z5091 u78 78) u86 86),Z249,Z249⟩,⟨(R u96 Z1602 96),(R (R Z7522 u30 30) u94 94),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2526 49),Z3762⟩,⟨⟨(R Z511 u78 78),(R Z5371 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1886,(R (R Z2810 u23 23) u56 56),Z4100⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5830,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R (R Z2101 u72 72) u120 120),(R Z3206 u94 94),(R (R Z4636 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4932,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1337,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1337,Z1337⟩,(R u45 Z2339 45),Z3525⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 Z1670 96),(R (R Z7700 u30 30) u94 94),(R u96 Z1670 96),(R u96 Z1670 96)⟩,(R u49 Z2576 49),Z3816⟩,⟨⟨(R Z588 u16 16),(R Z5459 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1968,Z2956,(R Z4168 u78 78)⟩,⟨⟨(R Z933 u84 84),(R (R Z6065 u30 30) u94 94),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2206,Z3262,(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4985,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z7352 u16 16) u64 64),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,(R Z2456 u64 64),Z3613⟩,⟨⟨Z366,Z5242,Z366,Z366⟩,⟨Z1772,(R (R Z7783 u30 30) u94 94),Z1772,Z1772⟩,(R (R Z2675 u120 120) u124 124),Z3873⟩,⟨⟨Z616,(R (R Z5628 u56 56) u120 120),Z616,Z616⟩,Z2006,Z2997,(R Z4292 u84 84)⟩,⟨⟨(R Z1068 u23 23),(R (R Z6839 u30 30) u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2242,Z3339,(R (R Z4760 u72 72) u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5053 u56 56) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1506,(R Z7410 u64 64),Z1506,Z1506⟩,(R u113 Z2509 113),Z3688⟩,⟨⟨Z471,Z5305,Z471,Z471⟩,Z1849,(R u113 Z2725 113),(R Z4016 u72 72)⟩,⟨⟨(R Z696 u30 30),(R (R Z5743 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2053,(R u109 Z3134 109),Z4450⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z6958 u64 64),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u107 Z2277 107),Z3399,(R (R (R (R Z4809 u56 56) u72 72) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1309,(R Z7172 u64 64),Z1309,Z1309⟩,(R u109 Z2327 109),Z3491⟩,⟨⟨Z262,(R Z5121 u78 78),Z262,Z262⟩,⟨(R u87 Z1612 87),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2531 49),Z3767⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1890,(R u87 Z2831 87),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5841,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u107 Z2139 107) 109),(R Z3210 u94 94),Z4676⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4941 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1347,Z7285,Z1347,Z1347⟩,(R u109 Z2360 109),Z3564⟩,⟨⟨Z305,(R Z5195 u84 84),Z305,Z305⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7718,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2588 49),Z3825⟩,⟨⟨Z592,(R (R (R Z5484 u56 56) u86 86) u120 120),Z592,Z592⟩,Z1981,(R u60 Z2962 60),(R Z4184 u78 78)⟩,⟨⟨Z991,(R (R Z6316 u30 30) u94 94),Z991,Z991⟩,(R u43 Z2223 43),(R u96 Z3300 96),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5007,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1421 27),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R (R Z2460 u16 16) u64 64),Z3635⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5264 u56 56) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1781,(R (R (R Z7793 u30 30) u64 64) u94 94),Z1781,Z1781⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3877⟩,⟨⟨(R u45 Z628 45),Z5638,(R u45 Z628 45),(R u45 Z628 45)⟩,Z2021,(R (R Z3047 u91 91) u124 124),(R Z4308 u84 84)⟩,⟨⟨Z1101,Z6869,Z1101,Z1101⟩,(R u43 Z2246 43),Z3357,(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5062 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1514 u94 94),Z7438,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2513 113),Z3710⟩,⟨⟨Z478,(R (R (R (R Z5323 u56 56) u84 84) u86 86) u120 120),Z478,Z478⟩,Z1859,Z2754,(R (R (R Z4033 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z747 u16 16),(R (R Z5749 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2062,(R u109 Z3143 109),Z4520⟩,⟨⟨(R u87 Z1190 87),Z6988,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2301 45),Z3437,(R Z4850 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20560 ok20560)
