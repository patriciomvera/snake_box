import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s32864 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309923) (lf 7453286337776762372134) (lf 548869)) (node (lf 3154436111) (lf 7600842271570151194654) (lf 3154436111) (lf 3154436111)) (node (lf 121509793849485) (lf 108862456250404) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773255855) (lf 135249326424076) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198713999) (lf 1134993975838007326) (lf 909835983628353606) (lf 113811198713999)) (node (lf 65424767508519) (lf 9371756731943835041836) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410953392339) (lf 1157562556744679498) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 9076707889463073259534) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252047979033116695) (lf 6862900443329807499280) (lf 1126030756914511980) (lf 1252047979033116695)) (node (lf 138001528610995) (lf 9298239989218691383372) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 74774038659080) (lf 8120901705) (lf 8120901705)) (node (lf 3490065) (lf 945838392368316438) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 7600896311467144855576) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1157536164438687758) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 7305586270103599759372) (lf 8523604059) (lf 8523604059)) (node (lf 3424565) (lf 16509747226) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92919001391241) (lf 3211639) (lf 9224281855247157641254) (lf 92919001391241)) (node (lf 1450033) (lf 9371765731446508404766) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 141303753916452) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 675618017215954958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 981886979388497978) (lf 1071965570348187718) (lf 26939175837705)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804051) (lf 17247928428) (lf 14832804051) (lf 14832804051)) (node (lf 115457138711704186097745982) (lf 891795194289274902) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330573028833030774806) (lf 8855211853688846254096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 9372026973210245202010) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 91268592222216) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326235) (lf 111055640756250) (lf 3326235) (lf 3326235))) (node (node (lf 161631296618535) (lf 8043492070646436053020) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 945838390623084566) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 801717702841630732) (lf 14966972575) (lf 14966972575)) (node (lf 3260743) (lf 91266713174052) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 7453376416366379712562) (lf 42333143965709)) (node (lf 11879686289) (lf 8043744273325080887326) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 1125991177113255974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654621749462) (lf 891790796242845710) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7674638256168252850312) (lf 1135039055815114819) (lf 130855440597066) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 8043618181331607306286) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 7748263089678137262088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105597) (lf 82471157006358) (lf 2105597) (lf 2105597))) (node (node (lf 10478020867438799962124) (lf 6641530511643681980440) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228243487) (lf 639588115115261964) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 7748542312855034740744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309861) (lf 1107976775717404698) (lf 3309861) (lf 3309861))) (node (node (lf 101716168335497) (lf 6862999529118679597084) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270279) (lf 10804822042) (lf 14564270279) (lf 14564270279)) (node (lf 2105567) (lf 9076545758776975998988) (lf 2105567) (lf 2105567)) (node (lf 3359055) (lf 108858899480612) (lf 3359055) (lf 3359055)))) (node (node (node (lf 918828892453707914) (lf 783705504496336912) (lf 8781596032871411892274) (lf 918828892453707914)) (node (lf 102266662445202) (lf 7527055302971760164908) (lf 102266662445202) (lf 102266662445202)) (node (lf 14027448525) (lf 1157540566243360838) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 7748434229762512535566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14295670937) (lf 9297843639466133225488) (lf 1071972167417954386) (lf 14295670937)) (node (lf 16711622809) (lf 9372080996614564446262) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 6124994647185017716744) (lf 135804653068439) (lf 135804653068439)) (node (lf 3449251) (lf 7453376400973216923670) (lf 3449251) (lf 3449251))) (node (node (lf 52228882882575) (lf 8855148807692109463576) (lf 52228882882575) (lf 52228882882575)) (node (lf 1056831) (lf 76973061971980) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 135249057988616) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 1107994367903711258) (lf 3244331) (lf 3244331))) (node (node (lf 7315234853) (lf 9372080982320913285148) (lf 7315234853) (lf 7315234853)) (node (lf 119860593524939) (lf 10805411866) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 9076689873965052117004) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 1108000964973576228) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 8781451911086266007590) (lf 872488965)) (node (lf 61026049777679) (lf 9371729702649489375262) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 141300800765988) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 1107962482066817036) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113811198828687) (lf 927836086473351212) (lf 9224281872839343685702) (lf 113811198828687)) (node (lf 65424633258007) (lf 7600896322462261133356) (lf 65424633258007) (lf 65424633258007)) (node (lf 117661972979858) (lf 1157555960211685458) (lf 117661972979858) (lf 117661972979858)) (node (lf 114852675792889672658288700) (lf 8781596013080202592270) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100615985504407) (lf 8043492064049366286352) (lf 100615985504407) (lf 100615985504407)) (node (lf 137451705696443) (lf 9298122896727891165262) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 1125974681820807176) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 10067214358) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 9371783742546483036184) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1071945231530573838) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 9076473701182937939980) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 135247849947162) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92369178460297) (lf 3408249) (lf 945847188998209574) (lf 92369178460297)) (node (lf 7583703087) (lf 8855274911780210950174) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 891803996489564198) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407238955171892) (lf 801718802353176590) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849072140) (lf 1135017065582231619) (lf 1071965570750857286) (lf 82209907429036952849072140)) (node (lf 135801968418967) (lf 9371873825534146887724) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 141303217029230) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 1071939182068449302) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416393367) (lf 7527055287578597376016) (lf 12416393367) (lf 12416393367)) (node (lf 12685058205) (lf 9372081032898448162936) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 97865662087176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473693) (lf 130849265975322) (lf 3473693) (lf 3473693))) (node (node (lf 100067236446375) (lf 9371657643955939688476) (lf 100067236446375) (lf 100067236446375)) (node (lf 1468220762355195970) (lf 82470620110870) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056863) (lf 9395535884) (lf 1056863) (lf 1056863)) (node (lf 3424585) (lf 1125991174495322148) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9887797121271134789636) (lf 3506557) (lf 8781541989675883348018) (lf 9887797121271134789636)) (node (lf 16174686353) (lf 9371927861033094037534) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 945853783786012705) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654554370230) (lf 78072573624334) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1728659) (lf 5756068777307456864272) (lf 1071967769371443274) (lf 1728659)) (node (lf 3825541145) (lf 9372026949020989390894) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 9224002615577585745928) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 7600761203478323494936) (lf 12684861581) (lf 12684861581)) (node (lf 12819325103) (lf 88520081489932) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 909801899304763400) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 945853783786012698) (lf 3227943) (lf 3227943))) (node (node (lf 828759099802173576) (lf 7600896313666168111132) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14564270217) (lf 97865192325146) (lf 14564270217) (lf 14564270217)) (node (lf 2105565) (lf 7748434228663000907788) (lf 2105565) (lf 2105565)) (node (lf 3539279) (lf 1126008766681628708) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43432789811215) (lf 1116971880478695440) (lf 11946262578) (lf 43432789811215)) (node (lf 64325524299827) (lf 9371729710346070769708) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432137) (lf 1157555959406379078) (lf 14027432137) (lf 14027432137)) (node (lf 1702429936701104186) (lf 9224173755661961019406) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 116560313385106) (lf 6862891436130552741904) (lf 1071972167820623954) (lf 116560313385106)) (node (lf 8254890043) (lf 8855419042361449857082) (lf 8254890043) (lf 8254890043)) (node (lf 9076798002144061571222) (lf 7748308125674411048968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 8781541974282720559126) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 6862963498122637312024) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 675618011645919246) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 639588114645499916) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 111058459639834) (lf 3506477) (lf 3506477))) (node (node (lf 90673421238059478307602444) (lf 6641602572536254922782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119860593516682) (lf 10805477402) (lf 119860593516682) (lf 119860593516682)) (node (lf 1957999) (lf 909804097791148044) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 16509747236) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1122313) (lf 3342703) (lf 108862791794726) (lf 1122313)) (node (lf 105015105872015) (lf 6863008537417445982238) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 2105380) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991998988336) (lf 675618011847245838) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 927837191354318991) (lf 1080958476085649452) (lf 945864781184254022) (lf 927837191354318991)) (node (lf 93696104730989123407757334) (lf 9297996777246626889772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610195) (lf 1157562557281550418) (lf 64327403610195) (lf 64327403610195)) (node (lf 140754468946140) (lf 135249460641806) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 118209782210711) (lf 6641602564839673528336) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9298239993616737894484) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 9127100424) (lf 16711885013) (lf 16711885013)) (node (lf 3424537) (lf 82471157596182) (lf 3424537) (lf 3424537))) (node (node (lf 29140078338053) (lf 6346391615862070296604) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 1157562552718147598) (lf 581699) (lf 581699)) (node (lf 14967070935) (lf 891789696731136012) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 135247850012698) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294652559497) (lf 3506553) (lf 130853024677926) (lf 900812294652559497)) (node (lf 3288670225) (lf 7600977379558972555294) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 11140382753) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440148023) (lf 9529671694) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697059469) (lf 981897974504865859) (lf 9224480031222948347974) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 9298122878036193493036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 141304022384756) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099197104318) (lf 747680004066017302) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50029859676187) (lf 9371783738148436525072) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 17247928353) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 9224173752363426136072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408159) (lf 801731996492808218) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 7527046286976412385308) (lf 1384489) (lf 1384489)) (node (lf 13826064583) (lf 82471156981782) (lf 13826064583) (lf 13826064583)) (node (lf 761889) (lf 1125976880844144652) (lf 761889) (lf 761889)) (node (lf 3195211) (lf 11945787428) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95118293049483) (lf 3408255) (lf 111062620389426) (lf 95118293049483)) (node (lf 168228903354419) (lf 9372080983420424912926) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 141299190431794) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710259286072) (lf 1125977980355772430) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537345171) (lf 6420151563962208682000) (lf 9224444004624952574026) (lf 10537345171)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 7453124191697502322696) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 747680008763654166) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 9297861658262689251352) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 141296639705100) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331868874) (lf 945830695786921992) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375401) (lf 1107983372787269658) (lf 3375401) (lf 3375401))) (node (node (lf 19998818348) (lf 9150422815860589019164) (lf 19998818348) (lf 19998818348)) (node (lf 12175256455500821782594) (lf 108860308766746) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1777825) (lf 9076599801972504543244) (lf 1777825) (lf 1777825)) (node (lf 3293523) (lf 1071967769371164708) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1216014782356914191) (lf 711654507528044572) (lf 137450899849266) (lf 1216014782356914191)) (node (lf 11363716799950966136882) (lf 7527082324569524437036) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 1157540566511796298) (lf 14027399313) (lf 14027399313)) (node (lf 139105067032763) (lf 891790798793261070) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30238650343447) (lf 7822122127965194256400) (lf 950380) (lf 30238650343447)) (node (lf 8254906427) (lf 9372026955618059157562) (lf 8254906427) (lf 8254906427)) (node (lf 1777753) (lf 9224047651573859532808) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7748542320551616135190) (lf 3293453) (lf 3293453))) (node (node (lf 999887088878010510) (lf 9371720692151699734552) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564861) (lf 78067741761550) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (node (lf 3522863) (lf 115455969345562) (lf 3522863) (lf 3522863))) (node (node (lf 103365905588364) (lf 7822194193255813709854) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551710733) (lf 141304022384666) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 945832894810177548) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473761) (lf 135247849947172) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 40133852274697) (lf 3482023) (lf 9076689888258703278118) (lf 40133852274697)) (node (lf 1071961176731410598) (lf 8043600158137004769310) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929465414) (lf 130849265975329) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753663541456) (lf 7453160223793056235534) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 26939175854093) (lf 837765192699297838) (lf 130855172161606) (lf 26939175854093)) (node (lf 101717107859607) (lf 8855337969871575646252) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531287651155116117) (lf 17248993398) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 2089087) (lf 9224480000436622770190) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419859607) (lf 7600833256674315042832) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 9371927891819419615318) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1125974681820889096) (lf 16711884953) (lf 16711884953)) (node (lf 3195163) (lf 9224480004834669281302) (lf 3195163) (lf 3195163))) (node (node (lf 1315079681447600132) (lf 7379409283991684235292) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679561) (lf 891795194289332246) (lf 1679561) (lf 1679561)) (node (lf 14967038159) (lf 1071933684510310412) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 891803990382395428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 111060205011083) (lf 3244411) (lf 1125991174495895590) (lf 111060205011083)) (node (lf 11879702697) (lf 9298077834343338311710) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 141298385125414) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672215) (lf 1107963581577773070) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697043081) (lf 1144027563506122819) (lf 945866980207509578) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 9372026947921477763116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 630578717038575624) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 945838390623109142) (lf 1056893) (lf 1056893))) (node (node (lf 1270064574955225115) (lf 5829873772398985314328) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341883) (lf 88519813136392) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 891787500258377736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522847) (lf 11140382746) (lf 3522847) (lf 3522847))) (node (node (lf 89462576903014139050622984) (lf 9371720694350722990108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1477229061658452038) (lf 1157560354231730198) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 106390194915959185433296928) (lf 91268860657676) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342667) (lf 1125997771565187108) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552868493) (lf 3539327) (lf 9076707909254282559538) (lf 112711552868493)) (node (lf 102816619585683) (lf 9372026945722454507560) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448785) (lf 909835981346619425) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410315055288) (lf 7748380186566983991310) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295474323) (lf 7600743184681767469072) (lf 130855977467986) (lf 14295474323)) (node (lf 12416622745) (lf 9371864823832450269238) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 639585921662042120) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7748434234160559046678) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870927) (lf 6420178589958019465240) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 9395511308) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 9224317867551502254088) (lf 6241869853) (lf 6241869853)) (node (lf 3506473) (lf 13288128538) (lf 3506473) (lf 3506473))) (node (node (lf 3288703013) (lf 9150566931048665137180) (lf 3288703013) (lf 3288703013)) (node (lf 120410416455883) (lf 115454224113690) (lf 120410416455883) (lf 120410416455883)) (node (lf 2900034) (lf 108861046964236) (lf 2900034) (lf 2900034)) (node (lf 3424597) (lf 14093533220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 96216999387275) (lf 774706001822973982) (lf 9224443991430813040690) (lf 96216999387275)) (node (lf 103366442524850) (lf 8043591158634331406380) (lf 103366442524850) (lf 103366442524850)) (node (lf 12470404365078758056002) (lf 1071967769371164705) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1144052860663316666) (lf 9224263827654508593166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1252030385236410391) (lf 6198817656675055681552) (lf 135255903092846) (lf 1252030385236410391)) (node (lf 67623924949019) (lf 8855392030659290234956) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 891787497707880456) (lf 5973401625) (lf 5973401625)) (node (lf 3293455) (lf 909809595886157846) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 7895990173451506008088) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 801718802353233934) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 675616911664529420) (lf 16980353181) (lf 16980353181)) (node (lf 3277107) (lf 1126015363751493658) (lf 3277107) (lf 3277107))) (node (node (lf 3288719399) (lf 9150359766565317345310) (lf 3288719399) (lf 3288719399)) (node (lf 14027432139) (lf 141298384551972) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740299874350) (lf 9224317869750525509644) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3162467) (lf 135247850012708) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 17314627588) (lf 3342691) (lf 7748434242956652068902) (lf 17314627588)) (node (lf 7449468967) (lf 7895990176750040891422) (lf 7449468967) (lf 7449468967)) (node (lf 14027432077) (lf 141300532297764) (lf 14027432077) (lf 14027432077)) (node (lf 139654084813006) (lf 137448349712396) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 96217938911371) (lf 783720897659125804) (lf 8781560015069509140550) (lf 96217938911371)) (node (lf 65425170161715) (lf 9371765739143089799212) (lf 65425170161715) (lf 65425170161715)) (node (lf 118211795902611) (lf 14094180434) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732084797) (lf 9224281842053018107918) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87421443301523) (lf 7526983229984559317008) (lf 1126030756914561134) (lf 87421443301523)) (node (lf 104466222637234) (lf 9372026965513663807564) (lf 104466222637234) (lf 104466222637234)) (node (lf 5973286937) (lf 1071931485487054856) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 8781596017478249103382) (lf 3522833) (lf 3522833))) (node (node (lf 1319071) (lf 8043618169236979400728) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 945844441963970574) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 7748308127873434304524) (lf 6376087583) (lf 6376087583)) (node (lf 3473717) (lf 16778215450) (lf 3473717) (lf 3473717)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 115459861659686) (lf 110511187435657)) (node (lf 3288719405) (lf 7600896314765679738910) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 137449758998564) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867061) (lf 9076473702282449567758) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361882121) (lf 1080966172667043898) (lf 108859436662854) (lf 44531361882121)) (node (lf 135802505322675) (lf 8043708252224643252268) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 141303753916524) (lf 1745107) (lf 1745107)) (node (lf 115457138711701987074490430) (lf 945838390623027222) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84628054252200188107210760) (lf 9150359758868735950864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 9298276037806919712880) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 747672312182259720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 115454224138266) (lf 3375389) (lf 3375389))) (node (node (lf 161631833489447) (lf 8855148809891132719132) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 1157540563022135318) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 891789696731217932) (lf 17114587295) (lf 17114587295)) (node (lf 3293511) (lf 1071947978161569828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 7748524321546269409330) (lf 42334217707533)) (node (lf 16174686381) (lf 8855419026968287068190) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 891810587452260385) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139654621749430) (lf 909805195020763150) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7674638256168252833928) (lf 1144046255204073539) (lf 13556940874) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 9297996778346138517550) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 76974940848136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105593) (lf 1107967979624366102) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958042) (lf 6862891440528599253016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 675616912134291468) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 111059801817096) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326245) (lf 1125991174495322138) (lf 3326245) (lf 3326245))) (node (node (lf 101166882300070) (lf 8043591149838238384156) (lf 101166882300070) (lf 101166882300070)) (node (lf 13490512009) (lf 17247272986) (lf 13490512009) (lf 13490512009)) (node (lf 1826977) (lf 9224119711366920847372) (lf 1826977) (lf 1826977)) (node (lf 3408207) (lf 1071965570347876388) (lf 3408207) (lf 3408207)))) (node (node (node (lf 918828892453732493) (lf 810727102260609040) (lf 945853786067976242) (lf 918828892453732493)) (node (lf 102266796662930) (lf 7600842279266732589100) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027448521) (lf 17248600134) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 97866064740366) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14295670941) (lf 5829873768000938803216) (lf 115456506429522) (lf 14295670941)) (node (lf 1531963) (lf 8043744288718243676218) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 6567716504954852261896) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457285) (lf 7748524306153106620438) (lf 3457285) (lf 3457285))) (node (node (lf 52231030431767) (lf 9297870665461944008728) (lf 52231030431767) (lf 52231030431767)) (node (lf 499745) (lf 141296640294924) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 1071931485890396168) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 1126008766681628698) (lf 3260715) (lf 3260715))) (node (node (lf 7315365933) (lf 6346436652957855711262) (lf 7315365933) (lf 7315365933)) (node (lf 981897982156300426) (lf 17247862810) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1639378441600868396) (lf 9224263826554996965388) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3359067) (lf 1126015363751493668) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 9076599816266155704358) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 6862999530218191224862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139655) (lf 115459526115364) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654017433774) (lf 9076870017950147264524) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 783713206245908618) (lf 954857684640227372) (lf 115462009143366) (lf 783713206245908618)) (node (lf 65425170161703) (lf 8043618180232095678508) (lf 65425170161703) (lf 65425170161703)) (node (lf 119860996235410) (lf 1108000967859552338) (lf 119860996235410) (lf 119860996235410)) (node (lf 114852675792889672121417788) (lf 9530343438) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118208171548823) (lf 8855148803294062952464) (lf 118208171548823) (lf 118208171548823)) (node (lf 137451571470514) (lf 9371909873022863589454) (lf 137451571470514) (lf 137451571470514)) (node (lf 16711885015) (lf 801715503818375176) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 130851950936086) (lf 3293463) (lf 3293463))) (node (node (lf 29140078370853) (lf 9372026936926361485336) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 1157555955648282638) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 76968230076428) (lf 8523604047) (lf 8523604047)) (node (lf 3391803) (lf 137447141638170) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109961364504713) (lf 3424633) (lf 9076743931454231822374) (lf 109961364504713)) (node (lf 3288703017) (lf 9150422816960100646942) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 891803994342080550) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 891790796242763790) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 1080976068271767619) (lf 9076870049835984470086) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 1157560360137310318) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445881521099734106334) (lf 82471156924438) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563877001) (lf 9371765723749927010320) (lf 14563877001) (lf 14563877001)) (node (lf 16980091061) (lf 10805583898) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 801715507710803976) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7784923162) (lf 3490077) (lf 3490077))) (node (node (lf 11678318759) (lf 6862945485923151052828) (lf 11678318759) (lf 11678318759)) (node (lf 1468220762757849154) (lf 88520753250326) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778273) (lf 76973061996556) (lf 778273) (lf 778273)) (node (lf 3457353) (lf 891810587452260388) (lf 3457353) (lf 3457353)))) (node (node (node (lf 86321394720907) (lf 3539325) (lf 9076689894855773044786) (lf 86321394720907)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 945853786940391474) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1071934784022020110) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 5829855753602429288464) (lf 1107996566927278154) (lf 12013723795)) (node (lf 8120639529) (lf 9371765743541136310324) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 639585915622244360) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 7453232285785140805654) (lf 3195139) (lf 3195139))) (node (node (lf 14832345229) (lf 7895909108658213191704) (lf 14832345229) (lf 14832345229)) (node (lf 12819325087) (lf 141296639623180) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 9076707886164538376200) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260711) (lf 11945787418) (lf 3260711) (lf 3260711))) (node (node (lf 101166882300040) (lf 7896044218846057807900) (lf 101166882300040) (lf 101166882300040)) (node (lf 972891882211819656) (lf 141299189956634) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810593) (lf 97865930522636) (lf 1810593) (lf 1810593)) (node (lf 3195219) (lf 945866977925742628) (lf 3195219) (lf 3195219)))) (node (node (node (lf 43433863553039) (lf 1134986279256612880) (lf 130853829984306) (lf 43433863553039)) (node (lf 64324987412517) (lf 6715425585324827770924) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 1157560357452955718) (lf 16174948557) (lf 16174948557)) (node (lf 1702428837122097210) (lf 7453376396575170412558) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 116560313417874) (lf 7379400270195359711248) (lf 1108000964973854802) (lf 116560313417874)) (node (lf 67624059232283) (lf 9150566947541339553850) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076770979996205891734) (lf 675614718144200712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 891795197376643094) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550765582) (lf 7822194189957278826520) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 401441) (lf 1157507577135939598) (lf 401441) (lf 401441)) (node (lf 16980353243) (lf 639588115316588556) (lf 16980353243) (lf 16980353243)) (node (lf 3359023) (lf 1107996566926999578) (lf 3359023) (lf 3359023))) (node (node (lf 103365905588364) (lf 6862963501421172195358) (lf 103365905588364) (lf 103365905588364)) (node (lf 1679437) (lf 17247928346) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 9076707888363561631756) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375457) (lf 16778215460) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 13745036271621) (lf 3375473) (lf 891803992932794406) (lf 13745036271621)) (node (lf 131404458746023) (lf 7527091324072197799966) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330891) (lf 7248052257) (lf 61029271330891) (lf 61029271330891)) (node (lf 13577380161132323012656) (lf 6124994650483552600078) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837191354310794) (lf 1116987273641484332) (lf 9076743949046417866822) (lf 927837191354310794)) (node (lf 101717107957927) (lf 9371783753541599313964) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045651) (lf 2105452) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754468946108) (lf 137448483930126) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 819742003801809042) (lf 6862963493724590800912) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124077) (lf 9372026969911710318676) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 74774038741000) (lf 14564368537) (lf 14564368537)) (node (lf 3473689) (lf 1107967979624955926) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447624741) (lf 6420178592157042720796) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 614467) (lf 82465788272662) (lf 614467) (lf 614467)) (node (lf 14967070927) (lf 945832893064888332) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 137447141703706) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3539321) (lf 11141021734) (lf 9597722763)) (node (lf 7583703081) (lf 7822338308443889827870) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 11141390374) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826975031351) (lf 78072573542414) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015049) (lf 1080977167783411779) (lf 115462277578826) (lf 97316511015049)) (node (lf 9076653869361651925158) (lf 8855419034664868462636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1157562559697469558) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881518900173848766) (lf 801723200399769622) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 50031738724379) (lf 7600977371862391160848) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 630578716837249032) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 7453376393276635529224) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440927) (lf 891803990382395418) (lf 3440927) (lf 3440927))) (node (node (lf 26940786663461) (lf 7600833263271384809500) (lf 26940786663461) (lf 26940786663461)) (node (lf 14362935495) (lf 88520753315862) (lf 14362935495) (lf 14362935495)) (node (lf 1056857) (lf 6567788564747913576460) (lf 1056857) (lf 1056857)) (node (lf 3244363) (lf 97863783039012) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112710479093899) (lf 3441023) (lf 909824988512075826) (lf 112710479093899)) (node (lf 168229171789875) (lf 6641602578033813061672) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 1157555958064201778) (lf 5436465169) (lf 5436465169)) (node (lf 13872528070710125068344) (lf 6567788565847425204238) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12147957907) (lf 6641512492847125954576) (lf 1107996566927343690) (lf 12147957907)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 7748272096877392019464) (lf 135804653068499) (lf 135804653068499)) (node (lf 3260675) (lf 8781397859094644441110) (lf 3260675) (lf 3260675))) (node (node (lf 17044242358287) (lf 9371648634557661675544) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325175) (lf 747686058225090572) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 8781596009781667708936) (lf 1810525) (lf 1810525)) (node (lf 3408169) (lf 1125997771565187098) (lf 3408169) (lf 3408169))) (node (node (lf 19998916652) (lf 9297996768450533867548) (lf 19998916652) (lf 19998916652)) (node (lf 1486230763086635074) (lf 111055640731674) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 2105553) (lf 9224173754562449391628) (lf 2105553) (lf 2105553)) (node (lf 3342675) (lf 111058459639844) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1216014783430656015) (lf 774704902311346204) (lf 1071954575231909938) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 7600869300864496861228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 13556596769) (lf 16174948497) (lf 16174948497)) (node (lf 140204578660539) (lf 8781541969884674048014) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47830836387863) (lf 7895909104260166680592) (lf 16509747308) (lf 47830836387863)) (node (lf 67624193450011) (lf 9298239987019668127816) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401685) (lf 74769206820872) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 111060741341206) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609750) (lf 6862972505321892069400) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1564857) (lf 88520215789582) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 639588120148426764) (lf 14832803997) (lf 14832803997)) (node (lf 3162419) (lf 1071972167417741338) (lf 3162419) (lf 3162419))) (node (node (lf 12617883788) (lf 7895981169550786134046) (lf 12617883788) (lf 12617883788)) (node (lf 12249124504285802504266) (lf 91262015537185) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1648386740367253582) (lf 8781596011980690964492) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3490145) (lf 137447141638180) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 40134926016521) (lf 3506545) (lf 9224263840848648126502) (lf 40134926016521)) (node (lf 1071953480082833550) (lf 8855256897381701435422) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100948774286038799349235726) (lf 130852689133604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541424) (lf 82472901722126) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 44531361898509) (lf 1144009971319988270) (lf 13288505414) (lf 44531361898509)) (node (lf 135802102669479) (lf 9150485875051465343020) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368595) (lf 16778535034) (lf 14564368595) (lf 14564368595)) (node (lf 69827243729007) (lf 82465788215318) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 963870386419851410) (lf 7822194185559232315408) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 9372026971011221946454) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 6567788562548890320904) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244315) (lf 91262015537178) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 7526983236581629083676) (lf 1368103) (lf 1368103)) (node (lf 1745097) (lf 1157533965952270358) (lf 1745097) (lf 1745097)) (node (lf 17114587351) (lf 1107962482066145292) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 909818389160312868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3277179) (lf 9224443984833743274022) (lf 1155085)) (node (lf 11879702673) (lf 7896134291938117009438) (lf 11879702673) (lf 11879702673)) (node (lf 131405532684431) (lf 91267250044961) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672183) (lf 1125977980355690510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6493974569610265067656) (lf 1080983764853276739) (lf 9076743951245441122378) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 9298276000423524368428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 6567671468958578475016) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056889) (lf 10066624534) (lf 1056889) (lf 1056889))) (node (node (lf 1270064576834273307) (lf 6198808653873847435288) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309039) (lf 17248092168) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439179) (lf 8781541966586139164680) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 91266713174042) (lf 3178789) (lf 3178789))) (node (node (lf 10920724719606218145800) (lf 6862972507520915324956) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12101460473106039095304) (lf 1125982378402258966) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827037) (lf 747674511205515276) (lf 1827037) (lf 1827037)) (node (lf 3391821) (lf 909835981346619428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 774704907479523466) (lf 702640711203520528) (lf 9224281861844227407922) (lf 774704907479523466)) (node (lf 837769598330101906) (lf 9372080988917983051816) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965257) (lf 1157536168196784198) (lf 7583965257) (lf 7583965257)) (node (lf 140754200232120) (lf 91268994875406) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14295670931) (lf 7895891089861657165840) (lf 14093811794) (lf 14295670931)) (node (lf 16711622837) (lf 9371900852629469298742) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 9076437670186895654920) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 97866601611286) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915343) (lf 6641539518842936737816) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 10805673996) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 9127690248) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 108858899480602) (lf 3522857) (lf 3522857))) (node (node (lf 7315267629) (lf 9298140883638609985564) (lf 7315267629) (lf 7315267629)) (node (lf 113813212455051) (lf 141301337702426) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 891789699281633292) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473749) (lf 115455969345572) (lf 3473749) (lf 3473749)))) (node (node (node (lf 113809185431691) (lf 837756396606275614) (lf 9224480020227832070194) (lf 113809185431691)) (node (lf 1499191) (lf 8855247897879028072492) (lf 1499191) (lf 1499191)) (node (lf 1522263958689046594) (lf 1157555959674814538) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 138555311210682) (lf 7748542316153569624078) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1252047977422454807) (lf 6346391609265000529936) (lf 16509747316) (lf 1252047977422454807)) (node (lf 8254873627) (lf 8855401037858544992332) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 909801896485797896) (lf 5973385289) (lf 5973385289)) (node (lf 3408145) (lf 9076707893861119770646) (lf 3408145) (lf 3408145))) (node (node (lf 270367) (lf 8043564126041450856472) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 1157522970298957838) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 675616912335618060) (lf 1826911) (lf 1826911)) (node (lf 3309875) (lf 884762) (lf 3309875) (lf 3309875))) (node (node (lf 3288719375) (lf 9297933719155262193694) (lf 3288719375) (lf 3288719375)) (node (lf 114912724082829) (lf 97859890610209) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 9396125708) (lf 140203907735759) (lf 140203907735759)) (node (lf 3195235) (lf 137447141703716) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 1204363) (lf 3178861) (lf 97867675353126) (lf 1204363)) (node (lf 7449600047) (lf 8855220868584682405918) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 111055640756257) (lf 14832738445) (lf 14832738445)) (node (lf 139654084812974) (lf 1071933684510982156) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 113810124955787) (lf 837764093187670060) (lf 909835984165224518) (lf 113810124955787)) (node (lf 30239992635415) (lf 7379535393577343860780) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953375891) (lf 17248698450) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727732019261) (lf 115458251046926) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 100615582834835) (lf 7822131135164449013776) (lf 9224480053213180903534) (lf 100615582834835)) (node (lf 1126004373065261234) (lf 9372081008709192351820) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901657) (lf 74774575529992) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 945838392905187350) (lf 3211543) (lf 3211543))) (node (node (lf 1319069) (lf 8855274908481676066840) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 9529729038) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 82472767504396) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 130849266565146) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261177481) (lf 3277175) (lf 945847188461338662) (lf 110512261177481)) (node (lf 3288719401) (lf 7896044219945569435678) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 141304022384676) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528305913909) (lf 9224047654872394416142) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44533509398537) (lf 1135009369000796218) (lf 1107994367904022598) (lf 44533509398537)) (node (lf 100617327796375) (lf 8855364991469339918380) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777877) (lf 137449758998636) (lf 1777877) (lf 1777877)) (node (lf 140204578889967) (lf 10066542614) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10330573028833030774792) (lf 9297933711458680799248) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 9372063014101892137072) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 7453286321284087955464) (lf 67626206978075) (lf 67626206978075)) (node (lf 3391773) (lf 294938) (lf 3391773) (lf 3391773))) (node (node (lf 161631833538599) (lf 9150296715071022415900) (lf 161631833538599) (lf 161631833538599)) (node (lf 12027664488512367419458) (lf 10805755926) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778333) (lf 909804095509135372) (lf 778333) (lf 778333)) (node (lf 3342663) (lf 91267250044964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 108863597101106) (lf 42334217805837)) (node (lf 11879653521) (lf 9150566932148176764958) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 909824986230177825) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136356019486902) (lf 945833992576598030) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1237139) (lf 1144050653250650179) (lf 135253487173706) (lf 1237139)) (node (lf 3825639449) (lf 9371783754641110941742) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 8781280757807751200776) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 1125982378402283542) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 7379400274593406222360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 1157507577001721868) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 909801898767892488) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162407) (lf 891810587452260378) (lf 3162407) (lf 3162407))) (node (node (lf 96768366002312) (lf 6863008536317934354460) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912455614601) (lf 141298384551962) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 7305712370893166362636) (lf 1810649) (lf 1810649)) (node (lf 3457359) (lf 108859436351524) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171471) (lf 918813493921603600) (lf 9076743938051301589042) (lf 1171471)) (node (lf 1482805) (lf 8855220876281263800364) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 141300532609094) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 801718806245687310) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 98966516727954) (lf 6346382602065745772560) (lf 1108000964973789266) (lf 98966516727954)) (node (lf 4094124083) (lf 9298122885732774887482) (lf 4094124083) (lf 4094124083)) (node (lf 9076798002144061571270) (lf 7305586267904576503816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 108861718052886) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431759) (lf 9371657641756916432920) (lf 52231030431759) (lf 52231030431759)) (node (lf 466993) (lf 1157555955514064908) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 1125974681821544456) (lf 8389369885) (lf 8389369885)) (node (lf 3309867) (lf 13556596762) (lf 3309867) (lf 3309867))) (node (node (lf 7315234829) (lf 7895963155152276619294) (lf 7315234829) (lf 7315234829)) (node (lf 113263389532298) (lf 130852689133594) (lf 113263389532298) (lf 113263389532298)) (node (lf 1639371844329504812) (lf 7748542315054057996300) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3391835) (lf 15972810788) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 9224173768856100552742) (lf 2483134469)) (node (lf 97318524477583) (lf 7896017198347805163550) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 294945) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 9224443970540092112908) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764490) (lf 963864884029186092) (lf 945864780647383110) (lf 927828394321764490)) (node (lf 65424633159703) (lf 8855274919476792344620) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130453138) (lf 1157560358258262098) (lf 119861130453138) (lf 119861130453138)) (node (lf 114852675792886373586534460) (lf 130851414065166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118209782161559) (lf 9297870661063897497616) (lf 118209782161559) (lf 118209782161559)) (node (lf 137451705688242) (lf 9298239990318203011150) (lf 137451705688242) (lf 137451705688242)) (node (lf 14564384921) (lf 909801896485879816) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 10067279894) (lf 3326231) (lf 3326231))) (node (node (lf 24741763391493) (lf 9372080980121890029592) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105505) (lf 141296774578190) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 747674506507796492) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 1108016358136594458) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438246537) (lf 3449251) (lf 9224317884044176670758) (lf 109962438246537)) (node (lf 3288702993) (lf 9297996769550045495326) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1157533967026012198) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 909805195020681230) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 1135019264605519939) (lf 9224444002425929318470) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 9298113870836938735660) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254355) (lf 1126030756914511905) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445881521099734106302) (lf 1107967979624284182) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7969822190145161576584) (lf 8043618164838932889616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992669) (lf 2105377) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 8781451894593591590920) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522845) (lf 135247849357338) (lf 3522845) (lf 3522845))) (node (node (lf 12215189671) (lf 6641602571436743295004) (lf 12215189671) (lf 12215189671)) (node (lf 118211393167559) (lf 141297311383574) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1071933684510392332) (lf 761945) (lf 761945)) (node (lf 3490121) (lf 909824986230177828) (lf 3490121) (lf 3490121)))) (node (node (node (lf 95117487743115) (lf 3359103) (lf 9224263847445717893170) (lf 95117487743115)) (node (lf 32439284441139) (lf 9372026940224896368670) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 11946696754) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393785) (lf 78073110495246) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161207443) (lf 6198790635077291409424) (lf 1126010965705195594) (lf 14161207443)) (node (lf 8120639513) (lf 8043618184630142189620) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 639585916293333000) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 7748380190965030502422) (lf 3219847) (lf 3219847))) (node (node (lf 14832607389) (lf 8043483061248158040088) (lf 14832607389) (lf 14832607389)) (node (lf 17114325179) (lf 76968230133772) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051466) (lf 9224281838754483224584) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3309863) (lf 97863783039002) (lf 3309863) (lf 3309863))) (node (node (lf 3959808045) (lf 8043618171436002656284) (lf 3959808045) (lf 3959808045)) (node (lf 1663051) (lf 108856349040666) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 801717706734059532) (lf 1777873) (lf 1777873)) (node (lf 3227987) (lf 13556596772) (lf 3227987) (lf 3227987)))) (node (node (node (lf 43433863667727) (lf 1143993478645571600) (lf 11946328114) (lf 43433863667727)) (node (lf 64325524299813) (lf 6862999537914772619308) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 1126008766681628705) (lf 14027432081) (lf 14027432081)) (node (lf 1702429936633724986) (lf 7748524301755060109326) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 116560313417880) (lf 7526974222785304559632) (lf 9224480037820018114642) (lf 116560313417880)) (node (lf 4228341811) (lf 9298140900131284402234) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061472918) (lf 8781325793804024987656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 9076689879462610255894) (lf 3211529) (lf 3211529))) (node (node (lf 122606218043535) (lf 7895981166252251250712) (lf 122606218043535) (lf 122606218043535)) (node (lf 1056817) (lf 78067540377614) (lf 1056817) (lf 1056817)) (node (lf 14832853149) (lf 6567680478356856487948) (lf 14832853149) (lf 14832853149)) (node (lf 3457327) (lf 1126010965704917018) (lf 3457327) (lf 3457327))) (node (node (lf 12617908397) (lf 7527046288075924013086) (lf 12617908397) (lf 12617908397)) (node (lf 59928820162635) (lf 141303753916442) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574767) (lf 9224281840953506480140) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408225) (lf 130849266565156) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 40134925950981) (lf 3441009) (lf 8781541983078813581350) (lf 40134925950981)) (node (lf 131403384938639) (lf 7822239229252087496734) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 8657928228) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132188794928) (lf 6567716508253387145230) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1187857) (lf 1135001672419401772) (lf 9224317901636362715206) (lf 1187857)) (node (lf 101717107957911) (lf 7896107278036934131756) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531274456747122770) (lf 17248927854) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1153060609606779068) (lf 1071934784022609934) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 963857191877664914) (lf 7379472327789397770256) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124061) (lf 9372081013107238862932) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 74774575611912) (lf 16711885001) (lf 16711885001)) (node (lf 3490073) (lf 9076870023447705403414) (lf 3490073) (lf 3490073))) (node (node (lf 1315075283132653572) (lf 6641539521041959993372) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 680003) (lf 1157516373765963798) (lf 680003) (lf 680003)) (node (lf 17114587355) (lf 9395453964) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 1126035154961088538) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 3187075) (lf 1071947978162143270) (lf 13624254603)) (node (lf 7583703057) (lf 8855355976573503766558) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 11141128230) (lf 131405532717199) (lf 131405532717199)) (node (lf 1684412239320891446) (lf 1071934784021938190) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114908697059465) (lf 1117005965339246659) (lf 945866979670638666) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 9150666019036560490540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907539) (lf 5239505895649074839560) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105473) (lf 891795194289356822) (lf 2105473) (lf 2105473))) (node (node (lf 50031738740763) (lf 9372026932528314974224) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1157502079175065608) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 7748524298456525225992) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473695) (lf 909818389160312858) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174565) (lf 8043555121041219354652) (lf 31338833174565) (lf 31338833174565)) (node (lf 14362984647) (lf 82472030076950) (lf 14362984647) (lf 14362984647)) (node (lf 729121) (lf 7305658327697637818380) (lf 729121) (lf 729121)) (node (lf 3260747) (lf 1071954575231434788) (lf 3260747) (lf 3260747)))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 8781560004074392862770) (lf 95118293082253)) (node (lf 168229171806259) (lf 8043618178033072422952) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 1157560356110778418) (lf 5436448841) (lf 5436448841)) (node (lf 140754200477912) (lf 7305658328797149446158) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14295441555) (lf 6862873421732043227152) (lf 1126010965705261130) (lf 14295441555)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 78074452492296) (lf 122609976631447) (lf 122609976631447)) (node (lf 3285391) (lf 747680009300525078) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870935) (lf 6198817661073102192664) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 891801246301208588) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 945830696323792904) (lf 6241869901) (lf 6241869901)) (node (lf 3424553) (lf 909835981346619418) (lf 3424553) (lf 3424553))) (node (node (lf 19998916654) (lf 9371783744745506291740) (lf 19998916654) (lf 19998916654)) (node (lf 1486237360156401730) (lf 111061479538714) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1712289) (lf 7453376395475658784780) (lf 1712289) (lf 1712289)) (node (lf 3375445) (lf 1107996566926999588) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1216014783430770703) (lf 837755297094647836) (lf 1125997771565662258) (lf 1216014783430770703)) (node (lf 12416622771) (lf 7822230229749414133804) (lf 12416622771) (lf 12416622771)) (node (lf 1728595) (lf 13557047370) (lf 1728595) (lf 1728595)) (node (lf 139654890217690) (lf 891790799330131982) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 47832447000599) (lf 8043483056850111528976) (lf 16778215532) (lf 47832447000599)) (node (lf 3959840795) (lf 9372026963314640552008) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 747672307484540936) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 909809595349286934) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619609742) (lf 7379481339386699038744) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 747686058359308302) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 8781289767206029213708) (lf 16980353229) (lf 16980353229)) (node (lf 3195187) (lf 115456506216474) (lf 3195187) (lf 3195187))) (node (node (lf 103365905588364) (lf 8043555122140730982430) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249052440094493458444) (lf 91270269943844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740367253550) (lf 945832895347048460) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3514795) (lf 1108016358136594468) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 40134926082057) (lf 3539313) (lf 7748542329347709157414) (lf 40134926082057)) (node (lf 1071961176731410574) (lf 9150404802561591132190) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 130850541649956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731607728) (lf 675618016679084046) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 26939175854089) (lf 1135007169977540662) (lf 135253218738246) (lf 26939175854089)) (node (lf 135802102669463) (lf 8043699245025388494892) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368595) (lf 17249026170) (lf 14564368595) (lf 14564368595)) (node (lf 69826975227967) (lf 747680004065935382) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1253401) (lf 7895981161854204739600) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 9372081014206750490710) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 97859890610202) (lf 3277083) (lf 3277083))) (node (node (lf 30239724216359) (lf 7600770212876601507868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1745101) (lf 909809593067249686) (lf 1745101) (lf 1745101)) (node (lf 14967038111) (lf 1125976880844062732) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 945847186716147748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 15944059559941) (lf 3309947) (lf 1107976775718043686) (lf 15944059559941)) (node (lf 16174686383) (lf 9298086841542593069086) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 141298385190950) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905775308983) (lf 747675606019506190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674566190327676371080) (lf 1144034160575987779) (lf 9224317903835385970762) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 9372062976718496792620) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 7305541231908302716936) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056881) (lf 82470620135446) (lf 1056881) (lf 1056881))) (node (node (lf 1270064576834289691) (lf 6346382606463792283672) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309023) (lf 1071945231127920648) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 9076689871766028861448) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227941) (lf 1071947978161569818) (lf 3227941) (lf 3227941))) (node (node (lf 10920724719606218129416) (lf 7527055294175667142684) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1477229061658451976) (lf 1157562553255018518) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1827033) (lf 8781397853597086302220) (lf 1827033) (lf 1827033)) (node (lf 3457357) (lf 945864778902454308) (lf 3457357) (lf 3457357)))) (node (node (node (lf 918820095555379338) (lf 711647910458277904) (lf 115460666966066) (lf 918820095555379338)) (node (lf 102266796671155) (lf 6641611587432091074604) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436416017) (lf 945864778902454305) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 7305712371992677990414) (lf 2056315) (lf 2056315))) (node (node (lf 12147990681) (lf 8043465042451602014224) (lf 135254024044626) (lf 12147990681)) (node (lf 12416524441) (lf 9372026953419035902006) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 675614712641273864) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 801723204292198422) (lf 3350935) (lf 3350935))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 9396297740) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 130851011411976) (lf 8389369941) (lf 8389369941)) (node (lf 3162411) (lf 1071965570347876378) (lf 3162411) (lf 3162411))) (node (node (lf 4094009381) (lf 9371927859933582409756) (lf 4094009381) (lf 4094009381)) (node (lf 120410282221707) (lf 2105370) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 8781541968785162420236) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359063) (lf 1071972167417741348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 96217938927759) (lf 954849988058832926) (lf 7748542346939895201862) (lf 96217938927759)) (node (lf 31339772796951) (lf 9150395803058917769260) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522266157712302146) (lf 141300801110090) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139654822838458) (lf 111060204470286) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1252047979033067543) (lf 6420178585559972954128) (lf 130849669234796) (lf 1252047979033067543)) (node (lf 94905178124558541550665754) (lf 8855419052257054507084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 945830694041632776) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 9224281846451064619030) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 9297942723055982067736) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 891790796242821134) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 6124994649384040972300) (lf 6376087639) (lf 6376087639)) (node (lf 3326259) (lf 15972810778) (lf 3326259) (lf 3326259))) (node (node (lf 7449485359) (lf 9371720695450234617886) (lf 7449485359) (lf 7449485359)) (node (lf 14832738507) (lf 97867339808804) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735727) (lf 130851279847436) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228003) (lf 1126035154961088548) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 1196170) (lf 3244397) (lf 801732000385220646) (lf 1196170)) (node (lf 7449468943) (lf 9297942726354516951070) (lf 7449468943) (lf 7449468943)) (node (lf 990906280989769868) (lf 111061479538724) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957436039342) (lf 76973599457292) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 113811198697611) (lf 918828887084392492) (lf 9076707920249398837318) (lf 113811198697611)) (node (lf 65424633258023) (lf 7527109346167288709164) (lf 65424633258023) (lf 65424633258023)) (node (lf 119861130461395) (lf 141301337915474) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329366109) (lf 945833994321805326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118207768879251) (lf 7895918111459421437968) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004373065261234) (lf 8043744299713359953998) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 1107960283042889736) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 9224317875248083648534) (lf 3227927) (lf 3227927))) (node (node (lf 1319065) (lf 9297996766251510611992) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 17248141326) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 675616917167456268) (lf 8523604055) (lf 8523604055)) (node (lf 3522871) (lf 7785512986) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 8781596026274342125606) (lf 110512261243017)) (node (lf 3288719377) (lf 8043618172535514284062) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 891803990382395425) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 78067741704206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907356971112272592904) (lf 1144016568389754938) (lf 1126008766681940038) (lf 82209907356971112272592904)) (node (lf 135801968418983) (lf 9298086849239174463532) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810645) (lf 141304022384748) (lf 1810645) (lf 1810645)) (node (lf 140204578824415) (lf 82470620053526) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10268893321) (lf 9371720687753653223440) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 9372081028500401651824) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 7748434226463977652232) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440925) (lf 7248052250) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 9297870667660967264284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468216364308684866) (lf 17248206870) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778329) (lf 945832893064970252) (lf 778329) (lf 778329)) (node (lf 3408201) (lf 1107976775717404708) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9887797121270329483268) (lf 3441021) (lf 891810590002561074) (lf 9887797121270329483268)) (node (lf 16174686377) (lf 9298140884738121613342) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 909824989921361970) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144050661371592886) (lf 9529753614) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1466515) (lf 1144052852273938499) (lf 137452510462026) (lf 1466515)) (node (lf 8120639541) (lf 8043744282121173909550) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 9076428662987640897544) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 6567788570245471715350) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958028) (lf 7526974227183351070744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325111) (lf 76968028749836) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 8781559980984648679432) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211559) (lf 909824986230177818) (lf 3211559) (lf 3211559))) (node (node (lf 101166412513416) (lf 9371765730346996776988) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027399305) (lf 97859890585626) (lf 14027399305) (lf 14027399305)) (node (lf 1810641) (lf 7453286323483111211020) (lf 1810641) (lf 1810641)) (node (lf 3490127) (lf 1107994367903711268) (lf 3490127) (lf 3490127)))) (node (node (node (lf 25840603766799) (lf 954842291477438480) (lf 9224317890641246437426) (lf 25840603766799)) (node (lf 31339638579237) (lf 9297942734051098345516) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 1071965573770756166) (lf 14027448465) (lf 14027448465)) (node (lf 1702429936701104218) (lf 9076599803072016171022) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 116558702772370) (lf 6420169578360718196752) (lf 1126015363751706706) (lf 116558702772370)) (node (lf 4094124059) (lf 9371909862027747311674) (lf 4094124059) (lf 4094124059)) (node (lf 8191327264458147414166) (lf 7453160220494521352200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 891795196839772182) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 6641602569237720039448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466977) (lf 141296640360460) (lf 466977) (lf 466977)) (node (lf 14832853205) (lf 9224479997138087886856) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 111057922768922) (lf 3326251) (lf 3326251))) (node (node (lf 59926403915789) (lf 8043537107742221467678) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860459298954) (lf 141303216979994) (lf 119860459298954) (lf 119860459298954)) (node (lf 1639378441399271468) (lf 111060070252556) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3539291) (lf 950308) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1170955695131000837) (lf 3309935) (lf 7748524314949199642662) (lf 1170955695131000837)) (node (lf 131403519221927) (lf 8043591150937750011934) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 1318948) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946257) (lf 9224479999337111142412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927837190414786698) (lf 981879282807103532) (lf 8781596043866528170054) (lf 927837190414786698)) (node (lf 93694038668630720082395158) (lf 9150422824656682041388) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1126015363751493665) (lf 1744981) (lf 1744981)) (node (lf 139105067049149) (lf 9530408974) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 100615985488019) (lf 6420241635954756255760) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 9372081009808703979598) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 945830694041714696) (lf 14564368585) (lf 14564368585)) (node (lf 3408153) (lf 1071939182069121046) (lf 3408153) (lf 3408153))) (node (node (lf 29139809902597) (lf 6198817663272125448220) (lf 29139809902597) (lf 29139809902597)) (node (lf 9445588753034933305504) (lf 1107974028549603342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 801717702841548812) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 1126030756914511898) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109962438312073) (lf 3473785) (lf 11140956198) (lf 109962438312073)) (node (lf 7583703085) (lf 9371783745845017919518) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 909818389160312865) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827109511223) (lf 945833992576516110) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 79724190736521) (lf 1144026463994478659) (lf 1126008766682005574) (lf 79724190736521)) (node (lf 135801968320663) (lf 8043744281021662281772) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 1157562559160598638) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099733975230) (lf 1125982378402201622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32437673631771) (lf 9297996761853464100880) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 17247862817) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 9076599799773481287688) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359007) (lf 137447141048346) (lf 3359007) (lf 3359007))) (node (node (lf 12215238823) (lf 6862963500321660567580) (lf 12215238823) (lf 12215238823)) (node (lf 117661570236615) (lf 1157555956185153558) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056861) (lf 1107962482066227212) (lf 1056861) (lf 1056861)) (node (lf 3539273) (lf 945853783786012708) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112709673787531) (lf 3383707) (lf 7748542335944778924082) (lf 112709673787531)) (node (lf 1378133375436881971) (lf 9298275992726942973982) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 17248436274) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 1107963581577854990) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 6346364587667236257808) (lf 1071967769774112842) (lf 14161436819)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 6567680476157833232392) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 91269531746326) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224588) (lf 8855139800492854706200) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 88520081571852) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820241098) (lf 115457848393736) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326247) (lf 1071954575231434778) (lf 3326247) (lf 3326247))) (node (node (lf 163831125229612) (lf 8855274910680699322396) (lf 163831125229612) (lf 163831125229612)) (node (lf 50033081294923) (lf 108862456250394) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 8781451896792614846476) (lf 2105561) (lf 2105561)) (node (lf 3277139) (lf 111057922768932) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1215997190170869775) (lf 1134990677303123992) (lf 135251876560946) (lf 1215997190170869775)) (node (lf 11363464596172608782372) (lf 7379508371979579588652) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948553) (lf 1157562556476244038) (lf 16174948553) (lf 16174948553)) (node (lf 140204713140443) (lf 108861181181966) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 15972810860) (lf 1237015)) (node (lf 4228341787) (lf 9371927876426256826426) (lf 4228341787) (lf 4228341787)) (node (lf 9076798001593970114710) (lf 9076473698983914684424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 9224263832052555104278) (lf 3244301) (lf 3244301))) (node (node (lf 855771900802154638) (lf 8043555118842196099096) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 96718788214909369626001440) (lf 88520215707662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 7453124193896525578252) (lf 14832804045) (lf 14832804045)) (node (lf 3506479) (lf 14093533210) (lf 3506479) (lf 3506479))) (node (node (lf 11812577420) (lf 7600833264370896437278) (lf 11812577420) (lf 11812577420)) (node (lf 59929625469003) (lf 137449758998554) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856700463) (lf 115458116829196) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440993) (lf 7785512996) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 22541666230281) (lf 3457393) (lf 891803993469665318) (lf 22541666230281)) (node (lf 855780697969049742) (lf 7896026205547059920926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 17247862820) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 7305586271203111387150) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9346855575561) (lf 1144008871808360492) (lf 13288439878) (lf 9346855575561)) (node (lf 135802102669491) (lf 8043681230626878980140) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262711230546) (lf 2105460) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140754468700348) (lf 9076870019049658892302) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 963870386017198226) (lf 7527046280379342618640) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107771) (lf 9298140915524447191126) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1107960283042971656) (lf 14564270233) (lf 14564270233)) (node (lf 3522841) (lf 9224443976037650251798) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681179164676) (lf 6862900449926877265948) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14295867593) (lf 1157522970835828758) (lf 14295867593) (lf 14295867593)) (node (lf 14967070879) (lf 76973061914636) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 801731996492808228) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 91267250618406) (lf 13624270987)) (node (lf 11879702701) (lf 9150503881753393463326) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 17248337958) (lf 131406606491847) (lf 131406606491847)) (node (lf 1684415537855774774) (lf 78073110413326) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 97316510998665) (lf 1135020364117164099) (lf 8781596046065551425610) (lf 97316510998665)) (node (lf 9076626847213796245654) (lf 9298239971626505338924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 630578716367486984) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 909809593067274262) (lf 1056895) (lf 1056895))) (node (node (lf 1270046982769180699) (lf 9372080975723843518480) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341791) (lf 88519813054472) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 108860778528776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490079) (lf 945847186716147738) (lf 3490079) (lf 3490079))) (node (node (lf 22542605918217) (lf 9297933718055750565916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 141297311449110) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 7748380185467472363532) (lf 663585) (lf 663585)) (node (lf 3293515) (lf 1107983372787269668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112710479126669) (lf 3506559) (lf 909824989048946738) (lf 112710479126669)) (node (lf 102816619602099) (lf 9298239969427482083368) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 1157562555134066738) (lf 7583965261) (lf 7583965261)) (node (lf 140754200477880) (lf 7453232281387094294542) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147990675) (lf 7526956208386795044880) (lf 14093746258) (lf 12147990675)) (node (lf 12416622761) (lf 9371846809433940754486) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 639585921125171208) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 7453286328980669349910) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915351) (lf 6346391613663047041048) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 945844441829752844) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 9076743914961557405704) (lf 8389369947) (lf 8389369947)) (node (lf 3457321) (lf 945864778902454298) (lf 3457321) (lf 3457321))) (node (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 1486237360290619458) (lf 141300800765978) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 9445732885817342951584) (lf 7748524300655548481548) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391829) (lf 1126010965704917028) (lf 3391829) (lf 3391829)))) (node (node (node (lf 87420906365067) (lf 918820090991370268) (lf 9076870038840868192306) (lf 87420906365067)) (node (lf 12685058227) (lf 7896017206044386557996) (lf 12685058227) (lf 12685058227)) (node (lf 50033618231379) (lf 17248632906) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654890217658) (lf 9076689875064563744782) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 47832447049751) (lf 9371648630159615164432) (lf 15972860014) (lf 47832447049751)) (node (lf 8254873651) (lf 9372081006510169096264) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 801715503818293256) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 8781559988681230073878) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843072142) (lf 7600842268271616311320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 1157516373229092878) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 9224011624975863758860) (lf 14832738461) (lf 14832738461)) (node (lf 3227955) (lf 1108000964973576218) (lf 3227955) (lf 3227955))) (node (node (lf 1433647) (lf 8855211861385427648542) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504204) (lf 91268122460196) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1648379043718479918) (lf 9076743917160580661260) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3539297) (lf 1126030756914511908) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 9740205152083120300036) (lf 3309941) (lf 111061815083046) (lf 9740205152083120300036)) (node (lf 1071961176664227982) (lf 9297978755151535980574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929432590) (lf 141303216980004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663295664) (lf 8781325797102559870990) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 44531361898505) (lf 927843783054745658) (lf 137452242026566) (lf 44531361898505)) (node (lf 105015642841255) (lf 9298077842039919706156) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804051) (lf 141303216980076) (lf 14832804051) (lf 14832804051)) (node (lf 115457138711704186634616894) (lf 801723200399687702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330573015638421454856) (lf 8043555114444149587984) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685107381) (lf 9298239996915272777818) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278219) (lf 7748380183268449107976) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293467) (lf 108856349065242) (lf 3293467) (lf 3293467))) (node (node (lf 1324087980348211239) (lf 7895918118056491204636) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14228750536) (lf 1157536164975558678) (lf 14228750536) (lf 14228750536)) (node (lf 17114587343) (lf 747674506507878412) (lf 17114587343) (lf 17114587343)) (node (lf 3227975) (lf 11140382756) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740957921293) (lf 3342715) (lf 1125991174495961126) (lf 24740957921293)) (node (lf 11879686313) (lf 8043735266125826129950) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 1107976778603741222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204310192311) (lf 801718802353258510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 1117024657037197379) (lf 13556875338) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 9372080991117006307372) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 7453115184498247565320) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 1071939182068531222) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 1157555955245629448) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 9224263824355973709832) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260709) (lf 91267250044954) (lf 3260709) (lf 3260709))) (node (node (lf 97318121824393) (lf 7600842270470639566876) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399367) (lf 2416189466) (lf 14027399367) (lf 14027399367)) (node (lf 1827025) (lf 747674511742386188) (lf 1827025) (lf 1827025)) (node (lf 3490125) (lf 13288128548) (lf 3490125) (lf 3490125)))) (node (node (node (lf 918828891648401546) (lf 774698305241579536) (lf 945853785531105330) (lf 918828891648401546)) (node (lf 100067639189650) (lf 6862972516317008347180) (lf 100067639189650) (lf 100067639189650)) (node (lf 7583965201) (lf 945864782056669254) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 7453286324582622838798) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14295474329) (lf 8855121781696298680336) (lf 137453047332946) (lf 14295474329)) (node (lf 16711622825) (lf 9372062982216054931510) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 675614713312362504) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 9224173760060007530518) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 8043492068447412797464) (lf 34636696838159) (lf 34636696838159)) (node (lf 516129) (lf 17248124940) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 9127755784) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 108859436351514) (lf 3195179) (lf 3195179))) (node (node (lf 3020201997) (lf 9372026939125384740892) (lf 3020201997) (lf 3020201997)) (node (lf 120410416439435) (lf 7248027674) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 891789699818504204) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 115456506216484) (lf 3424599) (lf 3424599)))) (node (node (node (lf 113810124972175) (lf 1116979577060089886) (lf 111063962566726) (lf 113810124972175)) (node (lf 65424767508531) (lf 9297969755648862617644) (lf 65424767508531) (lf 65424767508531)) (node (lf 1522266157846519874) (lf 1157560357721391178) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2072701) (lf 909805197302775822) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044239291973655) (lf 6641539514444890226704) (lf 1108016358136594540) (lf 10256777044239291973655)) (node (lf 138001394393267) (lf 9150666036628746534988) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 9127018504) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 115458787917846) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 9371765728147973521432) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 909805195020738574) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 6567716507153875517452) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 950298) (lf 3391797) (lf 3391797))) (node (node (lf 4228243495) (lf 6862972508620426952734) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 97865192325156) (lf 13758980237) (lf 13758980237)) (node (lf 132507191861423) (lf 9396191244) (lf 132507191861423) (lf 132507191861423)) (node (lf 3260771) (lf 7305712385186817523750) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p32864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c0908163138d1d6e1c5838103d9056e374875a80b32b6c35f86c315be0e2c1c0892b02b6038406f8acb138e0b1c02c81f482b72b6c35f86c315be1b040ad8ae092572b6c35f86c515ba1b0c56f86c115c22a0c2ee8ca102b7188c937405980761afc3628add0d862b7c9368ad70a021b0457086b524d2056c2ed892b00b22b62937c0e115952b6e35f86c315be1b045708adb0c42325a415c0d3000d056e36086bf15c20c742b286c515ba117c11a81810d862b7c35a838d0ca620a441586df0dc21c9437e87ef028a02a42dc815b00ca4934510416381de1b0435f8ae10d6a17041c683790aca0c742dc836f02c605cc510526d8d7e1b0457086c515ba324c2ed839915b149ae32e830898e314d46385269863a1594329868d24cf20a4932c845108546e68dc81a28f031e044168846a4c71ba438b4c1796c6077c60b5261818a05ca92fc38106f244c4183525d87260f4a92dc2f722f91f3e23f80030f9e20343695259a312069292bc28522e944ee26c83b48da307443b086d10ffa44ea92ac6bf0b3e175a929c56d029d26de1a58174863715642be922086270c6c18b8313136d0c6e4d7831b13a5494627b86bb05860cec318924f86de19449118792a44348840a3522b8b821afc915524d86f217040ba41e9862607a2925c035000d48ee0c2856d247549261a78239034e085a923c18506460d1c1c75245869e0984913524389121522920c0c704bd48fe11b81f0a47b031c181523b8b26175a30fc6c508de187a91cc6c50c3d48de1ec8440a46b1e441b751198bb244640e85233800212e41d2523189a20ed2916c463245a175a917c3d9080d485e90b836e82e3060c0b8522d87821102915c605088d48a637487f6a44f069c15852258bd20872911c6e1105548862dc8725108a1fb290fd1ff028148762dc84950fda1f5e42287d68fe71b9c3f985b8a43714d436a47bf9f8e12e47f041e98ab6177c0f4476980a6001a1fbc5bd088107a60f483f70ed21fd43df5219839a04da90bc78f109b213c426521587b21522909c7190e0b20dc38252119fc614c47eb520f868e48361a481aea41704f43e6871b90461c6a904c13f01c9481e180829f04c548165a88b4f071d309611f832703d5308e6118c25071d480e0c391ef0b9e0e3a900c82d0f0105be0c1816ea3ff1cac1b786e70f2d47f62ba8696a3f70d1c18151f581ca47d407551f98e3a47de4068762a3eb144c8f751f387d6018a8f8c1870a2e04b28f7c187025947b61a483088d9b1c14366875f03a947ae0c1834b02dd1bce37988370f6147a634091e4a3cf1ecc3e651e5827a19ac38f91e38fd220f28f0c0750dea1e7a8efc07523bb1d2437ac8230de9476e3528648a3b3032400346a38d6e162c35151d78d6e1a8a8eac8450e49474e35e861323a30dbc40b88190f29473e35c86bd0bc54736251848a8dab000409e871d0daa1ed41eb51cb8f9a472641188388fbb213c3ee47c1909e1f028e3c75d100b20d44025153a2a6455a364c1d10eba1b2440285e6a38b46240d051c38ff617623a5c74b0e13203438451c18d8a1b0435f8b0f0bda2c32898c19b0d8a1b0435f85c90b820e2c1bc913122fe19d43018605042e021c21a8549237f033c003515d8fd21e8a3a7d15d07ad1b3e36780028dbb1d3c23f86dd0fa546f610081d4a37702bc04651b9a2d61d128dbc391224146d60638006a3671b743b351b18eca46be00191ad8db21b5a8d5c3d722a607528d4c6dd0e9d469e1ca919ca34b20dc37951a3872210448aa5175a2ea06928cfc395233d468636286bf0c05467e25b919d875611fc8cdc79d106e1f2a3d9c8230f6544c636086bf226219d2363c6c70005453e0068198a2671d840ca86d10e791d0e36e8742a263453c64286c10d7e19dc171913105c60e5488d9132a3330e5423e5197a2d61d72898c395223644c289ac003226a06628c6c255231a1de28cac3950c461884129917b08f9464e3f487d0a32320343e7518f840607428c6c6d50ffe0e542ec518b85ea45828c4c5d90e8e20dc3fd5187818a001a8c2c47d23071f3c36a916ea3030f74003517f8d821afc1c08379060619da8bec39508fe09548bdc7d10fd21dea8bcc2090349453e36086bf0a8e453c33b5177850e45862ec916104a945d63a386cd0eea09528b9c7750d9a1d1c0d15171850e09528b7c7ff0bb145960649164a2db1dcc8b5c8350e75035e06b8006a2d3459c8b085d8a2cf09ac1295165894603aa8a6c3932299458e2ec825322c31ffc8afc80d0ef10f561ea915d80061ecc41186cea2b7446c0e951598066023a8abc39307a945568a483d6a29f0b8c8a78c94a2a71d948a8c7e90f6d453e88687610da21ff489d8c76a29b45241ea514b8ebe1b343a381a0a293448c3d9514784f606928a2d1290f61450e36186bf09ae19028a0c2f504a944fe01980af011d44f60678262a2770e4c2ec51398196001a89bc197000644d639d88350d8d44ce88681d303c2307a898d10d193d44be0198006a25b17641d5912b8ff644a641b879ca24f176488c81d4a24b208c3b051238da244863fe85d8a23f190415484e6a23b1364246511b8bb244663b088230ff9445e101910d222b0694889c75f222320dc3a3510f84062eba886c20303a9442e1c8839318b511e61ca8478a213116c1198612a20f0e2c1c381a70385) (ReplayFast.packedGroup 6 0x2c9435a85d3071a0e2c085810d149a0164161833d06de049c061893504624a0452c40998f221cc438786c10d7e1b14593831d02fa00743618b250d6a174c1c6838b0c460b1c053898b01c6169c27b850116362bd45db810b021a293402c833d06de05ac03280bf126a027436286bf0b9e0e1c1ae8231013229640b58027149a042c8f7409d8d7e1b143618b2501c6140457a84f71636169c38780a713160b1c3c887310d822c9c18e817d003a1ad45a2810b021a293402c833d06de05ac118809d14b2009c59a40e38d7e1b0c3628b25058e1b0459386230d6a20a432940a7858e05f42828120803b1b0435f86c5164e1b0c592803b020e262c0bf8505059a00743c3801d0d821afc3628b270d862c940718ad10c461bec00380c5176d007636086bf0d8a2c9c3618b2501c62b443118647149a041c4c582cd0a0a00ec35a838706f203bc0788059003a0ad4315864f10521b7c3928271014e277a138c17f0aca4a12053c6bf0d861b14592810713160b3428286b50d822c9c0718ad10c4603bc3238a4d01e201641c38379003a0ad4315864f10521b7c421877f06320e0413886fb000e03645f58b130aba1a2432e82f9014d1bee36086bf0d8a2c9c3618b2501c62b4431186fa803b1b1435f81071316191c52680f3163603bc3608b270d862c940718ad10c4600742e785c1045a13a406780072412277c37dc05100a62ae437d8aa0845b1b0c35f82a70c85038e56d86bf0d861b14592810713160b34282817f00761b0459380c701c6001c0198b31024a1c3c38886df0dc21c9437e928513be01440258053157224d4550822d08b202b2598c6c50d7e174c1c6838b070e00440e580c114b2005c49a475790321d5a564c17f24f1038e36086bf0d8a2c9c2b2855d13be038c589484186de048c3c987a3905a1c42323c6d90c8e001a3c3c9df0aca4a144bf81208dff1e4c1b746d9871a1bfa323c5c1071a0de493040a7860e2bc200ec01d230e1b1435f838d07160de401986d9042e49345648a4d00ce24d4027804d15422b740538c38803b1afc36281071316007432386d9000e1b1435f85c1071a0e1c1bc80c702e60ac452680f100b11e161c38381018e09e236cc6c10d7e1b1459385c90b820e041bc8033006a2ddc89883090a9a2e4457886631641191e00e86bf0d8a17041c6837900ca05dc5268153014e2f1200ec01d172a1b1435f80a716d6191c564910f08761822323cb95014e2dac35f86c507160de410c843b0c05029e36286bf07160de403280a6803b2e5436286bf07160de400e8b6b014f085c323401d972a2e6c083878503ee007403286bf0d861b14592810713160b34282817f0076230c00880af024624d4014802b0e2206c41db86e103421bf43a680a70db2114c3d183a68f0b2e5435f86c515921814887464784022b22147c6c50d7e174c915860882cb1c4441686fc803b174c2e7838b070e07241e5801c820f059408386c50d7e001c01980351662277c14782918d821afc3628b270d862c94310862316260384568410781de1b1435f86c1164e1b0c59286b50206034408381050196033452689df1636016432384f70c620b0c19e8bed191a3154098812f232a2bc4327925f10660a443748786851f1b0435f86c5164e0c742b2838d249a293407786c3164a1ad42e485c107020de45f58b8d026204bc0ac8b2115e21534181865d2262092c3448c3d10820a9437580590f0a0b0c147416587160e1c1c0837902ca480a598c6c10d7e1b1459386c319422c920b2c03b02ca001c1c686c10d7e1b1459386c3164a1ad42e485c106f2032406a80d301a205cc5898ad113be29342ae862106322cc49428beb0e5604c43738b211092152c32e868882cb0e3436086bf0d8a2c9c3618b250b820de40198177149a05944ef8ca181be014c0288b1315422ae431086fb8bc232820b2c17b0066004401d86c10d7e1b1459386c3164a1ad41c5838106f2159418e92850e4a1b7c3a987910eb62ae40b28a59059608ac1b78341067a0cdc564805915e2085c8fd819b04ae06e40c58ad082cb1afc36186c5164a009c0108af5126a08b436286bf0d822c9c2b2845d0d6a14040be87ed0b72162458d87910df60c742e78387015a02a4008801902ca262c1b791ef0586043402c47158fea1c52946c037000d4a2e6318c77081e3252944c10d23dd4a1e1578642a50b0c740a3528381921222940c38b070e072a93fc5b901521b943f8527d8e5e1faa93dc711105a1fba37fc03324991b9637286fe8fcf1ba43f3472f909e1cba5ebc5330a5e2f5a93cc12512fe051a93bc6370eea49d641b8820a4e709ec31b517ba2f60942369c6d300051e063c08270a4e3049c062811695bf319464384b719452b7636286c10d7e2b7456f8b26a4df14bc92d526d8a66496a934c0c312692c0e00d8b3a95c3139c3204adf8bbe2afa56ec6c50d7e2b7200ec6c50d7e262c52c8af5003a2cea56ec5db0bc22ae256dc387070209e2381c6e90e052b660db8c3695af005c59d4acb82a62e1a550c75b0d7e1b0458286c516062a842ee8c92950744ac2ec49c78ff217624bfc725108a1c3a495c6e5102d058e40c87aa80b31afc3628add24da2b5c22d86c315be1b04570875b1506177435a822f0c2a205c37287f10f2a205437087111942188c565805912fe0b340bf8adb0a02)) (q (ReplayFast.packedGroup 6 0x4820b0c407073d04b609686c10d7e0e2c1c08c110db2031c8978b5f03d6077c55f412d825a2e1a0afc3c3039504b60af86c10d7e0e342e7838b070e30440b0898d04662cec09681cb0dfa2b6452d46fd8db21b0435f838b070e0a940d681cb02c21bf236ccc9718221b0435f8387070209e4627826b15a508ce36086bf071a17041bc812702ee2e9c3958a5082c308cc008816084671b0435f838d0ba60e2c1c380c103961c3a0b0c23307862cea0afc23307421b0435f86c31652007457b845b0a021e441dd87ab10321c4c596815f131a0b34092415f8d7e1b040af8ad3003a1b0c5948af70f222cb459d845b0a0208cc1d083bb0f5220b43f786b5071a17041bc812701c203740bb8ba7162a278452881610abe16e20afc791003a1b0435f86c316522bdc59d8b2d192e304422d850104660e841dd87ab10321c4c3d687f50f2e1ad41c685d30b820e2c1bc82c70c4a09b40928b15131a0354093800702ee2e9c36c8a5102be02fc1b78235126d1e4636086bf15ee0e342e9838b070e004406089370036072c52d4787a312068a375c8030bb108ce35f86c10ba60e2c1c6823301821bac49b477f87fe00d402e47118f361eba37dc55f159108ce37d8233003a1b0435f86b5071a174c2e0838b170e318c3c887110c26117c2288457126e2c3c58280bf07fe1102388c0110d821afc40b88190e222634093877e8e231c4c4178b2d18c61b0435f86c316521ad42e785c1059a141432881230c5612fc07787108467007436086bf046608d452d8025126d1bee36086bf0efe1e1c37d47918d821afc2e985c10bd2105c2238b0e8f0f1dfc00e86c10d7e2bdc22d80110d862ca428080ef02fe0b3409187170f361ebc1de477f8d821afc2e08379071a05dc5288b87174e1cae0a98bdc8e03206c3fa87008e4b08d422f80a88e2313b458e470f926e2b5c52d46d98d821afc36c803314a22b2c5ee46fd804e263237dc12713191bae36086bf0ba6173c1c5838703960f2c52d8b0315ed1ba60f08c108dcf07845e146e18fea1caa36fc3c3005d027e04f89dd13aa04d44d4409f813e28bc0988aee8ca7033488e4497892e0bec17a8c568c8f1ba439c449797e20bdc5e5405995422b7402c4307a3a21852071c3c30059027e099812f1491027617d81d280b31afc1c5838116c607c402c88f7008a249a02cc041008626e200ec6c50d7e17241c68381003a01640a789de81330f0c0154059803a1b0435f86c5164e1b0c59285d3071a0e2c1c3838106f20264077809d0186480c49a898b00b22a840208b35002e29645b3862315a2309456e8b6280b3174c00e80590b92101a04ec6c10d7e1b14593831d0aca1b0c5928011013a2c4c071809f1316141424b429182fa0c1a04fc0e300b21b0435f86c5164e0c742b2817d003a1ad42e985c907160e0414881430e561b9c424868d03ea027a071c059013203bc36286bf0b9217041c6837902e629340988b210946152204ec059013203bc36086bf0d8a2c9c18e85650d862c9435a85c90b820e341bc862109fa02740b98a4d02622c842a685490cba11d434488470dc2038a04ec6bf0d861b1459284fd0d822c9c310831d0aca05f40a1809d0e4d18c627e849782fa0b34183c12512fe050a06dc17d01b5041e0be865d01b714e43f186eb0e46050a02cc09901de007436286bf0b820e341bc8173149a016459081310b062d2c06d898b0d7e1b0c3628b25059a14143608b27063a15940be801d0d6a174c1c6838b02861c9436f870f0fda04942dc8011014649a206dc6bf0d8a0de42e0809901de0e340b98a4d0262041a02cc6bf0d8a036c02c898b020f0a445f5405981b61afc36283790b820264077838d02e629343608b270d862c942e480f3163601640838b13090219dc2a540598d7e1b143618b2501b61b0459380591626041e3108bea81c71f6424b40db8d7e1b141bc85c1013203bc1c68173149a0e040978af101b62c4c93580e281b71afc36283790b820264077838d02e629340978af100b2262c0a9829101b600dc5c640db81b6001a02cc6bf0d8a0de42e0809901de0e340b98a4d0d822c9c3618b250d6a173c2e48505059a03cc0788b1b00b21204274854b0c561974083862315a209c612b8ada820f0c742b2868924ce193a06dc6bf0d8a0de42e0809901de0e340b98a4d025e2bc43608b27063a15943618b250d6a173c1c080c7060e19742a380e31626036c06a8ad11316188c163850501e61a2458d884309d21b7c31588290c9d038e36086bf0d8a2c9c18e85650d862c9435a862109fa1a24053c847013b1b843ec84988133026436f8725013a029c35f86c5003a0e041c581f503ca2ae2053c6bf0d8a00741c0838b03ea305c55c409f880e2b74550409d8d7e1b143608b27063a159404dc17d028d026635f86c502fa1b0c592870f0132262c28282cd0241026604c8291176d026600e86bf0d8a174c1c6838b013224d409380c281331afc36186c5164a027458d84f70fda1cc43608b270aca05f400e86b501320d6c16180590212049c52685890b7205ac04f809b1669026641486bf0d8a026456886c3164a027458d84f7014e1e443608b27063a05f435a838106f20dbc148864f0c6201640848a4d066e2bc412b8302814f1b1435f823114b2049c940409d8d7e1b143c886c1164e0c740be801d0d86) (ReplayFast.packedGroup 6 0x1a22345c6b90d150f461c983d087af0e4c1eb46118d7a18423b8c79b0ee11cb63cd872c8f5b1fd43e3478d8fea1eb239bc7f50e6d000e3c680028efb1e343be47218f1a1c82386c78d0e191c7e3f4871e8e171fa438546f18fd21bc2007c819001d1f1640c87c48f7b20643de476d90321db23efc82d0fbd1f6641687d88f5320b43d447d5908a1f923ddc8450f751e2e422878a8fa3213c3f1471d901a1c723dbc823100d1bbe41186ee8ddb20dc37645d9900217622dcc7f70b711ebe3f885b88f2f1fbc2dc47958fda16e2371c7eb0b710dbe3cb836e8db71e541b7400f8dc6003a001c6db00051b2e365800288f70e5423d447f872a11fa0b3c17b02cd05a60bd81688157060405543ab87220eaa0b5c17b02d51e762ce87e68f33164c40b47938d7e21223c7c189124d0e360c487ae86330c641c6472583021c9237ec5590df91de60c292528ec3060c4db47558d8247f2359c98b2381030e0c480c2817b062405e40bb831202ea060c189018102fe0c480be829f06140a74177830605da0b9c18302e51876362861c8c371b1430d46198d8a1862358c6bd22111a5e36086968cb71b0c32d46af8d7e1aca32cc6c30cb1195e36186568cab1b0c32a4175830605d2356c6bf0d611aae35f86ae8d2b1afc35646938d7e1aaa348c6c10d2911f6360869288931b0434843d38312210a1d3cc31186a06ec1b7879305db20b43aa426784aa2edc0e941fb83ee07841c985d922c21fec40087fd0ffe0b8c17282ed05ea20dc3f48823101a20843db87d1100e1de4128826704d611f439d84a9096a12dc2568c3520220e9c72d8449076a07ec28f84090ec20f4a23ec39322c20bd479e4449872611f48ab84490ab607ec3b047898c1a1024303476187da30ec3a3c36f0b7248a43cc43a7971a3cca0cec19d20a20a1c1d38ad721650e9e1d390b3050e0e543ea43a7840207dc1438fd11f963f3c721839522ee176417181cd0ff620043fe88370fd2208c41087d1100e0e9c39dc63708fe1a6428e8b90874f12a425b8b8d1f7506765c0906920ba0e4c0ce83a70daf078488c43a787262fec5ff85d910021ff43f488230f6e1f443b081d103aa076c0f183a705160a041b7878f0f32213c3cd87890fee0bf4298847f08fa455c25a84ad0ab60fb42dc43a7872649620cec39303ee08045ed81e10bb21fec40087f9106e1fa441a879d0e8e1b5c39d83a704f60a340ce8195032600340058265189a313c7318edb1b9634a40628127006602bc93880e5011e00ac0a5872a874f08040fb81a31cc606c40db8d29000600346e58033015e023c071802d081241141db83a697b708041c98fb51c7e176440087e90fa22f6c5f685311e392fb61c9847e97d71e3c1b74bdb895212dc5c68faa97af0dbc3cd8798977309540ea8bb7a3ee1de25d1c033015e017a5cdc67f0cf52e4633c867f0bc618343024b8d88760ed25c0c28717020e4c8bb82f51e492e061c987d58bb21fec40087ff106e1fa440687470dae1de40d18251031e000a224c39322ae11fc1eb8449089a12d425b841f0f821f52224c39322ae11fc23e83ef095a1262221c391096e2e0210fc4490b7e110a10dc21b06ea087a500c15314011dae427876a95c3190c1578ae08e331e7441b8718970314bc8ce4a658d861afc321827b14c92cee36186bf0b9e170459d4b6b8cda478c3db4b25964a103c5c04a658bb220048b087e914922992541c39115052d9e34d883896cb1a0464b4b6384d6064a5a5c15323c11be63f486f8968b12fc1d54b3ba23e190a59ac6c10d7e151c33a4825901a209241dc80d10752c9e5938caa966301ac03689069653197c6584b2596522c946344b2d87220eac894875e9653105420b8c5a964f31a425b8c88964b104463d4b1f906e1e7458ec391074d2c6e5eb8c7117b52c662e485c10a992c2e36286c1003a2c7c3308ae896130e441d585f7160f202c3cf4ae78d02176433591c90ff92b9636086bf16122c2c32f8b06949b1b0435f8a4d14922b9c32f8ae49017208c4054b17906a1cec0ca4b158a62467a589c69b0cd92c3e2ed8aa0949b1b0435f8a4d15c520e6336912310712c160d28b03800646b43a64af78bb2000c8d6880095b72b6c5818c6a95b72bdc56d4b0398c212ec5cd4af7896e12fc5d14af5854a046a578cc7725161c5a56ec40903ee182256dcc8d09722ee256cc66d239611fa56bc39524b12b4e25f912c95a309ec8b047678ece19b43c6883e95970e441d580030f3a20dc3654abf872212dc55cd18308fd29963e8847e94c70a148b04a5b8d3617e252cd1b103a9202641b8808949b2c5c3308b1894931994331812c93c3327c2078c6493bf0bec89349dd94ca17ac53149d5950e26bc0208912931b0fc40f2898c93732d940f28c9e931b454c0e9498b8be217bc00e497f97ce0bec657493387264522494c929126601b448149358bb244ac1d34717872646aa388c12507761c4438b4927848202fa424c5950d65210e23982490181205e2309236900711a42b485d68c271af430947e7830e042c0bb47af88e202fa3d5c0cf09191e4618e868a8e7316ec2df84068e5714242cc84630bad1c3e0bd844d00da16e493e816a8dfb05f418a813302851b660b385370fce1ce2346c4f901e604820a3c1810082158c0a3438d8d721574313868c84670b3428285b924f6))) (q (q (ReplayFast.packedGroup 6 0x17d431981a4850331341408fc3096e2002140c281189a20061c985d9232645f2140cc4d1832307423a8393079a197425484ad097612d475f819d0196470c2ec91212222454489288011b5a44bc7948e4b0a6208048de9157238a06940e882e707de0fb41158280996306dc6584c4d872617648c98c4d0fde07841c99121224a07441018f7c989b07841c99121224a074c17181d1040608044e3916b08ea0f3432e84bb033a3c2c74680cb225e09846fe8265229d1a7610381d083f707ec7cf44138a4e104c1eb4295840a1a742fa41fb852a31340f08393224244940e887b70bb245440fd8d21072607ec2ec91930fde470c89483eb24a6123c93e5281881e0eaa93ec39f076e3ccc20783a4989b0a540f08393224244940e887b70bb245440fd8c4d1a4349742f785e4989b0e4c2ec919307d611ec24791e3189a34828f1c00b235d208e0f091e2852b12d425d84ad096e49f40f08393224244940e982e3138e45ac2ec91510e3e208c14a527d89520e4c1da84090bb245441eb85311e7149ee28f8281034949e614681a4a4e70a1c5dc526b81963a6a934c73706dd499e88491c2a28b45141eb5109a25249d488483aaa4c31024802525f84020692145d11503a10a0614582810e8d1ebe3e287aea4a70e4c3ff524d8a161962922c51d08fd48de8cb81d0a45309ac128522186f607b2650c5e9194207ea904c2e304f6098a12ec26505c60972650d2090bd20f3423a865d033a32841c985d9224245448c991250f6e1fbc913922099430e4c25b8ca11f7e032c0f085d92242454489287b703a2489c1008dd9225e39ba904c5e9079a11d432e819d072617648a89121224a1edc913919324121fbc910522783ca0fc48f1d1e30a3a455a910cf251b2a07840e88201018e44bc718521f83c20662904c4a9076a102421d83d70a623c9471881e1240708040e851fd824e00ba8fbc32b0ea9478e0e985e705c62e6a8f0c79523aa1bf28e8c27b239706c40d647ff8ffe17628e0c76503a146b68a283aaa3370ea48cd847aa3571c24369519f85fe09828cec2d105690a0e1718282a32b1a9c301515385c6074a39dc73b22a5460e1db83a8a2fb1fbc794517b835e0a9482482f51eb9454e1ca8fe503c2176489089c7232644948b581d103ee454c84c84b70fde3df28a9c1ab036206540058d5d1efa45261e18c6aa2573eac1d38e3ea247389c1d38f1ea23f12dc25d8eb4a23b06bc0d5827b0c6e1a643058605221f119479d5109881218dc802c6990c153cee12392389d9f1a649394cb18016065239dc3950e7617648a891931e4a14c43f783d7095212dc20483b51f7d1fe613d81ae8e770e540f091c30bb244844e3927522a2464c89287b722d6074c0e882e303ee1fe439d8cb10fd31fa40d74cb1896e328456b90448e770b8c1ca89c722d644843db85d92326470c93a81e105ea322439d84b71eb11fe63fc81af03561a6413d81b10c6e06542548cab80160ed41d9840907ae14c41e18cfe994312dc646c4bb1dc9322613d824d035206c40c94c7b8fde0f5c638c4a9101931ae29883b1076610242548c6187ae479c3f74c578a621fbc8f391568d8f1b3c363912522d631560e981990fe30b8c3f84c4d87860e7a61ec1b1035530ee10a81aa8f13074492e85e503ee1e2261ad17b08f530c613d8c29835e06b40fb81b1185130b629887ef05ea1f348be912504f607540fb81ae985710241d84c29a2660742612c3eb17db123c1cf4bdb812e002436786ef008d213e8d787410eca213a5c0c26b164b094456cd16d03312b5e15281ae936f032c1528262924f0bd4133484f832a21260e888458362210e0fb81aa906f00340ca4835a38649d431a482d864207c2411cf33185614c417a915707ae04f40ea83ef10430d043874819824e039a40bc76d0db5203620483b4900f07941f885e683f70e542ec919322a207ec78d85310fde0f5c25484b708120ed47cc480187e20ed4204925c8fff464c23d47fda3061fba3f5c3f124b909fe29882f507ae09543be87b883f70e540fd85d922a2464c13f87ea8fd309ec172427f895212dc80983b508121fa41eb41fb83f60e540f085d92242271c8c9912522d6074c13f87ef1e7109fe171827e8ff7032c131427f84fe40123fccb910c160a8628e840907ad0a566168c291d923ffc065826304c20a8414a8265226a064c006800b036236d468e8277024e0e3c05b80288fef14c41eb47f584ca066213fc4b70976404476780cb04fe1fc613282608fdf14c423f47eda2a20f5a0fdc1fb205d1fae23f87e98a623cea1d3c41107550b9631b847f0d320a0e28e867c83f70e540f081fb223109fe0c981990362002c69081270dbd07ee0fd827f050607841ca9121138e44948b581d3049a0b940c98199044a002c1d341fb83c20e540fd91188e2314745cd46dd872a1b72281c5030e211f9e1ca8ad88db305ec36c47e582fa48823f1c17d243d0c6e0be831a83d308bc0f4423382fe08ca3e3c2d124891bee2f48b2489ff13fc37d46318abe18c2346c17f0d191e4635c87908f370b4491346518d7619420a2c17d0289050e0be8142828305f40a0469f8d6e1a7a350c6b70d41193e35d864e874b0e441d243a987220ea2056c181015902a60c080a88c2b1af430a412582fe049208fc17f023d04860bf8120824705fc09146898d72) (ReplayFast.packedGroup 6 0x982377c19d03b6442437790e903c20e4c4e3916b224244940e881f703a60b8c8b7915f191241840d580c70362098413281928ddf07841c989332242470c4e3916f224a45ac8af81d303a20b8c0fb90631912417406389b704c63bfc13d86ee991309ac6448250a0c70e4c890912503c207440fb81d305c6470c93a911d097e3c144db8f7505ea418a951c27b17014a6e0e8825103ee3222499c9332116320c642929b07864a641d883b30a0e109c21b84a70bad4a7639e912503a54a6e0f08d4f0016213e1c9884ea5330f0c1d8840924ba489e1f5839ea2e3074c767cbb704a50aee1e183b2856f0aec1b982b6981f0bd48b8419da5323b3c1c9819d2536303c06680cf1e523afc94e8fb4981f4a6c0ce8c0f1f860e4c2ec915d0882392c89087b70f664494913912f1b594a6e0ce929b01920e4c89091250f661edc3c48da9072617648ae8441225e391a950c05d046e4a7e19681eca53b0a348c5529b981e06747df478983ca0fc43c45299833a442294bc13500e94a568978da6a52703340678f1b1d623e5c948c2892315303e767819d181d0a86150848c981f303c884500583ee4012607c39322421ecc89287b7244e4a4c92e840907620ed41e083bf09a244c46078da9252210142eb529387d64a468988c0f104544260ed8fd89d9f06747cf4d7581922e42633c3b1086e0e7c1d8849f0936109c2eb48238192128c941848b073e13141df8e528ddf12fc884464d89464a0c1cf848b0b220f2427644418822468c1d583a58a3a12a424641f989524a0a0cec64d03c20e4c0ce8441224217644e386ef224a1ecc3db916b03a60744658833503f20e946ba88230a3a14f42a1915722620fac251915d073e4a0c1db84a90a120ea46338d3b078e175a6bac1e107e200340248047100e20dc92e85e502fa0c7422981b523a5208e0f08393224244940e882010f6e1ecc31581e103a207dc0e982e3079a208c33e867b07d63034767849f0d2e0dc4198832f0d5e166c2d1848d000a024c0308d749d9f122c24380cd0b360e7c62bc50909d930362cf86af087e0dc42e38696874b07841c99121224a07440e982e30bb245743db87b31046489c1f5913103ee0e9428e83d70812181c942861f08de0e24729849b0a124a0a1d2c67b0cfe178c306913103ee18ac303928508120edc62b8463095214241d28c0d10262d52220c4412061394e29e85430bad303633e8c570b3613b42eb80cd1723127c24544418c9a06741c991210f6644943db882307d61104942481387120dfc0c2818903da018a220c39322421edc89287b310460fb40f081d303a20cd40fb82e308824684303860b0c1a187c23786a70bc60e24124867f0cf6147429e85d7093614248088f390912468c17a8005019e023c729444183ee0f34204846307ae14745c8867b0d4e19fc22085e300ca08a4105876b1026184a0cec64d03c20e4c0ed9121224a07440fb89c722d617648ae87b70f660f3432e9023033a32c41008d4f1d0a489c6f7908b015e00cc8ac913908122d1477f470f8192122a326c70f0726303432684d1224244941c989c722d644843d981e10c56074c17190311d9e0f0c1d8840924ba0f5c1f5851d073e127c33e928b8cf61a5c1b886ae9d9f07846588d5c981b0e4c88d870f1d9e30341d88509234207841c981d303a20b8c0fb86070c16183430f846f0d321a9c1c485d7251614f433d867f0bc64a3e40289c6a51714240ed8393079a197431584e9238649d431b827b0ff606748114c0d8726446c21d83ad08123034499925d07d64a16251839ea4fb127c1cf470f876a10241c991210f660f5c28e870f24a61932387c409072644843d983d70a3a078489281d124a610ec3874ecf872612a489087b3076a0ecc8928ecea4f73cdc17a90029d9f10241eb851d0952076c76790d924a703242464ecf8a3a12a421d8c0d18af0e6c2434c0d83c20744387c1db20460804742464d83b64362307c4110be745741d5441387262bda14ac26504a10a06499925c83b71c3c0ed92530c1d07ee1db839e83b73b3c0ed8c570e1e3c920edcecf03f60a043878393224217648e18c610f66202c8c9927503b6078c2ef82951fce104c2ef83ed07de11ec23f8491079e17cc2fb86b703ee06bc13d86350c9a30343a34c61872644848e191250f661edc93a81d103a607dc17181af04f618dc34c85f10bda31841eb4ecf8e1e12a41da8409072644843d983d70a623c92655d15d075132861c991c30bb2448493a9151224a1edc8ab81d103a6179c28e81f705c619fc0d78ecf0cf11c3e0fd870f05011fa6062912e8e1f0e4c2ec91af03c20e4c8e192750bb2464c890912503a2074c17181f70fd207841c985d922a244843db912503a234840f08393224244940e989c722d607440fb81ab0362064c18884bb095a12dc00691c324ea17648a891930f6e0b8c6508205239e104c38f83ef07da1f947ac853102721c3c1eb4ca183ee06ac0d781b104f6065465584a90c6e11fc34c85ed18c3147433c867f0bc531362988c608e771be43b245f5851248a2140c73b03f732840fd8c4d0bea0a02929c4b71f7d45f68d981d0983b0b343a34801877e0ec22fac5f50c1f0e4c2ec91930fde3c922fac2030726470c2ec9121222220248a8912503a2076c0f184b5095a17d435e860f0bbe303493d91568beb)) (q (ReplayFast.packedGroup 6 0x2b4c5cf4835851220d260bc38b070e0e041bc8ca703c2308a5a8cc1703c207945a852ed87261b5a947c6470b712b7694785e694930e4c375912123661ecc52486c50d7e074456e83d6a5d71b0435f86750cee14741718716a5d309ec973c26504bd076e0ed925ca5cb0e2c1bc81ad04314b8e36286bf07160de410c8217086a180a970c15300e94b7e36286bf085e180a3b3c76703a94b7641d8762a5b708240d052d98406068296bd1250f6607544c583d6a5ab031c13047ed8fda1d928c6c2f7231949661019258a5a7080c0d252d18a5e11fa967c52f157107f610281fd0e8d292652481d2a59b327434d8c98a5970bdc13349dd8d8a1afc4ee52c984064462963c00d03be213a962c92b10a9277655289dd14d12a964c586c50d7e2a942f68aa8a587077c3758743106d4b060878172a57f188c65452bd81a2001a95dc14f065203a295cc5730646053a95bc5670a994ad6062928ca5670cb40f852b1847a1872957c21b043a08e40d652ad86aa05d2955c4151367081c405c393224244943d9880b13654aa68c9847e8ff307dc3fc4ad183ee073456852938a62455a948c4b7075549ee16782b4a4e70bd49394ba7974e2e941c751cd818e3d2a8bec0c720b9456640587b3224a105410389b393660742895c27b0359448e0fb827b1771447614381a295a32b440d751098a3a3b6606491cc9a37030402f4cf588120eaa650c28904a908de1938237071d319e33e86770ad643a2630d1b103a130ce1438250985711ac91c4c1f818e3b6260dc0c720853036093802a97f312dc1d44bf58c3a2cf623283b0901b1ecc8ab4441a27e3662150d1210bb21ecc8c98c7a83b745f43dc419d89520eaa058c19d072645bc8af912110161ecc89280b10542076c22081d103ca20344d9d25d0bbe17da406c40f082a2032220c19d072645bc8af91210f6e1ecc05882a103b6081c220925d1a42103c0f2880d9c82368c89780cd019e2032220c2a101920fc40ce8207072617648ae91210f6602c415081db088244bc4d98da2888326cc72040b18542076c0ce8393224244943d980b103a2079459e844124b92cf60ce83932242449405881d103ca202c15081db0bbe17dc220c41501922cf2058c19d0726470c93a91210f6602c40fb81af04f6110492e84090be20ed4241c4a90c6d110631582a1016206741c991210f6607dc0d581af0882081c0ed83f11679110616880cd019e11042414b3d9c8e44bc6d447fb85ea2ee2058c39323864444890912503b602c40ea82e31f3e069413d828d050e3aec3fd8fb0816306741c991210f6e1ecc15081db03ee080c1038e3d17f22fd49498c0d24ba455c69084090a3a07942458d9f093e126c8ac80b1167930361f8912f1b3d0a860ed910883f3031c7d741db83b606740fc80c9072644843d987b70bb245740f0912503a20a8463084a9169f128c24442a183c234841f8820704060a844d9c40f07ae1e2628e848d0ddf12a494042a19caa44bc6da41f983b606741c991210f66078489281d1040607dc0e985d90c5607e406680cf08820a84257c1ab035e0b44241c2b506ea072a150c39323c60a82220c3c32532120c1d942a199ea0bd468d41f9872644843d981e10f6e44940e88d2107d6080c0fc8c6109520a841da41f9986e30cc41141db83f206741c9912103c244940e8820303a617648ae81db08821bbc25781e10726448489281d3018e3d5c17a90428ddf0e4c807840f168a3b34065927a888306741c9912103c244940e8820303b6110481141f9833a0e4c89087b303c21edc89281d11a420fc4103820303b61bbc0fc8789095f0e4c89087b3081e0f5c28e81e10f6e44940e88d2107da0fc41f581f703a60b8c8e789c722d617648ae85e9079a18ac63081ab095e06c40c98b1d06220edc18d839f0cf619f42b886970662303419789b28f1339b48978dd68ddf06741c991210f6607843db912503a234841f882070406076c0fc844198c2213c254800b07660f0c6a741f99cb244bc6db419d8f1207e43778393183607e43c48b4f1f861bbc0ce8393224217643d9915d0882392c8978dad03ca0fc465083a522ad2d3e3c481f90dde0e4c5a78c1b819a033c7948ebf25223ed25a7cc1f18360e4c89087b30946122c8bd851d077e30ac1eb480d901a3ad23c4c6ef01921e22406cf1f1f560a248a047898dde128c0ce86ef072607e43c491c324ea17648ae91210f664494315848b091214742549157223a0fac0fb821503aa0b8c24484a92246315c17a89b722551e263778393224244943d987b70f1207e440680c92551203624f849b073a0e6c40683b1169e319a954cb3f091614748ab83d707d610248d0917b169f204c5a752a7a2be1b4a8bdc48b091213147294b3f884e200259ece530bae134424641f983f21bbc0ce8b3d0192128c0f08393224244940e881f703a617648ae862b091212a465083eb18ae0e7c8c1917a967b07e40f086ef033a0e4c89089c7109e44943d9916b001600340e881f7035606c40c9826509464a6459f8b3d198a0324411876901d54a9633d867706a61e4a94fc67d0cea0c9434b50e986561a5a406c51d090220341eb506385aa1962644d29f00b9315e2458489073e150c62b41f9833a1bbc0f083932242470c892927503a207dc88e84a303f1319e2138c6724aa1b0433a4933819e) (ReplayFast.packedGroup 6 0x1afc1bc86b31812316c64081e113ba4b9410c897f154e2aa45698661060a2a224bfcc9300b21acc60481e119020e041c581ed192a25fc3408c7c92ff1b1436089b88d67324c64a86b31316103c60181e103a244944bf49b9825a17ac55b497f80b2442c89046b387020e2c0f680590ba6170421f8c93192a25fc55286b316ca305a4bfcc931016325236bd16f0abb457c12844b58d8a1b0c57f862115f10a3e1c985d880b31d6c02c41e3806a461a02cc05925be078c64a40598aba016436286bf03c631a430281f718ca0e5436b405983c61b1435f80590c0a325202cc55d00b24b8c4bf89df096a2b7c25b828e896b15741ca81e30d8a1afc25a8c9f0c06102489644b5896a277c2ee86c50b82173c02c92e312fe13942f08afb0aba0e5435f91c3225226e467a86029373078c1ff89b8896b078c02c86c50d7e12d44ff89fd0c0927fe360838106f227fc59d917f18a60c1465782f7152127fe36085cf0b8213945938ab093fb12d44efc55d072a07dc88c497f8d861afc2e785c115c11ba63748c92896b016436086bf0b9217041c0837916a200d41ff83e7000e152c91e867683c7078c2ae428f83c230820f1c1e3072a0a3c02c86c30d7e325c34084b50d3632643208643095209ec5328c4f045a2cec61b86eb235245e40d28b8708621aca2aec059190912d65b2812c83c71b0435f81e30cea32720f1c55d0a3a0a3c02c86c10d7e17242e0854b0cee078c642420584b2001a0f1cc9905c62f741ca9121224a45bc8c8871d08fe07548cc81d3027a04ec25d84b5040e08142af81e303ca05ac39891d50135157628e80590d861afc32084a90aba324436cc3951571157636186bf0c8609ec32084a90a3a016436085cf0b820de433b913105c61574273817322fe08b49718bc5172a1b645bb8431113300dc04946d982a604f490981008abb22648bf428f8d861afc36c8bad051e329c8988c39250e01641478ca70db22eb435f86c10cea19dc1718c871946329c5f19131187214741ca85c106f245bc8c8847f09522b7c1da855d086218cc0ba916118a21ad60658af48abb04b400e851d072a2cbc35a912122de1c6c8c8847f233212a425684b50aba0ed41ec8aa108ae1e5409d92650f210a3e02c8c87051e2f8a44cc6c30d7e0aa432146d98db22f8a415c69b0fcd1b6602c8c87072a1b0435f838106f20a3c65386750cee44c428e8303187208b4651849789762ae2147c3950d7e17242e0838106f2197429982fb0a960c245778b0b0bda449a02cc6bf0b820e041bc8b3500b21b641478497175a329c0b9830917c60bec41591430862328c5c3869b02a628ba415c28f0bd21b642e985c11055125e14785e90db2174c2e084971057111c373c03723b1125e24b8b3506f20e04184828f0bd21b641c58431043a2e1c10381d51132446a24bcb3506f20e04415828f0bd21b6402c86c10d7e0e2c24b8431043a2e1c10381ed0dce29a45338661177a054c5f84497966a125c14785e9019e1b642e985c1251a111a415cbdd00b21afc2e0838b07020de40b9882b003a04b42ee81ed13f920ae59a837907020c2402c85c102e60a3c36c84090d8a1b041c5882b12fe292c51484970cc231bc5de89df039a07b44fb49df8d8a281458492e3097e08b4659497f86f20e0418485c102e617b464e82fb10f6277a415cb3506f20e0418480590b8205cc14785e90db20e2c218821d170e081c4ff82fb19390a3e36c828f07be4762147ca5f0db2102402c8b350d861afc2e785c107020de41f38005006e1234184882b085e0a3c27681f725c6190c4bf822d04f62e5c549482b8b820de40b98baf17ce2e2c0a9882a94bf1b642048059166a1b1436186bf0ba6297c547864304f625fc5bd8065245607dc971822d172d2f2e39d8074972f2f2c5dc8b96979707543af91a500ea054c5dc8bca92ff1b1435f8497045a4b8c302897e96f72a3c59a83790702297c18486c107162a4c64f8caf07fe07b465489b90d022a42549c6c30d7e190c13d86d9086a0a3c0fb92e3045a2ee45bd4a8f94be01642e086d907b2173c27692529423289450880f512b9297e02c85c106f205cc36c83d9166a0e0496f8431175e2f9c5c58153061220ae65786c10d7e25fc5138a2d0cbe28ba36ccb3507020de418480590b820de40b991a1166a174c1c583810ac207d45a886d9019e001c01b821d017e20ac4ee897e8dcf305c17d86e717c520ae4f589dd14be244c0338b8a80b32cd41bc805907020c248d080cd0b9215840a78b510db224cc97a8037094620ac07346d987020e2c0f6837906121b1436186c10d7e0e1c24b827915122a4c5468a8f152229b42f592be8ac300d41ff83e480b303340778b3508ea1b1436085d30b9217041c5838106f24be426c9139060a001c01b803507b60f7c24b922b02ea02fc91f814f00b22d445438a91135e2a2c4f585610b02197c09883450db14be606692f7091944e626c9138a5ef0f7c0035139966a0e041bc9139054a0c2489e51398d8a174c971922b006e44e297ac0cd166a17041c0837902ea0c24499913d25ea04341c084a3000e122c07380350ef14bd6066848901c20452979c1ed00b51b5e36b8c02a5e32a9488c52ef87d60a0263fc20703b5308e2088934969f033c5a74a4d8b82173c2728b27149a32ba5cfc2f722c12b4e11682a518fe)))) (q (q (q (ReplayFast.packedGroup 6 0x27842468ab10915325626b83b485470c04151913c99270e548c24c9183ce20da643c4bb105532160c4818500b93206352860298fb06240c3802a98ef12a408a4c6f8312060c0464c698312060c218808c95b32b641294c658d022b7237fc1210f461bfa631c33506dd316e953825498a70bfc33b4c5183822dec0184b3b88ce2cea627c2d7059e06b2359c5670b221aca0f9c53308fd07be0f7837d03e530e62088aca986f00bc014850908e20e3a277c23508be184a0b2c2cd0a0a048c0b280aa89d713bc2de84ea984314242724c1785a208e40d381c89823168c0bb434b819e305c13191eb069605d426a8c10982f033c1a88adb02ea30462cb848c981314cc8cc4c038a1e141c1d94bf18a9e15342c9923097cf192432184cb0cb52f8e2dd85c708892f761a9859b0c7e1aba5e2ca5f07692f0e01b843107c92cf630f8b3d24712ef611e85ff161e0ec25d7c43507c92eb62858654972f0aac0d74b95897211ea5c5c47101812e1e232861896f70b4c0d64b7787620ed428484e896cb11f434b85bb0ad61abc33e4b6386b2168c0ba4b5f891e03a25a8c56b0d212cee11d8081017d2cd62cf83530d552cbe3018b298c162c9e11e923896470ec41da88038b22200a58dc59d25592c6629791989623141c276401f812e007a587c46f0c392c3628a865a961708540d74b0989c6045a580c46108892bfe321864915fb142c32d4afb8b3e1ab257cc2dd02252bd62978ae095e7164c2cc848c95e3151c24648038a12200a572c41507ad2b861eb91e708fd2b7e1fe83c1071d2b6e1a881110b3a05da379c41507ae1bcc03a4ad38b42168c3054acf847e0c841864ac58a6a19b2165c183030e0b2a561c189030e00a22ffc4650bfe4ac255cc46f0c312ade2ce81709563141c554c599071d2a9e3528640954b1814305910f03552a862a383e695270d2c2cb8172952314d41eb4a8f87264552544c63d20c508be2ee822e94d3141c24084e894cf033426d848894cb0b7c32d42bd86660af491a422f845e1842526c59b1499297e0488a578b3a04441a88172949b0d4c31f86aa94930cbc3484a058492030a4ffc4e3076927f62ce876093d7146432d412b82560f2401549e18ad215bc24549df80c2017412080c093bb17140a584a101d6039c16c91ee937300d420083e4846f4694382807518e2040200ec01d046d208e00e8822931700748bd484f803a394a401c01d10051cae00e872a903f007491d4785803a491a2ebc01d24590e3e00e85d6861b00741c7430b86160dc4186475b83c22d8a1c0c1e107011bee1388a468dd304c44e946c595862b1432f8ac08d87464c40f46c183ca074212cc25923f51afe4c889f5026627aa359c4810a911936034806703b5174e057802a8b9f05142e4c7250dca1ca22e0c00b109d12d616685050ca2184c495882e8717472489281d30bc219aa1c3c2fb03a90e060058c2886f30a141284305a366074a138caed025e276a02cc2f71771007602c801d18ed057e06382b0803b1afc362801d0c06102430281f725d609c460b81d10eca057c5f8915107ae14c476c8c9084e31afc362801d0c06102430281f7045a2f8c5e181e1149108b629a82fb0e2d057e02c8b18825b14d48a6401d825a00741cc80590d821afc2e985cf0b9217041c5838707020de40e581c3004a009c0f6815f087e0e6c1828b511746017c10e8005035e03a413c8271045a0a9433b864d09ce2b6c631854d182e293437d8ae4860b174c0af80590b8210fc8858381071607b49788c9482bf007409683870716057a165c2a5022504b602c8c7718220b2c09681e1193d04b616583930bb2454400e838b070e072c0f08be3025a0ec44f083d7096a14d460b412d80b2174c2e08409087e0f5c096929885970e4c37591b3138e45ac1658305192d0ee62989198860b00740d8916b0326099441b8b63189e2d7c00e80590ba61704063825f225e1d6c883844513b90b2e00e81b1032609946548b6318a6031c8a98260825b1afc360851d0cea016465384a31635007664982cb192a1acc09685ed003a202c37442cb8d66007418283a100b21b1436186c10d7e174c2e08b23161a295c22282cb00ca1e143158641075a2bcc2808651105e058c1dc89b916010ee622a83b88f0b174c02c85c10d821b14359801d161a11141828c93192a019402c86c50d820e2c1c089b916021e1401d83f103ea30240f38ab68f0b019436086c513160e6c3c2498b825a1b0435f83b316be4b34897898b0ce926e602c86c50d82174c2e48407073a00ec3c2c78516211ace02c8c77192a324c64b8681193a12d635f86c10cee0b8c33a851d07264b5c890401d860a324c64a8409137200743598399076100764dc86e908120c1464989df076a0ec41cc839b003a262c8978c9716be0fc425a401d8d8a1b0435f838b070219d400e83cf0bc207b4559401d803a1b1425a8b2915f9277e64a86e9082a2e1a4dccc950dd21054204830519261b14360812d0bd60ec41cc839b16022c441f88784931701642e485c1090a15223c2c6c10d861b145918b87192e2d7c89786250f0a2b3a4bfd2230f2d213e0f0884e8dd3016463b46b38bd62c3a182c6e90d7e1b04182867705c619d428e8381071607b402c85d30b8210fc64a8aa515e10c161c0838b03da01642e985c1087e442c6498c950d82) (ReplayFast.packedGroup 6 0x4c0ab81350266060c0c28581013e15fc4ce860113260cd42f48187127215f44cf852d134a0b340c488e30d8a268c22f823502f2474a009c189030617541c480f1120205640c1818901e224040ab8361030a265c0b5897f059a14140aa855902f2057404f8581002616e20aec15502ae0d840b5897f0a0a060c0c280f1132e15640bc815d0b720b340c48901002721ec0b2801315ed0596931812482bb055c0c1818501e202941bf85cb071215fc511815d145205943488ca50a4a1ba20b2c37f0b960592175c5c306fe172c1bb82718d5a059634b867a82bb17541c485fb0c3905560c180f10baa0e2435e815482b3117c0aad239145103c62e5837f02aa1a44078867c82ab03c405280f78cf2326a078c18502ae04c42ea838901e248e44e740f182ae04c4078897f02aa055c1b08505059a06240c2813111d2117c11a86bd01ee160c0bc837f0b960e243a3869703da0c4a078c377030a04c41b0838503060dfc1c481870f2214b44e2811901e22e9a0aac18506fe172c2ab869713a503de0c4818502ae04c4474887506c202940c1835d068a05640aa8341067a027c4dd89c50c9e1e444e7897f08be059400b8013235e26ac3a68683034e067c3428c410d4a03da0abc2eb0baa0e2452a818705d6260c0b58aeb05e606144e68189125a060c513817906fe172c13882350a0a0b3418e835b02ba055c37f435b863a159422f82350a0a0b343a3815504650bce17585d507121af452a42718d2e09c2175c0a50312060c0bc81850db60bac097831512120d6c2d385b309f214145208a45098214b404f86fb0fba0bcc5eb47dd8ba2060c1648a6513cd1bee2e8838510b21a7c31ec62b0cb114b62e883850c721962260c183030a0ccc19c8a190f22027a1adc18305d604bc0c489090db602940bc818506fe172c260852d06b60b041668a19148a1b14521845f0f22027c3ee862b0c7a29042c3869f10ae1fcc34b86fa8fbb17441c286588f2317441c2863b0cb114b6177852c81ef170c1bb80f68d0b0e241bb82188d070dfc2e586968c9f17541c485fd0c3914b6175812f0312060c484852d05e708d4179452d85d604bc0c1817909820c543628a4317ae212c1bf85cb0d2e0bac09780a5030606141bf83890df6291c3c885258bba07b435f44c183061af4179c6c514850bae0c2837f0b960bac34b89da85d72e6c0528c9a82d717441c2865a81ef19ec35540a58b860ddc32e816b0d560bac31d8639014a0bec0c181870232172c1bf865d0d22289c5768ae315aa03dc5d586811765029632e85c306ee1aac31586ad0b960dfc348818302f2061c29285330a5a0bcc1b086e90d72029409888331422289427c87970fbe1302052c6b90306061c08c818902f206144cb88e9138a272c07882c1067a13e42608bab0fc21f74342926317d61b8c052812285e7060c0c2864e85d705ac2e5837f0cba1a440c1818505d60bcc327c1350266198c4d342f38cba170c1bb86ab0c561ab40c4818512fe0bcc3278833026223a422f8453139e17ec4e4464f86c2141416685cb06fe197434886e90d7214b4292818902f206142ea83890fe620c491c864f0d061d1c4af813111d208d44e7495f8312060c480823514510bce2e5837f0cba1a4437483610b860ddc35685e90d5618ac4af82f292ff060c0c28a2b02622742374c183030a1ba24afc189030a20cc098834111d226ec22f85fd139d20ce0c481831202117c2298a290bf6288a1b0c183030a061c4a1813112b90bce1ae835b06c214b4292818302f206142ea83890a0a1fcc418881b2472193c3408611145204c44e742eb8cba170c1bb816b0d5a17a4355862b0b960dfc3488189030605e42ea8389030e48e44bf82eb144e24b4576898315d62ba435c831d059a141411a845f1066498c5eb815502410bae0c4818302f20bac17986db025e2914523890912be290a4bfc18902f206140c389cd13b6276447a894d13ae0bac179895f8d720b34282823508be2f5c419c833103a193c34086108df704bc2b28a468db7060c0c2818712be04bc4a646618d760b34282897f0ca105ae2e5837f0cba1a440c48183030a17541c4809f0cc244c4496816b0db608d452a46db830a27342e5837f0cba1a445768565063a060c513858f068a1adc0bc85d507121b6c5eb885923ae18ac37d8a55a4722ba237dc179030e260c0c4892d0ba20e1422f87470a0a196457546db830e260c2e882cd058a2bac67a8acc8d8b17541c4923882d7172c1bf865d0d22060c0c2809f0cc244c44e68aed063a289c2c78345031224b435b85d5071217a430e8ae90bda08d422f86c5030e260c0c4892d0306289c0bc838906ee086410e806502d62b540d38a55002e0b2405586e50db505ae07882c124d205aa330c183030a199433086faa263060c0c2865f0dd31ba45164afd97aa2d241f88be085b70a9c92082a70d4a190c16d82a70d4a190c57e91daa25b080c9395119800a151c55084870ade443e601838ea2170e241bf818503124bca883c1df032926660be818102f6238c0118998a0c71c6c09c45f7840e17da729c4f50b0a16e267ac2db0cb532ce0f081d2995f0abc5854ca98766118c1da4ca7a32e0662651c15301f12f2e5e581d4993f07cc299920a993b0f9c23083e899331ddc3e682532332099424780ea992f168c3554ab188c2)) (q (ReplayFast.packedGroup 6 0x4ea542c1e1185129a6340866a94ab052c0734a51938e45ac90f416b895205ac1da4a4f8c7e19f433a832523f529261ab864288030d1c18643fb87f61002505c601035e46740d549c1878a00aa4cac37106fa0dec15a81cb035907c64e081f1132a04cc50741f1826a07c24e0c9c1159a04c450546718ce20c943484129824e04a408681ad148f06bc11c81ca94830fa464e8aa885330a6457c81ac945b47ec906830294571a9433a4a29838206b2512c59702e1288e7168e35081e38aa250c0c90942052c0754a11830e0614072473f83ee06a22aec1970aba1cfa502c3570d5927ae2b5844893a7033c4e949e785ea45a24edc6a50c8527660cb81b1225609424ebc0c713a70a9c12f44cf855e1a948ed81ad0c86133c53240db854a036a4e8c20324f1273e1e283b0939b00d48ec4997819e097a24ec49d132d272e17d910c93930b8c49949c5898a0eca4e1c6eb23520a1496949bb8972140a4dac5670ade0f9a4d8c68105f219aa4d7c0030fa61fba4d5c4890ace443a4cbc4c5091125fe21783b492bf09ac6194937819a132424e8488926314740ed492f885e0fa459183e4922f00d421183fb07c923a68b785d923224574472c3ab10f7102492283e890eb151c5508ab107d10f5629883d486f309ac1bc484b850a1b5a420c52f192520ce17b87dc8fff0bd495391668fc30bdc8b447dd83c2329c659479b85ea459a3c8c6990c911006200838e8e8f200c1f44731a3de47c4380c50d075d02960bf80a48a070e543ff430782fe0c1a178c18105e105660bf815888af05fc28141e988ae07a2330c17f0cc11bfe2278e52857b0c4415e46fb877e2b7a119c6bb046502a611a80a886b708a41ad46e9801a441a36dc39100051b461c88b44863b0b7c1b041c78a0a0c720e2c1c707060712364c59114d10b2e06582ca8d8b0d3c3cd4525819614921a2c34d06891a2e01b8c688d0b0d6464b468386b23042170c2e113d5193e2858a888c9b11cc5024611819e12222eac5751491159623380be8aa30dd41c182b081b7032c12f40a988be02a438080da8a9f15442dd854e8aaf0014093927113fa044a296c2af035d1496154825e8983140432843618a22196a1aec2290c250d6e2f78612868b19cc2ca86ac863b0b34328431789c60eca175c66505d50c5640d83138f1a0ef2183c505059a2102178c23508be0c1a175c3390d3d07c609789c283b700d41f3416b88122a3a0b2c26b2269041e26b848c81ef10d41f440f1818e098a06dc2350c2102962828c1c80b71a6c31b401380262f8402d81e11781016e1bf838903da016a02ec05d0cc6197c498405d925e199449b405b814a00ec02d8013030a03c42e885c30312061c03188cf1226247c47283eb066e160c02e8559062a051432e87230e5e1f440b481670a7214dc0b280ef01e611d45f2891d0cfa1a9427440a580b6004c5f0818906fe17542e58389169207c40f280a5080e2bf448b40a5830a004c02d838906fe07c45f08b4903ca0624489891f00ba197447283150ab203c42c183cd01b501760c4837f0b961a445f786631249016e00980f117c206240c3805b00ba2f5407b8035006e02945a48b6f166e07940338069005607441db80990ebe2c7c5e740f787d60f9a052c035006e2d2404b8b6e80bb0fac0c48185079a2bf403181d700ba00cc5b780670da1016e0c2801317c203c40c480a503ae07945a4805b006600d45b78bd500d20a02052c013030603c40c485d50b96041c0528bd5080e19340b58b6e814b06140c4837f071202943bf81f0814b061400980f103b62d2407b80a5110a074c4d78765007a46ba138c019150903de0ed8b49030a26d401e827101ee07443b2888f235d09c60c289b5007a223c5b7806718c1076e0c4818503b502960788583066e0f340098be1014a2dbc0b487310faa09c436480f7806e06240c180f684e3155c3318538814b004c0788be100ce07443ae8805014a179a083c013030a03c41bf838904e207c44d88a9d150e15642c18337062a0bac08382f085e71cb40a142f186fe172c3488bef0cc62a7a175c64d02d205560aa873084e33214019803516de19345ea40f18d0603c20edc03500b505ae0198c6f081203dc0ed4165882a31fa0acc2cd0a0a493a0abc81b0dc21bf2078c67b00262fbc5f080f10d022fa2078c18300262f845f785cb06fe1a440ab80f11656291c51685590cca0c54528815905e2060c0c4890d046a22040bc836f0dc2051401f804115b905660c3818312c60b041668a1f0f22293a0abc3890baa060c2e5837f02ae1a440098bef247228a452186631495055e5cd85d5071248e42e5837f03061a5c5254155a3aa050a07bc1f7011503c60c2818301e21a0c4d340f1830606144d089970026029633f86630cf62fba009c5d1070a06240c18179030a0dfc2e58187014a055c0098135026624e447186c513461af422f80f101ee17a40aa809f0cfa0ce434886a1134e21342ab86e30a0a196c4d2415581ee17a4078818502ae004c09a8189030604cc47186c51346117c35e817906fe172c0ac84ef10361fcc2ab815482bb499434540f7814a0dfc2e5869705d603da0acc1850306061c49c84f90a0a267c29689a481e3055c0c281830b860dfc2e583770b02027c138818502ae004c099813503060dfc2e580f1062e055634b89a681e3) (ReplayFast.packedGroup 6 0x457437c85230a560fb41d3807100ea12c411380ad0e0616e25b2c0c918952b6656c80fb97560e445b28bab1762058c0b291eb001a002c6e38d25188a311c25c8391000a1764281915d0e16464c2498491174e2d1423f84090afe113c3cb87a301f605440a991bb1cbd2ec60b1906c9757058c5da816502c62ec41c884b923d6003400581e11b1e33dc2ec86eb22ba46cc5d383a703a210245d58e289823058c6084c1f9d4603340678e9e9823032460f4bef818a3b5a5dbc411228a0e9a5dac0c924612ec60638f4695b3058c0b2884b8192413a0b1c84b02c62b649204b9589520e9a56cc84b02c60e4456c80c90dd646cc17a8edb03aa4584568927295b3032442581631e45212e0b1884b15b23072425c16302ca0e4456c884b22fa14c42ec8c93229a2a3c8c9848f07d6102420787ef073e12dc6088bef1c0e03147618ec50c2f320459486170c3d212e4258ad982c605941c88fcd16ca05940b18fcd09720e442ec86eb22de140c8ae870b23261df4412848f174e2d14940847f08120edc297839f08fe3ca47978ca51e5a26c64d88b289097058c71642c18dc61f0420e416382c60b0464d913118510b0642591310581212e0b18c848583058c0b283911e0a3be416085310bb22a3c8a68c932326102c20683ef0fde12ac24c87d7018a2ec45da879482c7212c0b1839115b2279c92d4ad98192438a425c84b07222d940b18f7a909705940b190be887b12e43f7416382c610f43edc1e10a3d10f60b1826b0fb6456c21e8f388fb70e44425443d972a12e43ed816304d603bc1c88005248a2944659800b22ba4a0456c8f7d19fe38c410a8b0b015e44fc0458351087a05ca5cac7db02c609ac6599193172a123c5db4cb383c21d043b2877b253632ca5dbd15122ba0e4420891af246607ec92e47db82c605940f08f650a3f0bd476d8bb722cd058e0b280c921b6430c25c839122de470c2ec8503232244a423f8b45174e147c27d840b23c612641de81630fb53c1606280c91e09491e0649246a4ef0bdc0ea5273850a3e725d1cba3227d3be60628ef8a483032492052698192435a932c0c91fb5496e0648f70a2fb031475b515b81923dba4d8c46b19010596064917d02ca07e44d8816522fa369c1c88fdb22b63c8a927c1e503a5482e0a9920aa48f031477f5241818a3ae28bec16522fa0e44920826b248a03249235245801a4912923c16513620e444f38d92a48b077c89a5241819205944d883911bea003457b4c1f818a307a751cea301963d228bec0c922f944ae2d08172833b10240ce5123819241720b2c0c7224644ac0b28edca247031c89581651362448c91fc00d23d548f6352867ca24703146bf487b835607dc360416582ca0e4443d80c522563a6c17a91231d79456e17a912383ca456a43dc16513620e442ec887b018a35ea40bc2450ac909a613488169e2308545524e078a660be45734d7980520e34017479b8d4a2a920b2c9b102ca00340628d790f361dec43d8d868f37365c3cd8e069af326c41c8917f0bb221ec6bc4ad99b2a0bd46ff8dfb2246459a0b2c0c5247621ec4d8839102ca3c447538d8704d60bd40ef8ad882cb07848bf81651d5548ee1c885d8a46b1bd48905231818e3d22916d1a500e148ae09e871f0ef5487e17d838aa42709ec585520d8402495a905c4bf020147ae1c88af6a3cf0a148dcc1b72372065a8d0c76503a546763b29202a32f1bd403a518583ee14b28bfc1e122f70bd48ad515583ee49e249ac56107fe24d28a9c0c71d65450e0d782d1035521ee25c800522ba464c43d8ba693630ffc4d85139848a2ac2898c39113cd23a625c88e8a25712e400288e891cb0a1447248e9872223a2891cbb71965239608087090e0a1e843e588e49e1b0314786510788122a0e5418ba69dbb03147594edb85ea074a729c1b1223938d60d69123035538b60628e9a8583031475540fb81f6040416081249a2b1e943e988e4994b0a24650810105c604d41728f2e993703147534c97818a3aea642c0c51d4931fe0628f0898df031476d4c41818a3b725f6c4b924b52ac60d581af05a2072a4d8cbed018e2ac44d88c33188231a606490da98830324005839120ba09ac52890d6986703247ec49b183b614741c88c33072226c2619cc33019235544f38cfc9867032469349b1800a34546878d0b1a2645bc550883b19e626c468c4c29818a3c425f6c00507ca24d620481db0a3a2fb449a4c1d818a3af249ac391126930460628ebe97db0edc5f68c9297df0314760479189521e425f4c28924ed2f9615781ac97af14cc7134ab187fe2ac406880d50efe008c1cf4ab1800a0f945f08bd715612f862528bd497af02e4231802a956300141f281db0b262f5c1c7881f094e1dfc0308ab101d92f5e002910a97ab0f241cf49af89720e444d741fb87d607ea5e7c4b90a62469a5d1c0af000a4a845d14bb384760c325b7c00516dd2eae0fb913e96531a945948c80974f12e41d54b9b840631825b7c0af227e02341aa817296cb12e43fe4b4996ca4a925a2c4b907512cde14981ae965708e410e4b1f8b7617142734afd9512039a57cc593256d2bb60db8cd495d700d41fd838f08420f9256fc1b7226d090e121824900bd2b3621683fa956302dc554c32703d92a7e13c832901cd2a76286850901ce012c0154a8985b214348f74a87827e))) (q (q (ReplayFast.packedGroup 6 0xd1c191830304ae092c1178051007609ec008812701be003c137c3eb004e0e7a007c17b030223fc47d885d06ce0d8c47c818b172609bc8d5800f0f0507a6028803b030205ec47d822f05a605e40e688fd249223e406e80df029223fc4829327031607a44854051845e0cb4429868900a24af2344c5b106ce0d8c0c0817b0ef2053c06e80df121215e447f8905121a189c4b08901068e0c24181865d04961e0434449618c4e16d42d883630cc6029c344422f82fe06040bd88cb045e214e196805526aa171c0a7422f830205ec0bf88cb0b6e0dac1b3835f0b5605e4008895726ae25740e6895924920d3c11d821d042e25542f4819b26b20c34198832912c6256c0c581b905da2efc429881505f61a8411789650bfa25829acc17b02fe255c167829312b62fee0c58bbf05ea2fea9abc17b02fe0604465834706460964181825726a6012c003535580aa1e3a9a9d2b901d14cc602b9330a6a30d442cb934b02e54d3e01482d126814d361a8816f2697043c00353498af21a5a9a3c53102714d160d582b0849311cc1245341865a0c3411f9340a6870c8c8fd5341848200a28d5d1ab26254846169921092a305fc0be894d12a2197c4a9533f868205a2200c2cf08013b3e17a8ecf1db54b7e1ca91ae852f0a5c13a825ea513084c5cb519da33a07422b9c0e501d215cc0a752118a1a4a22887d10f1e5e3c8c2978f20a21f484429a85331f95407613b825a8f7f1efc7614447a21e111a79acf35205a3cdc29a901c9e6b4b7c299852f1e694b7e96f8f42a67b033c2454a41936a290208cc56907b21532070ca6709b60aa429280e102314cee0658298a67313ac274850907614cde045912ba256023a99ac4bb1fb94cce2bc814ea66315dc0a7532f854a06a2996c5a100fe05c2995c77110b14ca609381148493092405f5327869e08f418646558a2a19528cac43723294c96553852323b529062838a40a647159c28393218b220e3a64ecc9d24aa0fa2813c201040e409a98cc48f0a05279e1c989e69c0f0e5470348218b1a208288cd11915e12a762838a9ca4630e4c00147cf872a1f3a178c6bd05e1277606489dc86b711441ad47018a2e1c025e7c411179d058e8988676812700dc10a843502c6024a369c28509721b4c3e79319246145063be9140a63f04fc13280eaa63b10c41da44b1806e12c298dc0c51d694c66384813502014c5e0638fb0a62b0ab410881aea62705ec0bf80f8a62312ec84346b98d6e1ae43344a058b362812987c2470c3911ee25b847aa61b12dc4154c4b9896026a985c5bf0a95469e25c852f081e469a984c5330a624222983c4b7081e3132982c40f08854c0e29990888ccf1a6c3334c9f82a6327a980c24501814bfe2cd8692a5fb1a6c3b352fb85ea48c297cc207070d45e65819178a5e70bd497952f5850e45e2979c28715b108de0a98236a5e3464c96852eb82a604f2972c20703a905ae297816aa5c706dc3c3484b850a212a62dc2f718b5212e17b884aa59f14bc17b871682d705ac96752df8a62408296bc6af0ce94b3617d91bca57f166c3564c6f818e31ba958c26b0dad4aa60648f78a54f1d3428e92a8a50f054c94386d2a54307844934c1182a6304436947478e8e19024e8d1c32222274294dc8050bc54a660638f50a50f1c24080405ba2de209402d5273818e3c72935c2f71e85496e1a686aea22f0bd41429116960b0a1458251b1a36244328a9c4e3171931060638c409dbb454c0658edca48349ac78e523589c61912919c2f50a6230b425483b5081209fc3fc8716854314c41505231850a316a8ffc15305ea47fa915c13f13bd47fe1038bcaa3772cbc594859b09d146768e385e4a31307840e8517d850a07845c04439887210a41c7517589ba10e41da5139882a423a88cc3b5195210b488c51318ad6152288dd22b04a9438e8c4925e9e8f10545474c7b8a621f4c3dc8c7a9e0b137477cc43707693a8e7d08ba30412477a659d1af23392dbe00284b095d72e3421d84dd16dd2b3656685450a7e2baa652c20718c1326e063904498971db43944c4785ee0952614cb8d087608545858c3b185244e452f4c29971a10ec10a8b0b1876297c01283b098231c7409e4bef85ea4432566c3e9159a0f9a5dac34f042d1a2e91a807489631a2c2584bb18976140a5d5d1ff028d2e8e142917896cb3e8c57dc2f524192b66100917495a3446c17a8edb15a207523d7c7af0831212e10191748ffb078476d452b800a14aa3a3c64506a62bea381c4cb076514ae4da910e89632f0c21883b10e8e0ed20b2c0c702c9058e56981728257031c42540fb825603ec0638163188104ae07d812b018e058c0b2c0c920bd04ae09580fb018e12e40b183910ffa3d32095c0fb02c60594063905281f7031c07d81631dba03ec0b1812b01923eba1acc249048e00b2095c16501f6058c7d68f1d09720e443fe40fb81f6304406380fb02ca058c0958bef0a6247ac54791a3229a0034005840907d603146bf8ce317463852095c163018a3a7a07dc0c7019212c40b180fb23d6002c0068ad9175603bc7308dc91a4e02bc09581e106b1148e16a865a86b302bc0b183a10722001437591b303a2074c0fb82fb227e022c83385a1016205cc273906506a20d6432444b181922eac56c816301f647ac5b2800b001a3124038c15308220e442ec91a30502) (ReplayFast.packedGroup 6 0x2ed44c980d716da2da407f87070e3604dc0e682f513222de402691b481af05e42088201185e00d44dc932107d1023e0be800f009605ec0c080d100a602dc010808e81a3238c56d88f2814f12a41da804b001e05f40c0817b00ba238c4cc899d004202dc1d1808f96fa023c4c98bb500960604007817b02fa238c010808f04f601bc37b87090e3a029c1528bcd18860bd409b40a782fe05ec07c8b98811f07dc10081ab184d0176025805386a204240b7404b801e05fc0be817b12720d44025816f001e012c0be817f02f624e41a881811192043c0038053127a0904026827280a705fc0be800f02f624e402581811192014c01284711276017412480bf129e0df411d893f039a250c3b091fb0b46168412b89530c1225244a085eb0316306202ec17d02fe060400788c900a600940bd8939021e012c003835104f602dc027803502ea251c2cb85a1129a25241e78b7f17a6017449f8217054a1fec622405d83ee08040d58c2e80a705fc0be800f02f624e4087804b15b6252c0038181119225140178245249224fc0e689430ec216fc2cb85a1017e25344a483af009e00d41d18947079e3162025c17d02fe003c0c088c902f624e403b934b001e05f40bf817b12720604464807d127e01dc025893d039a250c102817d02fe003c0c088c902f624e403e893f009624f40e6894306a202cc0bc8053061a0c9454981730616168c33a405382fa05fc0078181119205ec49c807d127e012c49e81cd12860dec8fd817d02fe003c025893d030223240bd893900fa24fc0e6894300ee0812025c17d02fe060400788c9015e012c1bd80a6809705f40bf800f02f624e41a88181119202cc0bc830d06420cbc0b9817d02fe05ec49c8181119201fc4a4807d127e165c2d1867d12a6254430585f11959003e0bf800f06a2012c029805d000a043c9a8817314ae05bc2dd85a30b42053c1bd832d06460cc406380c901b219e4158808f01a225bc4b4896d12d625c423b8665191d023e01481a7011d0346025800f00ba0d4408781730b76053c1bd80c70b42295c1da800526a2168c19183310cf20df42df816f00a605fc03e93450c16009430e80d1039a25ec4ba897712fa25e41d1866318d9034633c817f12e6260c4c08987130a26242f7865f195901760078351009601741948179059e0c3406880b302ea16ec0a740d180a6003c194817f030203441a88179059e0c34117934101ad034612b934280bb014c025800f0b620dac1b3836302fe060400880d100ba066c12c8323066207a418c857911a6233c46a80d7119a2384137808303164d440dc88dd0ea6198c0ae45798d1207a218cc1e904b20c8c02e80d100a6003c0bf8181034e037406b41e984b20c8c1be80d100a6012c007835102fe06040f49249063107a6029804b1af10176029804b0ae615e40f480d100a6003c1a8817f03020c8c02e868901ae020c8c3468981ba003a2bcc0d100a6012c007835102fe060412c837d06462ed418cc0d704e702fc2df817484b3014c0258572845f08e401441e980a6012c007838305a235e401480dd80ee001a06bc8d1119e073446a40d180a6012c007835102f20cb49a080a7870607aa029c00f06a2042402581730b7603740a7832306620cb406f859702f2014c05381811222247c48d891312c22492053c26f1826077c5b0405d84c20ac2029c0d102120b4c1a8802102de02cc03e830d0f0a0ca4117404b801e012c068810906a244bc0b7404b801e0d440bf81790302012c057803300520b449a8800711ba043c52b817311b6168c2d0913f04721b140d3830d0f0a033c15c821906622bac515805d177631b425c8c8e8097003c029804b2699014e007835102fe05e40c0934f0052233c168924911a2073446a832304b21e145b18175000e091c2cb85a100a600d446f860911ba236446b85ef079e31e202ac34f1765014623b8536801f014495e80a7001e05fc0c0817b1196255c02a80b32565029e02880d700a2003c0bf818102f6029c05792bd1195029e05380512579029e028817b02fe029c4ae81cd12b2256c0039187018e1b145fd8954814f0c8c12c935280a3003c0bf8179030205ec002803300a2029c46580b300f225640e6895d064610049a940a7801e029c0198037016a008c0f480df073d08be1309344814f01440078033000a06040bd80a706460cc4194890d045e09be0f081e5169908be0bd81811202073447e88ff06ce0d8c09380df0f8e241447c86270632062c423920104e5029e2da85b1030205ec0a780dd01be15dc2bc88ff120a240c48685e10c4e029c18c4051801e00cc0bf818102f6014446588fb065a1a22028c00f006602cc959800f00f602d401b803302fe05ec4ab8021004601440f4c57701be0582028c17b02fe255c0078037006609ec4f6822f00a2049c0f4405182f6278c4f7887902fa46ac02893130e0e1c6c09c83cf180908be5a38bd307e22f7a0f4cb43173a0fc45d4405182f605fc4ab818f01ba27a2007c22f001e008c06f805100960e7c236933106fa02fa028d2bd045d003e007818102f6014447d822f04f6049c06e80df03d2492447e81cd12020c8c0a7826f0aee240a0f4c17b030223fc47d817f02fa23e40c58bbf16e22e4c65187070dea1c6c90c806e801f06040bd822f001e240c02992bc801f05ec0c081e91202)) (q (ReplayFast.packedGroup 6 0x2bda01ec40f1521004e00981851026442c0c38005073a039a009c013001a2d6a009c241002617442e1838503120dfc1c48377030e48140048b3904de026460584e703d612e401e826f1816090463e83b7168a1e848c884b9070a0e245618183038600045e08555018e2b445fe455584de302c0c2818701ce4a342478c070a6211e20c1c24116e6054c5e0403d8312060c0c28907007a267a252c3db000d107e100914b240510761ca8af6877b46c410186cb05c644441b5d14704c50d9e29a8c1086c712e43e7435f806e2eba1adc4bb0f9d0d3e0ef929d0dd10cb61038a58862b054c83186ce8597077c28f42b583be0742137c0c9062909060098ba48433128c94141eb96aa003460041e996060682045c4150fed004e15a80cb0116004c0c181870226095c508408b8312060c1c48377056a0b2c10c808b056a07a4065831483d30ad40658183030e31dc15a80cb0306061c0f482b5019609bc15a82190196492c1c4837f03d60ad4065838906ee0b2c10b8219065a2dd45a992f701964604120432d869e0ad4065838906ee0b2c10b82190a3a001c1ee83df065a2e0c23f87cb222249d431b8699034a080c3058b88865b09041968b56848306240c18185048224a41ad8a61007e26f21adc06700d628c21a7c2b50596322c61f8b8f254e497a10cc5c30b9608642a4432d8dba497a18cc7b10f7244448d9925f237a09ec171913c84b309648de41e984f6044a046c201033d022e01b808d03d2022a10cc0cd030606140c38218862b06140c384a301cd0c4e2518a6685db01cc8ee81a08573002c56f42b5870a0dfc0628279142109be0c1818704dd09ce1f8914c848306240c1824104e60ad402288fb00da243a15ac18903060614473806d11c509ce0c18185008601a40208990848309cc020824084e706240c28919008a23ba137c2a902250966889925e8483060c0c289bf00ce2672117c7ed03a1086608a848101cd081620b83aa83d310d410c41bd840206820ddc4a5094e0e3a0dcc34d0611062e2e383ca82f31664274415f820a06bc1aa830c82bb16543d5415b8f564cf4283859909d904de1538104821f11f434b853d0ae24cf2082c1ad047206ba07fc1bf041a06aa07cc20f0356091c30340dd8d5e1e4c2cd87aa81b31434289848881af142c67a40d5848a030a068c2fb016f0bdc78e40b38a0e15c41c740a786a2045c0b8408f86561a42042c25724f5014e0298f55260641f2029c04b212a14d47ab404b8a6214bc7b14021879e15543ca87d50a71003e0c0817d001e012c1698053011e0d4408480210562031c06e80a7004e001c4758083010a00dc52f88ef076a05cc47983a30b2e31645e687ab11ea14c462e40a7811e0d4402582d30212014c01082b1018e0604007817d01ba0ae431580650b6e16d42d8835f0b56001c0168083010a029c4738a5f11de05cc10188f30b2e168c47a88f723ae214442a87d70f8a10741e788ed072e23c423b84948043012c047810906a2014c16980b3016e008403e9344816f012c047810905a606040be800f06a202cc05b800701aa09ec47880d1268a03240fb8a5702e623cc2cb88f508ee2e845ec8c4926260bd436640d18096023c084835100a602dc0d3912a816f02cc0cd804b011e04241a8805300ca0b4c00785b706d60d7c2d5817d0302020c042807711ce4d144778a5702e623cc01385a311d623dc1d185f1083e082c3b887c88167003c0258053011e066c08480c7000e029e1a880650b6e0dac1af85ab02fa0604041808500ee239c52b817311e623bc2cb85a30f5623dc2f8820b0ede1db43d68855083e475c25b84bf1741023e029804b05a6003c0be818102f600444718999004202bc05980b5011e0d3c59d8079133a001c08280b7033630ec05380c70569029e0be817b131e029c30e89a2814f18ac0be817b0b6a0dac1b380a7037620543ab86b1105e17ac32889a90c76269205bc105069e0b4c0af408f82f605f400780110096014c4cc818111c602d4010898f011e268c0599238814f1ea42db85b50779023e0be817b1326060447185b70b6a0dac1b3808f0376080c18a8612811f1d64176878d102a0eec1ad899d00f6017607d800680a7012c00785b706d605f40c0817b0022014c02e88e313320084124898f1346023c4ce8565167609044c98991014e0bb440a86b10c2a081c0f28b40814f0dac1b381bb037a08040ef8b40811f06040bd817d11c616dc2da836b06ce023c4d48353014e0d6c35889930bd208ec10e40a786a60b4c40d881d0f1a056c1dd81bb0746066c4cf810d0c7e0ae2047c17b02fa21c42db85b506d60d9c0bf827b0bd6184c40d881d0f1a056c1dd81bb074645bc375899f0e1246a408680ff24be2da202ac5eb0c264b1435040538096014c02a8351021216840bb405582fa003c0bd804b0302238c01080b71332004402a817d02f6263c2db85b506d60d9c0dd83130eb101560cd8bb5132608045c240538096003c0be818102f6029c0688053004626641d880a7011e05f40bd800f009606040688053133a267c286810d0042263c05b80b905a60dac1b3835f0b5605e400880d7033606ac0dd834f043a01542f4834f0ea20bb442688150d62268c2fe89a90d42475c31584eb09da0ad42c88277134224cc32f8325134d035e0bd817d133e0604068817f04f6) (q (ReplayFast.packedGroup 6 0x1f403f8a5d14e609c42c28a7b0b7211343514169859a1aec1488ac9025e00ec41189e9018601f40b9802514ba03bc5298335044a0c1a030c32b065e11444b3802706620c94187837d04de01841c680c300ca00440128a53059229b44d681230522050c27c872314ee1cbc0f84123825e04cc4f4859714f10186013826f06560cbc2288967007601840088025015e294c164832f06560c3c19889ad09fe29d41928a6d06e2208c0a287230e4e213439787d10f4605a44f4859d02de29dc07784f9024505a62bd832f064a0cac536833702ce05a40798a770b321a84539406188a20df403080c083e315ec536859d0b2227a40f88459866e05a2030c033065e0cac19880ed072e0182228c37b06fa008c8f880c30fd20302013c331065e0cac4d6832514da0dec18785750ae215ac53c813302861ca4372802701da008c2284027935a29c4488804108b203b40138451a3e2031407540278022009c056823114a50506197832b02aa0504539832514da0cdc19889ad025e1aec0be830f06fa154c2d6855f0ac6156453a8a7114f2164c2e8826f14ee144c287896714de03cc16681670e661cbc3d18beb0f92004400c89110182020452e8229077730ac53d4155865e0c941958a6d066e0cc44d6812f06e216fc0aa85630ab229c453c846d08d611844888a7b14e601a40b48735125613bc2f485eb150219bc3564155865e0c941958a6d066226b4097830f02aa112c2e38a6d066e04bc35d817d02d20eec8ea87950a0213dc5378a7706fe11c4539806912210eee2288a6c82830cbc192832b14da0cdc19889ad025e1aec0be830f06fa050453b83bb09861c8c8ea884d0e5e1f440b4806500d2244406080110d4229d427e86310f2a259c227802314dd1a861978325065629b419b8331135a04bc2e880b314f2166c54085398cca1a8420a853887770cac197814114ee0cc44d6855f0776141c53a44c386560cbc1928a6d066226b4228c12f061e050a0a0c32f064a0cac5368337066226b409786bb02fa0c3c1be84f702821cbc26186e308a2113453d86a3985629c2261c37d061e0cac1978331135a0c94536812f066e050439987df09ee0dc42af855914ea29e41dd85bd0a26143c4b38a6f01e60e8c261862b0c5a2a0433786aa87770cbc1958331135a156453c85530d4609ba0a0c4f702d2059c032806901e624444b380bf018200ec008802314de113c1d183bb0f4e47540a046a3865e0c941958a6d066e0cc44d6812f061e0df42c8859514ee2a04316882f0d46214442b91d50e6e05a40328069122202fc01d8140905f0cbc195837d0bd217ac30e8a7a904704bc09989e914f2165c0ba481d88aa1e548ea81450076010405f8910902b0b146c581e51e4d042608485a302e518ce319869e9027159c240854a900718e492640ab88be02aa3f6c7ed1f8207946d147ed83c2077c6ed47d588c248ba3e4c0f302451f1e8138e588f8b0c7c1a482408f5b14bc8a6466ba2be464441d82532332189c33547a98876297c5c647a1989e0314152827702be044a3c6c4d11df11e0e24d826e8f03118c1e54771881e080c38b476f97d23282336c66d200a0752272c59d09c91db6213826e8e2b077c0068c60814f029c0ba46bf8a7e0f9a325c7650e3e04ea25ec1df1b75115e22b907505f63d3222bc2f705ea3e2a1b4c3691ba60bd46ce436985f60bdc6c7431b8bd21a82162c1df03c2365a010c57f089a0082138c22918c505fe27885cd08ae0b14008817f15661dc435e80c1018600ec3f285890b0a27d403f8aa282ff004427885cd02fe15f41b4831b0b7200ec39680c30dfa09c44894369823a1af455a851101d90b16278817f097a15f416285b90d7a0da4546813305210b1639692630dfa04941628a6c897b13c42de817f151629e454b8ab3058a1af41488125025e1c4c93186bf0dca1bfc0ba8aa300ca01fc48f80ab846a02aa22bc4f102fe1aec166864b024a1c543d188310f2e15f454b84c1097a115a325c6bb0c9612a427885bd0b9a00443b6803b0fca0c6c2c4858513ea1dc4551807f01811db60bf801101861db43b787710ab215f43c086bb0f2a475411980ef01e6050c0b986be8f032a6c00c89228ee32a5c00c891e8edf1dbc54c845f12291dbe00c845b12411db654a801912391d8693c875982a6477a3abc5970b3a1eaa3a5c285034b06943a581008ea71a6c17d82030ecd1d4606293288e570bec3b341c1837e070412046fb99f635146868d490fb6349237bcd5f1a2209ac69446dd89122be424646cda266074a362c50709c91ac62978a8e8d233de417b8f488d1308045e540e581ca039c132848f186918ee231846f1901185648b853f04dd06ee131825f241e0c7c1204013802606ea059c013016517f60098a408baf004c64e45d180264c8a200c0130801111e009844682bf004c0af4439802610e2295c0130a55172e0098acc8b87004c88c45b7802621d21fdc01307f516d6009892e8b63004c59145ab802630da2bcc013100515960098ace8aab004c37d401d802600721c7c01310450e26009898a870b004c427437f80261caa1bbc01324a90c3600985d684df004c1c7424180260c320f5cc6704c1062600983b50b2632a44d54187855e06b418e8644830b0aa413140f7806e03da009c26f0025060e25c840f1595004e64183950026) (ReplayFast.packedGroup 6 0x5c225830f06e229c4013857d0afe160c53b8a7313d2119c231891114de010411a81450b9e1ca403286e50f3a02b400c8966804f0cbc195832514da0cc44d6805114f21af400b85bf08960dc40138a7d02aa27a42ac817d0dfa47543ca84f70a0a29dc4b3810b02e5014635e848f002e0cc4197832b135a0c94536867f0a3a009c53e80510cba19bc540833900aa29c42b1806114ee1204040858b14e6119c4888063008237fc6f786290d8611e2040c32f064a0cac5368339002e0cc44d6830f02aa27a4040869f0c5618bc364811114d502062b1844b02fa214442b91d50fe6051c280891108e229ba02ac44b08da11844888a73046a162c02a406189ee1af400b844b0b8e0cc4197832b135a05f41928a6d06720302028c0170b8e1122013c0170b9a0dec32d402188c229ca00bc32b065e0cc44d6837b002e157c53a802106c229f2010c32f064a0cac0108a81066226b400b855914f2157c53a85d10ac629c42d785a50aa60c3c1be8371028227a42cb826f0a1e144c4b383bb059a29bc53b862d14da0ce42608159104e08d4114884d122229748eb807d2449008600b832f06560cc44d6855914f219bc4f5401786620cbc19589ad064a29b41b8801714de009c030808914f60084540805104de1a3c2b8856b0d5a29e405580a114e50146197832b00422a0400b8a6f011229ec22d8331135a0c94187837d06e21714028850b0a3229dc4b3817f0cde1122028c32f0656020453a84f100422a0400b8a6f011229ec22d802700c20cc44d6817d06e229f405187f30dc620c440d87d1013629dc02886ad0d5617a4315861306ca1942028c331065e0cac4d6832514da19743378a790266014204dc3310656026a051c32f0656005c0448a7b0102008454080270662030c197832b14fa0cc44d6817d061e0dc4254857d0b0a162428d8a7914e627a433786ad0c0229741149251021229aa040c32f06560084540801714de022453d845b004e0dc405985110146144c53b8a7d0cde259c35686ab0bd218ac25a86610452161452e860114e50086013802104de0cbc195801714de022453d845b00c20cc44d6832514da0c3c1be8371014a020453e40c3813629da052c4f102fa142c28c8a7712ce161c3cb85b90fca1e8c396803b028604bc4f4817301de047c008801901862442010c061065e0cac00b8a6f066226b41928a6d061e0df42ba85710ad629c453a8a7909f60082040c32f0656005c5378501004e018419889ad064a29b4187837d010209bc2ba856b14e2008453c4081865e0cac1928a6d0672005c5378501011229ec22d8061066226b40be830f06fa0dc42e280c114ee14344b380a50b16163c53989e914ae29ac3178159038e08d41148829122229748ea80811046050a052c2cd02fa1e5c05287e50f4608d401d81251222004406140c18b0e18b43f988570d3e197422440ab8bd20cbc195801714de022453d845b004e018419889ad064a29b4187837d04de15d42b88a7114ea13ec0108a810c0229740ab835c81470cbc195801714de022453d845b004e0cc44d68325061e0df41b880b314ee144c0bf8966814329d427d845b02fa15fc8f0407f8e5a1bf2010c45502fa04cc33280210b02207453985b900ca1cb43238459028a27a4020807f1221026e28680ec81130df491c406186560cbc1be86bd0135009e195832f064a29b419889ad024616f42bd85bb002e29bc0be830f06fa009c488806113d20cdc04488590142028c2dc844f08b629cc53d83770b262a0453c861d0cca0c6a051c32b065e0c945368331135a048c2de85bb14de1adc54083770b3629cc53b83a3075e2f42050c5bd0af60cbc192832b14da0dec28084f514fa29dc32c85910b3618ac53c8a810cca1a7a044c30f06fa1cb4323814508b200ec03280be80c3048c0be85a30b4216745408a7314ee1adc17986fe804f0cac197832514da0cc44d68123002e29bc187814308ba29b44d681230b7a15ec2dd817d0e461cb4044884d0fa202844f4806914e60ddc2cc8a8114ee1adc27a85b8802f0cc4197832b135a0c94536830f004e0184488801704de048c0a18a6d135a09bc091857b0e46213439787d1011202844f4833700d2059c539837f06ee164c53b8a8114f2199434f84bb0a6d02862bd85970b46168453c8a8114e60ce429c40898e461f44397884d0e5a29b44d681230af605f40f88a7708b227a42cb85a30b4229e45408a730d6e0ce4332869f08a614dc25685b8802f0cac197806112220cc44d6832514da0c3c1be83710b7a13c428a85090a2e29f453b8967059a02240328017024a1c4c37280ab013748e453d40899046050c39387a302421a34077817713d1005e195832f0a2e259c28a8a7d059a1aec2848a77066226b427885bd02fa0c94536837b061e0df41b88065002e010405080a314e202240a186fd025e29e44f4817301de08cc2c2858714e62a04337811881131c9c37091d50f460dbc3ca868d066a16144f48a5d011229ca00bc51712ce005c52980110a2a29f4166850914ee13c404d87230e4e1ca43b587a30dca048439280f514f629ac60b81c9161e29740cd85e9066a089c105406186620cbc19589ad02fa0c94536830f06fa0dc4228896700c216f427885150a1229f453b86bb059a05a400880c3018200ec04d87270dc21cb43d1868d13d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39dc73880b11cd509c619982708af7080410390308acb104454145638692089418145598b36496a2a9c5690b2209ba24bc395092d14e62b48593242914de12b831f23f5149e2c9853f084209ba28dccab2475146606782a9030a136c1a2864888bb274c153845c8a2b103c8a292808a27164427685c50a990ab6156829b0481141657e84888a0308243b044ff9ad6079472444fd9b22377c6e28ddb0fb6368a27cc415252e2b9227bc0370b6912d62df84b4815f00cc057933685e70bcc52d44f58a5e468a277c6650bf1139e0d781c28987152c1f044c18426182a25ac433165d12b66f481e11b49125606682a508ba097a241c5bf0b9a139a1e8d1ad07a111e61fc826e88e70e544e3446d87c217441da4123819a048a235c99708bb116489e445b884220021a6c6450c860d3495f4459863e483c082840088ab09dc8cf4453806e16da228c48d0916112e2688425893e09ba20dc3fd07f210b42aa870304dd1006627824087ef001424484d109161274159853b07eb0efc13743bb8bb2105c2f943af884a0f920bcc3b302f20ec21d1c12702250e360be817b268d0a568af829486df10dc3b6436d894e03a21b2c30904b50d860a68240847b3204305823d17690d7614287fa86ab138c4bf4149829247d219cc6a9055a2bfa19bc51d176d0cd60a9921a863b0bd438b431b8002308a188c213154a0d4c0d7430f882226ca183c2f722e10bf614681a485e72c1c1d542eb8b9a0fda166c59725590b2604b922d0d950b0e0a882bd8952046a159c39f07b60ec209bc29713ae0a9c09b82630f8a06ba148c4d7022109c6188824d057a1e2c17e4235806a172a119c31f080108c62c9846104dd08a601a85b6844f08340d4422586e20df410b41f18916122429d84c704dd0726135800d03be2c920e3c43b0f5219343034189859e0acc1b88278830f095c95240bb848a02ea0bfc575145505de07482cf028905a62bb80e682cf0abc29692ad023505667aa80351b21055e5cb82ab06aa044a0aac489028704a407480e7189e050a0a3c1270916122407480e709aa0ca42b6827905ae16aa0a2ca9f01d1050e194827882830df41c18278825f3ef41359090824b136c0c38a6682471364088412182423bec26c90868243135c26d8ee0823f4aec07341198a1a039a088c1890919042e09387a101b504262a3848a8207122429d837e81eb1eac2fe933c81c30d2c07040c387260fc463240c18c160ed434c8482816f08ec5c540b38b0e18ca056c24705a20902047cb51011e0cc407540ab8d4a1812052c509075a1e02051d1d72656082a050c3010cfa0d4c131409b86e20df410e408987860ec2040c23b017d01fe2c9844480c30d5c355405586ea1aaa028c42f1002127c24d826f09a225fa013c3470ac9008605b8f2e8037091c5874017865e0cac00b80211222006c53a846d08e629ec35e846706e20c3c1bd832514da0cc44d680270abe16fc22585c702fa01442dc87970e5a1f640a186fd092a04bc4118a7908ea27a403b83e50a910146197832b002e0084488846714e611c4537847314f60cc44d6801b14ea157c2df844b02fa0c94536837b061e0dc42c585850afe16345408a7714f227a43378803149a1ab43558a7d14d617a431582c3066613048e988290452475452e814300fa208a010c01b002e0cac1978331135a0c94536837b061e0dc401085a900a229bc234846308de29c45398a7b0082051c2c585850afe08d43948a8114ee29e4372866f10061c945268a7d00ca29ac161882306661f8a028c371061e0dec198832b065e0c945368017003600844d6802714ea157c22580511046050c393872924461f643de805514e611845388041092a0fd42938a8e80ab005c2df832b065e0dec1b8858b0b0a15fc2c68a8114ee29e44f4866f10062b6c3558a7d14d618ac16184c080a30dc4187837b06620cac197832514da005c00d80210b7e112c2e389ad02fa01940288a730b1616142bf8a8114ee29e43378803149a1ab453e8a6b0bd20b0c199805514f611ac1af854c80ab08d48e9405188c211945388a7b008217240a34021935a009c53a855f0b7e112c2e3817d01da014453d86bd0fca1b8c2dc80410f821cb453881430dfa11a4097882314f229bc4f4806502e6040c085924314ee0f3401083a308350146237846b073d009e53a85cd0b4e13ec27e84f314de29f453b846908c611c4237880314e229cc4888a7b15020ce42f581470e46213431e91d68037005c198832f065626b40be832514da0c3c0138a7b08de11cc2358a6f122229c400d85b30a0213d453e8a770c9e0c745358a53066608c415f8baa80370cc4197832b135a005c0138a7b08d629c42b1846514e611cc488846f14de16fc225817d061e051c394872d0dca006c2dc86ff0b1615fc53b8a8114f219bc409401b86620cbc19589ad002e009c53d846b14e211cc488804108de29bc22586bb06da29f4056831d0036294a013c01706620cbc19589ad02fa0c9453686bd00a229e42ac802708d211845378a7300aa29dc03f86fe80ab0cbc195805114f20c945368331135a1bf4197832b00a229e400b802708c229cc2bf846914de0cc44d685590d7a1734225817d064a29b41bd872323aa21343ca850114fa1964401862b05d62a02013c32f064a0cac5368331135a014453c81330ab2) (ReplayFast.packedGroup 6 0x15d604f8fe9072a2ec441a86250dad14ae04f8fe489cf027c2738f29013e14ac4e18395186514ae04f8f1a89cf139c0a98575019214aa2bac4e702a6027c2ba80c90b1d139e04f84e7019214ac2c785758aea2dbc88b8e3c8b1f027c15091171f3915d604f91171f3514ae04f8fdd1c960a845b78fd089cf027c5b280c9013e139c3a68ba30b663e72273c09f0e16139c2048415076a19442548f9b050a0402273c6f9040e01d21e7c09f01f63f0460e80c71f663c9c2738e4902a60f3c7f6868d1d46027c9328f27018e1a3c7d943cf813e3c9c93280fb1f8200142da83ce89cf027c793926501f63f045b783cf85423f3a05bc68113f5027e04f80b701f6326a119c3ff06bd0596219826e81db081c345409f818e027c05b91cc81a7091499b409f8192027c0b280b71cc62dbc82e90511a520f3c63d409f82ca02dc73180b702ca0f0c29581e101920ec420482bb0b3212a45b786310852163c009839f0ba610e42bb8575080a07bc04f82e101a641b407682331556189c55d42338c4a188c55640ed94fe29f43108a74813f03241cf853907d60784062802f01da00ac0d8824504ca0b5c59d932d0326139c39e823317ba44943db809f03a217b42f245d38b8a14342e981608a5739945b7852a82cb02dc89181650a620e4c05b8c7b18d60e641df83c318de1c84032800502a6000c09c922b0d59059605b9123016e05940f083950c2602dc002906b0b6a4142345d1890e764b820b2c00502ca3104829839502a616d432890730812081c34546ad8016003465d465987821c0a0b8cab702e216841da464585ba2dea295c1650542414a20dc2c520ce14d482742c58a6214cc82d429b87860aec1d884a908120b1213cc651085a116c0098b6f0a56106c0a08c4f073e09e41e180fd81362ac205bc0fd019202dc86d8f7f1e1a43c407d909b000a078491992a11d9e430c14482650b6a14ac87d40b781f60a6c05b863f8fb6425a05bc29b0c7e1adc32280fd000a16d461480b70cb217d43bd91930d5a12ec3f746ad8fb642fa32cc7db21e518fe32283950cb218fc7bd46598c8a09ac07e80fb0fb6425c877923305ea42fc12986590d591ade0628f090fb63212322d2690fb6456a295c00508b61944216841b0a560f9c1cf83c1075a149c40f874705c203b214dc29b01f918fe13586b701f9157634082f923c90b4e3ed8f32858b140c612828084a3004c137811d880a0e7a07ec251058a03f43ed8f3881fb094416287db190a03ec7ac915b04a20de43ba8705050a03bc2ae811d05c203f425484bb07660aec8f882d30c8a3e022aec2c504a20de43b9916b04d6157400581e1032606c436f8cfe8abb09448be82c484a340cc7bf80fb2136001412890c30b6a2dbc32890f71d1e10241048f0d0eb22e8a128cf0d01f6426c6348285049631ec635877d24620f0c128800b0ded0f3e0059230858b43c493482c5205e31fc07d909706f20a143ba877b0e0a464c7bd91e31ab60aec25481010fde054c35690be858b0e54934429b8cb63dea05bc6e5019200142da824b0dc6153c1358b3f0dfa0a6c1d883b5165e0e641e1855d0c7e083c05b81ad039611c4627805f058a29cc53883cf14f10a6e00285b504d6092c37186e50dfa2cfc782801308120a6c1d692ef073d1bf67b383071ed90a6e15d83b307821574300829b0c9115761cc826b000a06bc0d58ab104f606c4012823f0392157402f800b196d1b9600285b504d603243ed82f504a638d43b98777036245ac892819703aa002c0fb81af154a09ec31f83b5057610246a2827f1aa11b8e59f8f05002600142da80c90cc22ca4516831f06460c940768a2b05c214e455383ad073d1b8628680988da70cc49a446c995721b0e5c383b08d770dcc57f465b84d6196c00086b7938e1b5c8b5827b23961d6a356c0fb212e2dbc745465b83c2196a16fc9db05be2bfa183c1e1060d196e9518a848537190414d865a8d474bac3908c7a8ccb0a1c33246a1864a28b234fc3b1076a142434f93390c7646ea34fc5bf23751a3e1ca8ad08d1b102420a86511f9d196632c87768ce314c47a3466f87262b42172c2e324ea0b92150c395054119968b992288cc33c1435281632479196689292e48ca30ec400283b507d215e41f245058a0a03aa327c53b04dd0556251815488b31164131464d801646e21a8c3512581192e2b487390a990d0e0058196811f15ac04740a38686028a1ddc39107750b2600482c886cf0e4c1b3464787221b4a30ac5450c2918f60028a9c8c67031c09b43478ad21f52059c33f016502161a38084852f031c14b402785a2009a318c43b076118be0638454846315a411846298ad619c20c2c0cb03090f561c983d48c3b0e4c3a7447183de08fc644402588e2009498046138dd646cc34e4069911221e4034806d10be020444145f3977a06aa2e8c0cb054a045a2e7c0a125ad172e7a582851e711726285826e8b7311c405e45b3872a17622d7c1f7070d07160e581c505a206ba2bfc57f1a2116b617a864b03a913fe27f81df03c235ca2d5c5990b36182a2c3c587005516a62cc859b0c051196232860a8b4f1424238826e8b4b0a1c1448ed28233141c08c45a3840639522c7cf4f20aa313483044cb899609ba2c3c26f0a1a02fc05e82450b55160e69d8ddd012e39ca2c0c1e11b4d15fe0f08d5a8667)) (q (ReplayFast.packedGroup 6 0xe94608402d805a06ec14f84e704ee016a03cc1e10325016e010919f00b500b60dd82930042095c130802d01fe1e140d38021000e01e4316402d83760a7c010825704c2069c00380390b9e03ac1cd839d0946129c0168b3b047602fc1f082b12615173e14f8293054e1b4c1918785029e1de4184820f0b76173a316c0eb073600b212bc1bb04ae0a9c149829f04ee09041078b4900b7016c70142d58042098c12f867305a9188e6ba826e8c0347f41d88021000e303403d88168bf7008408845e38a8214ec3c186108183455406045b3801e2cca2c7c10f0ce901de1e68038805f049c606802f048a01dc0e1837302e912ce2e2811e88ab0e0c6bc429180420a421f7c02116120b8491a432b86624cca087c0cf021e0cac8cf4227a47a28ac17f810e83fb46f4904925e833f12dc91d919303e505f60df822680b706ec1538e0104f614946c2817d1bb212fc02d8d7124761c2c9058d9480b70e4402d8dfd042a499a0bec455081206ec1538e01033e37f413d81fd1ae20fbc57b805b02fa12a415d8cc283fb37ec6ff84b11bce07f4421880a88ab067c6fe81bb054e380413d83b5076212a402d839307de379c6b883991785067e614819f1ae1110e5268b3507690fbe1c8819f1bb10fb620b8b2d25c90cde208844284b30a1c17b8258862312dc68a430389520cda163c15304db12e408041fd836209ec0108da903c216cc6e581fd1b72068c3a2874922d644940c987f103a507f60d8827b1b5216cc6e581e103de0b445ae8b59034e1494153829f1b0a380432b83031bb2067c6b884b11852379c6fe83930162271c3758e030d2a45ac8d991210d02319402d869b157a064c8c491c90cce0fb41f7857d09660b1c13681fc860716cc6e585251b0a07841c884bf2476470c375912122ba49d43a191b30f6e1b4431b863503261a643118aa50bc607442f78dfc833f067c6dc8dfb1b5237fc010858f03ee081c0d781ab228637f413d81b106222a942d98dcb0c660c0c1be81c50576115452643039c0206ac0d780ad0482181c18184371bce02c435545b38eb645b4914458f833e36e46fd8da91bfe46243ae876322d6457c2c78dcb0eb64744914458f9b5237ec0f091890eba45ac0cf8db9004206ec29282931b0a163c20483b107860e6c8f88cc301d205f43fa458f9b5237ec3458d94833f37ec6d481e11bfe008410092030ebe1d7489291a5222245ac6588cc3236e37641e183b1081201cc04a80e30362067c3ad819304f64b9c6e5430784d60c1a0bec00b1b5105ee0bd817d02710ad63a087650dd2211415a45758042492a2aec021000d1546010928c8a4b0a940dd42e58a4a0aa4172453988060e7a22cc45904bd14ae286855281a70dd406944e7838206aa0f4c20103d10f3e20a82070e2d0c9659485cd264906ee08280210376313c12f4303885e03e2172c6a523b60b5606b8642859f081c97282370ebd0ade20b86d08563467c12f8293048109e620786d0813f098c33d826106560b3c12040218042027c64b4021813e008498b41ed85f64baa0bfc39307e207945ed416387822712010c09f01f6008478f80fb013e00840b18f99050a03247de83952315058e07d8021013e03247de839515a23c7a010c0c902c609e459f802108762cbc34c8b8d095230a400285b501de0f3c04f869f1fd61a0417b8669107a20fc8c9877d188e0a147cd92d11f39058e13c8021087630a400285b501de027c7e98fa507260a145cf8ffb01921a7a010c0c9000a09e42da809f0042058c79281531c8a48cc72141638042001413c85b5013e058c0bf81531c8a0a84721417f813e3c6c7918f2f050a46320b1c02101de001413c85b5167e0f3c04f869f086e004c0bf8fcd02c6054c1508e4482c70adc796402181de05c400282790b6a092c04f82b103da2cf41ba837d0606008434f84370bf6058c33e42b18496001413c85b5079e027c01086e3056202c47e642b781623c82010c24b0a9e443c1858a2705ea0082158cfe11faa48cc79641ed83da03bc0b8800504f216d459f83cf013e0b9430286070b3e004c15880ab09ce092c07782b7013e09e459f8013081200142da83cf142a0b54192852b076612a46198fcd189a3c92295c09f075a285c23b8c3285ab14e42a4856b1426176c50f42b1849603bc2a7910f0a560c9451f82850d52286415882d5059e291450786251fcd0b96077824b02e2001413c85b5079e027c172854f221e14ac1428a190aa22ed2295d10f1f4a3c6c2ae8fa8864b092c07782b709ce2862172c1f701de092c0b8800504f216d459f809f0d3e4654300801302fe0b942a4856b0ac619da172c24b01de0adc33a867d064a0b8c3aa839f0caa0eb41728289142e28843168a1c85cb495c7d3417f967e1964992826f075a0e7c29c817e83db03bc1258171000a09e42da809f05ca07b429580ab0ac61982295c24b01de0adc50d84e7850a0a247d341ed813e00142da82e50d3e0c4437181ed141619f4350867483db027c00285b505ca1b8c59f919500261a7c1e785390a9215ac1cf8a3514960f0c2f084af132a27dc10781ec85cb153c8878a4284f309e404f8c3284f3027c79284e705ca092c04f827924663f32172c09f072a14ac2d985751ff21764144805b238645848c982e51ff515d604f85b30b1e15d22d9c4bb1fd1163e04f82891fd1) (ReplayFast.packedGroup 6 0xc9e1c88395211a06c47de814d07220e542349095072a0e4417d8f5683eb10bc008839500a211a426684e309be0e9c97f81f521b20c9c34d82dc864f0e5486e42dd872a437a0fac39500a202d445788c321ae177c2ed8897118e0cbc23e414d8002132a05ac24700362fd2012c5ef1135004627b8011098a143a00cc47910f9004600c84f70022127c2e3854b016a0084228856d004a0eb40a640258022008427b89e124f9006627b8011093e171c2dd80b505ba11a41c9839121124204699802501aa008424590850ab20f2c4f58681003100460fa80110066476427b41f589ee00442b385d305ba11a41c983911baa42047dd81e7211211248428681112a08fc0fa8327019203a22e9c4d108722004137454b802213dc066912f09ee06c41c9839109b237548408469211200047aa81e505f61b347dd40b585ba004405a854b0b6b142428385d28a97004416e80b509ee152c225850e8a97152c27b85b50c0502d61e380b50055180e1c983910a9637548408469211206c47dd8c9103ce1cf4892809d1ea9152e2a584f685bb004427b850d05ba180c2a58033230e47ba301c4f70a1e0b7428684d923de16c625185b489870e4c1c887ae802313dc2518010803321bc00c88a8814b130c43340118a1e16c427b84d1098a0efc13780110b6a029426c80210916173e2b6814c8b63143c27b80110b6116e686390bf0d02430a2dac3c30b630ebc010839f13c205822b3c4a309ed15661c9839121024224842868110d627ac387402584de0f2c08e401189ee0044012854b8a1e131426883c3023a09bc2518538804b13dc1c983911a6600942ac401189ee0044287854b0ab1047624f811c8ab3131426c84d10946277429c826e8a9713dc2878011004b009426884c5077e09bc22584050042122c2b68063047e48840e5450f87220e4c83f450ba4722c9c12381aa883f078420f44f7872613761ca90b288d30e541c9839708d242ca265c1e10d9911a60208468898721a4310886a88f321fc310888088d304c426284d108d209ba1d7c3bf075e0e7a234c3af071d0e5e098839500a211a41cb84d109ae151c236d29f0ab24a2a1cbc4690262116c24284b108f2130c11a826f06e20e5c26f8178872f0f0c2dc8397072a436c7428def1a9e025c2364479826211a423c839500a2116c30c88bf098609bc2cc859b0b3a137c45a88c510fe17ac7448f0302a63dca261c1310a12141c25ac0210566001a242c4dd099511e622d850b04de13745d6446d90ce1894310886321d221aa234c4a707fa04c429f86bf07c20eb4159413182620104217413182624a7c217813107260e4428e85470902121484090851eaa3eec0f0851f2082043c33b82e307ea074c13287650e3e10fe54380ea885f0e441ca908a88330f1c1374131872a0e44845802107260e4483f8547021208a42298b6308320e440f787ed111e3d6409a8131110a4ae44394419872207bc3f68878825f0e541c8812f20850fde01084a30211005e00b869687eb00043ee43c5851a06921d7c46110010e9e1fe847880870bec1c391f925d5010629e8d74807f010c01f8041110d010e43b804310e50dc62c8859907c10d5e01b83ae86ab02c46fd435384de0e1426a848c863f0bec1a94169a35204a68d981fc80c310bc094816907620d541da84df00c211bc02a416982d20c7a1a9c5330fcd0c7e217897f07620d5c1f04169885e0224094805108ea25fc2c8854b0ace15b40b4842f029b03ac0a680e6859b14cc17d81f30fce1f3434c91250b5e182a02acb2f00aa2cf2035c263063e097a030c129085e181c30182cd00c10146028806a86631504327406b885e0cc41f0812912fe164426185c700d60d5421783e112fe16441d88129165e0184355860706ea187a035ceff00d6014602883f70b69085e1a98b2e80d710bc10b806a86af15542cd84b486a70184355860706ea30aa05bc2f7241901ae1a9842f07c204a41f2897f0b22130c2b585670ada171c077933909ee289401a8089165e02f431c81ef00d635646698cfd198235540a981e5016d01ae74281ef00d6054c7bc8d931eea205404b8681124901ae1ab806b120628cc4cd8a39146e00fc3108df486af27c44fc89fb11f6188404b8df480d7177c2f08a3d121a292c0358b27140d0d4e0778129085e13dc8738e8708b615845978df10d060cc41f080890a3a354405e8f710012025c17d815310ba3042198c42f042f116c59783b112fe166c2aa4129825205a600285b4825310bc09483e10a8a14fc1d8897f0a120fd2094d24b0251053616c87308253085c0a68129085e25fc1d38a8902d2047a10bc42f07620ed426f8554829b10bc0444129885e0d4c1b8837d06f60d5c07480eb0e020c8c198814d02520ec42d884690cf21a9c1374129885e1c0427b83e10a8a0ec44bf826f08de0f1431d86070c0647bc9088217025206b21d3c39707610d4e1a98357885e0ec422d839708d90d4e21780e901d61c0411a814f0ef215dc1f0430183c248dc03c42cd8b5225fa158c203222a463a0d3c8450dd1028e2f880a282530d5c3c98215059a069c06281130252046a12bc58d083108ee01c8006832306448b141a582a608040d24103860244f4499835318cd03fe25b83a6817f008407f843f017e040c24540ff80422bca05fc9b50a1e09ba02dc021250e))) (q (q (ReplayFast.packedGroup 6 0x1fb40f783e10042109410c839f011e2ae405d4217803e0f6c01241f183e21504245416587c2108c0b24055803e0f8c02a85dd0bc222aa02ac01f115a177c4604025842e086200cc451085e015401280190bd2007c21883db073e0084244848b06fe14241b885a7066215841e3835708f902fe1cf8463017d114602a850e8863128c217437788c60dda1f1c01f112a0f8c443442f80aa10ba1d6c021225d0156218801f064e07dc02a81ab00320e545e181f48113022415d842d075910c600f84f7064f128c10c839f07860c9a1d6c421075a0fd2193c1630946032426884d9073e0efc1d684510b9e09ba02ac019003e0e5400883b307820c9c98e8055040e3a12022c03f10ca216c022885e864f13dc00885fa848f058c02a41f58bd207d2012c247003217a400f839108620e7c5c38461004a0c9c1f24461886200642f486c2886300642f48ab8864f00dc10385a2848f07dc0d580190bd2091c30d4019803e0064193843108c207dc21783db073e008424584890a8214241bf826f08de181a234c09710bd1186251842e886300641c89098884b007c0988aa1000a2bc21fac013073d0f6e29d8d7487a7126c5ea432f87ca0f9c2118330864f0064287402587260e441ca8024814b0f04601839e803300641c9839521b20144859401982c600641df83c300420e6c091848909161344137856d0a09006600c81f70246008400f816300aa0e4c1d9829108d2004426881ab1de6407c86090c50b722cfc302828d08a209bc526856b1139015622d8327066210b43114019872a10c42308019014a10ec5c68b3f192a11a426880548033118400c80a58726430200cc78d167e0cbc1e183d3094a058c137849f098618441ed84870ad60a44091851d144a0e4c32a83f500323da486a90d320ae0be42124019814a019c00c44c3967e0cbc23483ad09ae0152197c163003e0cbc1d944a5872639f2230c4f7072a10c602886c8884b054c144911a87eb0e4c7794047a4a6128c06485690b26490a00fc01f008e13da00fc4a3003e4a0a1edc385090d007e25180c908d2011c1ed801f0a72192c24543db8af2122a1ecc03323b1011e1ec83db076a011a034c06905ea0bec82640699e8a0bdc7b1404787b2011c92980c92301011e1ff8395072242346eb81e507220e5402390431eae04bc767404787220e5484883eb07b60ffc1fc908d00d20fd417183d91eae0bec84a8545074e011c317875503de2252023d2d507220e54846868709e209941c883951bae317c62e908d00023ef40f78199111222343a0873d0b0a1bc489287b7008e1b042f2845f0bde130a1fac391072a375c00081d30eca1d7437888050092179c09f90910d0242542a280c7002603ac13283f51f7901a61c883951eae0e441ca908d07fe375c0f283eb00d2425404e875d100a179c340909080d30fac1ed83ff07220e548468dd703ca0fe41f48005006e39b421281d30eba20142f3867f0cea2d8c0f78068884b0e541c882e305ea410c13091f70cf50bb620483951d0a37bc86c90231a9e3f641048097036e0bb21edc3db0ab90f661fc8399003f0e7400f4025894641f200fc01f0762143c01083ff07fa009410ec70f0a56047a012c01f076210ba00fc021094a0e4c26e802113c2166413784c507b2143a008c011003e00942cc821d069210941ecc3d90e1d109600f80250b3208741a48011073e14241bf83311ae90d262838424843b00942318461073e004410e801f090217f210ec0250022007c1ef83db1aea085e1bf9284804b007c00880250a12141c387821707ba0e7a10bc4690022007c01285cd0b7a141c38789eb0ac2131c0a6839107ca085c98781ef0fda02ee44a8889112202ec10e4025802210c41fc855307d200dc2348011003e053421883f90aa60e9c2cd83fd0892132c30685a9004908762a590ac804b0e4484f84cd0a96156445c88bd004a198c11c821d0692229a2acc65f0bd622c22a5d0a10d0242a2266c391118e22dc2f59098899711a4008843107fa112400f83a70b360fe42a983ff07d605342658f3b0b51132e1c8930f116622ec46088c30cbe429c6f190ad03ca17c48ce40258bd6009223ec39103de1fb4444885f112202ec2c144318022007c0a68469072215841f089eb14ca07bc3f684810662221c445889511260e7c310846f21460f8e2ed8890829b053426884c5074e10841d6832f88960e7a0a6c80109a213141d3814c864f116c0a6c33107c1007e008857508d20e5486f801f05f605320fac2030f8d05c626581e50b0105361ca8f6e803f0e540d88469003e439c0a68fe2817711a42f585ef112e2814441401f83620e5400080bb029a13340d8814d02e2007c28e839503a61d8c41d8a691fbd05c60088395064e01440d88001086207bc05d814d1fba369c72281e5040e22144418349165502ee6f88fdb03be1b3200fc011072a0c9c0fa832f07c6022401b83b102e202ec1db801f1e0237c46a88e871ee2054c04b885c803f06c423c81e503a61d7c376839500023a1400f8d4e88f30e546f7432f80220e541938051036211a41f583fd07f2121498792ff08f20cbc23e84cb029a13360f28da6899737c40ef8fda88fb074c8e383951122225c44788890cbe17ac2f390e088f30e5445088a3113e229c2f5865f21c237cc45281e50baa2212197c23f1059) (ReplayFast.packedGroup 6 0x4adc339826104ca193467f45fd83c20c1618284308be3002c20945eb9ec648fc27145e7881e2a0a271c4e31c750d361a68262868706dc1a145e5a36610c21b5c2e306d5138e8978d9c87df07842ac43178406176a14ec4e3062e0fbc553829d1619000600092c2832300040c8405b8002016a0f4c00103d1178600091368bbf000430945dd80022b9a164c0010591176e00091268bb3000441c45d780021c522eac00114b10c560008314877b00041de45d3800230422e7c001160917260008a628b7b00048bd45b980024bea2d4c00115a1169e00089d08b47000465945a1800245fa2cfc001250d165e0008a508b2700046524585800249122c1c0010ffd16060008b9a8afb0004632457980022b722b4c00116cd159e00091e28ab30004363454b80021b2a29fc0010d9d14ee00089c68a4f0004890452380021762288c0012385143e00091ae8007000400144b5800244d2252c00122c11146000917687273d2c7bf8ea5072633fa211c203231e0a2c3af827b22521bbc1a241c383863ce21f1c0011e5a3d447ca87e11f21070e7c08f2503860004375877d08a1070e23083e31eca108c7c1800122de464425a8f58805f070c01744239eca11841f1842300023e0c8b7919119fe11f61e184a488473c9406384ca87c7000479284f707c6108c23e80010dd61df47a592291efd11f6143847d028e33da211c423050e3d2a284c3270946032415d83af093a13442a98b9104dd011e19384d9008e44ea27bc46109e23dba017c3a324e2167401744f189ba033c2518ed90c22144c26484d50a9a171c4f0856d073e20641e544dd819e0c9c2518ed913c21844268854c87c73dd41f18f4882d700040b544cd8002316a230cf8108c23d9215cc0010571132e00086eb0e8606dc005842325d2065a261d2f1247512d625b92d0894b0ecc25492d0890f00048b4447d850e0a3474f44799c5644bc6c8446984ca2722230c0b11ef511467a5895f1efd11362549270889338c410bd12f1b29044e0898b1b022d059e0d780c513fe138c10b8007010e16840b34157a30e049c93880c50066055c08984e102e90ab61568241149206ba223c00b0887000457b439384d60e4a218c0010dd50b461e182d0885f10bc0938b5e885f12dc23d919b0f960edc8888e5323f9070e60681c323f90b4660691fd085e070e12282d1038510be00392710746137c017442580021e1a211c00125c50d163d58611227a19242ca83450d4a4ada210c5970ea1106613583c8828f0334251814687e715b42a643e5800249621f1c28725610f2600086d6872f00048bc439580022e7a1c9c00b23cd0e4626c8b8c86ff0004964437188223ca46578e26865b09bc1b789ce85bb0f0c25a4257800245ba124c5450a7e079c1cf80212301079e1e484188303080436041338d4a2a9c28880448263187463887ce825f101c24d85d7253d01b6036933e822b16442e440bd8002471204bc1df2595023e2cf8692810338e42088f6a80b30bd4935405583c2077c6e64049814e045200fc3f103ca20dc00687410d9a1bc48a880490266455a00cc0010659005e254840915e900468718001802e128c00f801107260e447dd908100aa006400081e1194e074202ac01700aa033c00c826504c20b8c0ea801700aa4cf4067826105c6007c00883930722420428e805921121d8c41d8a692109015602a8059803e005c098928280ab007c0088393072242048208fbb00220e4c1c8801f210a09ac00088332111014622489eb093e4cf2022c6410a46192200fc017003e0c9a01fc4670025005e27b8011802215d40f74011811e00441c883950aea375c00b8045065600fc047801107220e54028801f211a01542ff83e4807f023c0088391072a15d46eb8017006e39b4846803f03ca11a469a4045803e011201fc08f07220e54008801f002e01442ba8dd7211a079442f803f06560154593846f073e037c015401780a215d40478391072a004400f8b3b00b2001401b80810492171c84687ed00aa0f84314801721d209840974059803e01442ba8b3b07c901460478391072a0044846808f00220e441ca85751bae00647de81e703de220a008c01f1786116c04b80110aea02f2008c18100a200441da40518302025c02c839500a2023c00c81ad043621842b082568303025c02c839500a20b740c081af020a0bb60e58373255d0b7602c81ad0303025c1ca8051011e15d41764097857600441b880e280b3007c0448181011e0b7402c8181072a0144047845b0aea110c05e837f072a025c43690dd0d3643621bfc3951a9d025e1ca8479012e3a1212bce851a9e025c6f74059872a0144047801900b215d410d81ef04ad0dc62ba845b011e02043c78019072a095e0b8888280b30a9c13d808f00320e5402c905c842f138c08d4181872e0ed42108257072e0e54028808f003e0aec2ba80bd170e0ecc1e0852703de05c4445888711222234447885f0d7a117c279857d0302085a12bc39500a2007c12b83e5136a1084216844684af0e5c12b83df0769095e00f83e1084210b40094217872a156c90e408f803e091c10b84a3084a006400f839307220f6c01083e10a8215840f787ed1116220c44388890ab6113404785e906be4ab443c8257073e11243e187bb09120fcc2848055017711bc137408f803e128c1c882170ac2)) (q (ReplayFast.packedGroup 6 0x77c1bf4081876205e42cc85cd0889012e0e581a8808b10441b8401783423d9400b80811e4a011414783430882101c0ab834505ee14bc02584b925a22bd43e68409224a4724336404b880e0d14125804b03ee0bdc0d7827b04ce07847ad43459ec60f8c98a8215068a47ac684800d015e3672220cf65049e3de47b18443001a4aa476c84e30a3a468a203c24f1d5d0f8e2b28e3a868b002c1b1852f1f05055e291856702ad0a3e7b280451e4a005c0d0828f068a17c41f143f5880a0fd21f1cf6507c60f0c15d83b10952102457a8f8287c70cfc684434585223de47b883071ee90a3e3198f53068a0a3c8c9856708fa33da1a2c2911e910c0625c84c2808b3c94040801703423d941a18045060217c40ab86a51e2211247ad8ea70aca38ca0abcf65068a078421891b3231207dc75281571eba340c54191eb08121044511800d0881055e0fb853b100a148c8a892ab1a420fc42f38cf91c56055c6c843459eb63a9c2f38f8486033d942f88345049633fc1e182bb076212a47bf840904d62b8428e8a4f035a06bc0d881f706010d1614d8d00808b0d0c00b8f25034201147b8865b1ee901167b2804507c6101c7ac83450d4a112655281f725d9103625192831db2134c263853d070a079c29c434587c60d141c08d02880f3d6c68083811f0a1a947c3826b079209ec5148afe87c7002c7bd81e1096a09ac7bf4045808a3dba1c0c40f06e344245474343802e06843198f4a867f0bdc2774157a62a02ba040c0170c5606847b282af0a5a04940fb81670102153c1a1838106160dc41f1804b0be2101c0ab852f05ee49dc967876715aa1d943b1840f081a0cfc8eb9151232619ac428915725a22c643eb84ab0ab612620abcbe503620abc00081571b39101e29681f71a124b3c20784111a0632bc665404b9ec601a402592770ec619ac7af43e38d22176a1b8c3810102059c07783711ea63d1435881a308223d3c6578e288703032c09b43719e92307c09b434382ce14b40fb8f2f1e463c7c1a192cf081e0dc21a1c0ef1e3a490409b408182ce14b40fb82af099e02041a1838107c64bb45f281b1055e00040ab8d9687c734042248d028703002c1c0850f1f0a203c2078acb0f2217e21a1d2ed1eb5020678f8f2708923ca200bc461002e02041f1424f85ee0642040c461002e02040d084071e96149c21891250efa0d0c17b8ca1049e3aaa203cf1d1e5e3a6c19bc2890729020600b8f6508c202047a88f9505ee101c29785270f5a0e2c7c440818102068400b8f6508c20cdc203c461002e068479284310efa149c892840702aa3de41278f74880f05547a4424f84d60bdc93b87f9049d0cde7ac8f831e9612dc19b930524de38c49098f7c86b712dc3e740818342005c040835b005618321adc47508c2005c797910f1e5603442ee8f268227111c684408188c2005c04080470d223d242438f748103011c791401788c206847b2824b002e13dc1ad8f2d1ec23e5429781a31f1a044c75684b90f9e2bd400680811b364a6489741139eca0a940659289035e041458581f70102044c38b864505c6172a1adcf6503423c9429280c706b612dc291915d232603fc96885ea86b7012c24b8ea0807f183c91d40179eca118401f8f9509ba3ddc1ad83c3002e0aea1adcf950a5e3cb4683800b0261005e00b83b0807f068420384751eca118479280c7000e14941ad83c3057600fc0bc435b9f0633fc752852f00160d6a203c46109ba3dba0a1c4bb25a100fe2e285cd014a18f4203402b87860ec415d80c5024e00ac0a184df007d183621887430efa3dfc7a5826b13b2002c67f460b83be453a0aac0cd02a9180e00684428beb464412b45cba03a09020b3c2af02cd06462188443236606440e944ef872a13863fc85da87e70bdc1f944cd840e176a1d2cacb074a1872138c43123661444404820725ca3d1c20a84ee849b09345e48bc704e111ce17b85da884707dc2ed43f387e609ec26643f3835e07dc2ea43439ea63e4c2fa8eae84f317fc13c431396d60f5a0e1c1d325ba29a20d1c40f0d61068679c83131eca0fcc0e18f251efe3e0c7a5826b0a5e11cc1e4825722d609ec2e591911d4a11fc2549271068633fa0ced11122521a940d181a104f607dc8ed819d0c15070e0e1831307e611d47928f7f1e9609ac1e4848704f6172c1718ea508461a948ed923d0cee138489843f38626070c7b283f30c06092c7ac8f830a5e2a3c8a691cd08223dec71883f1042d180e3068f590c063a9425c8a830a06102424789b10c27185c1cf460d85ca180e7ac8f7b1efa080c224c40f1015108e7928f7b1efa07841bf43f387e60c4c14d8f6487e73c9467f824b239a132a189cf6f0846070c1898f59019211221c9c0c909463b6453384890a0a134c1f943139eca0c4c1a2c4a31db214742a1853d03ce0e7c1f5914c8627070c1a28f2506260e4a2ffd1290a21108e7b781c30846008426b81070912126c30192b68847070c022c4d702c60ecc65483b5008a0e146ba8376868b3c941a28f6f0386033c21185fe8c07165402245ff9eb21126288912909463b6494184a909a60ea42a683b713c20e7a211c1c31eca108c7bd810f019e3df47ac82270d4a147433b82e3131a1124208831907ad108e7bd8f651eb20784211434583863c947b780cf09ae041c15d83450c2209ec24d80450b2a) (q (ReplayFast.packedGroup 6 0x79c91341a580ea01041a5805d0516128c76c861109523bcc1e281a5218a09ec16a428b83361d4411a84d503cd039620880e4849b05d421f851d22ba2e54246411580ea045409ac4a307c50456822807500ba41fc25180411db2150c0f3839f07d6147418c9156814f194c26c8127022a150c053411589b21d42072c53f224a000c3dc820107ae039409a81d480eb01d4742819100ea110c0058cd500ea017408a8e7d1cc6095c8c8843d0fde12dc74883291c3506f6207824d06d5045603a8115229239ba08ac07500ba39f203ac11500ea080417a81d50ec6457c8b390da80eb0454145805d088642cc1008175037a08042088074837b1d343b281bd031a074203ac6f900ea04d42ed428b822a110c005828b056205dc20f8d508563017484583c3000e2cfc1d8803904a30aec21b863d04a10a2e02e8443022a002c859828b1a4e354c100843f0df2454427c85da851742cc0cd828b056243648598209082a3bfc97086f5234a1d243af92db031a1a72158c2d120860ca4849428b85620b0c781828d04020a2c0f090e0858710542808efe8563066c168908a822b110c15881150a6205d6208820105e1045602e844305620e84005832b04960b0c97982f515b209ec142811502ea1bea08acefb0d4a0bac3218483163e045494f4175800e49c41d180390c7a2d8c2ce81750d761392161c2f506b22b6413d82c3090e433a1accad9050a133477b433d84f60692175d32505d60c92195c05d02524142194c18509ee001a178c22f07ae06343d8911103790b7e352923d0cee15ac34b42b1856204a415090450c7e426a160c13f224a3262158c2b10252110c005805d033641fc16086fb078619842b180ab06b22cf2160c05d0252414497990d30fb6432a158c443001601741588671213245246ae42b189de42fa126d1510fed092631e8178846b00bc8c342298a52148422784fb058107a6100876508c1073e17a82010ba905de0db8d4e820f414497a90c481ef0fc41ea405f850a167a02ec3f700ba3f6407b845300bd03de07b822900bf017402f8f6e81ef017402f83f71b26041c717405d8aea0172039c5a3082e078410185a301ca000c0f4854b072e077419e8811036a46942fb82f100e501760e7823502ee01746c5824d08860024679928d1c5a205425c82850a060ac42478f29049203da126c05d02ee073c939928c846b05dc02e81cf09623c7a0e7c17700ba389c6c5853d1e4d06261e4818f084905de301805d1b29041e006850f0eca1d340ef865d040207a492f81cf03661614083824c81cb08048cb853e80bb11d42a8805c814b44b4761405d8aea110c052805d00be06246b58009199a0b7c17a80e51c220a1427f826681cb0014125819b024e039401783171c9608d41cd817681cb039472742df80be461c70882850972450468a4189888602941d0805d00be0bd49798ad904f60a140c4800506520b7c23b8cb90a7a344a16fc05f046a3aec1618dad0a7a3fb211ac6a505be08d2161c41707da0b0c34443299b5e3b0c0048d17074649c4093859d09ca1b142594189814a017402f8469230e3aea072c287096e0014125819b024e10bc072818906520cac3bc85570cf508d635289db15fe0b8422a40a580ba017c2bd80a51c820bd422040a5814a08d22bdc05f08fa15ec2f3805f0a7a3fb40308fc08bcf39040308e4a8af7368c0308dac80bb179c2bd803700b917ae0048dae8bcf15ec02f85e709623eaa2f3c55b0af5172e00484428b8703ec925457b8aea15ea2dbc50f087d15ee02f857b1c7e368429e8fb28af7017c2b78e4687cb080c1f2456f804204a229ec1e505f904a62888431222204a223bc0091b510f961f292090bb510fe3a6876503f90c462478477087d017e188803500ba017a230d18920d1110610085da86230c442b7853c8623110401b83110ab61184006850f0eca41743fe90d6862311042b7805f001a4b7c3b281df231e00dc36d8311006e461c2bd86470ffa3c222bdd06f20d60d7c21a89b086d71d943a6820306d644322b7c4410ab700dc8da44698972054c4724441888211a42ad81911ad9156e0068e630b063a3a234c44108d214f22a2c7db1bfd14f66e5819185ea0642220c4411ae211c60ef800d0985110608384708207151c081858f15e2042422080dc8693003420e412f87f215bc2a38349000a04ba083c00d0402143c3a6876524be09ec08344f78552155a1a4c54715e20d24271c59b253d11c62778dfa85bb06341bf410783be161412e81ce80bf15d402f40a587fe029202fc05f020e003400580b91985041e20e810681730b741ce808880bf110c0058d3709c600d41ff81db0d7e15140f3839f00be02e4009405f87fe0e7c01a877f00be037c238803089df078417e44e38886137e0068dd8898700842ac44b584d612d205ec203017912ae6108030893f078424ccb170a7511f617a831688d300340ef85a288c303242db4229819208a2229c0c908a5041e08383f7040615d42eb8dee8893042457884418a0e0e7424f8164820f041c1fb908a85fb179490141078336018425890d91d1a151c0918f0b0042170c0a98107095243e42bd82fc880f00340ef8c54833311a40cc4353819a0d4a1f1c3af07110e96287876486e3103c2918345951e45743c44343850e0042147c40f074906860ef855882af) (ReplayFast.packedGroup 6 0x81c1c8440783be10c48d9809c88073adc05d8eca85db3f541a18f9a805f395c0178e428313041417681ac80ef06240678077079a062403984dc82c3054c0b043e38a6a1d4a1eac2fb08810f4617a85da831304bc0c443c9819201042518ed925060d1c08f84c5078b1de41bd91ee80e7032403943bd8d2e19e203bc077000d0e8e2d4801682c305840804189852206221c8c2fb0bb5062609185090312104c15c83cd02c60c9c4ee840317e209bc268925285730ae4005800d19690ae666680091ad50a1e218872103d900c614480308313104c15c81891d66002c2848ce283130e8c0c48ec504b23b0a0c4c00b07220a1c0c443a3872e3ac419f8ec48723142467742b987223ec420983910572002c28483a31a590e4620982b907210e8e20a92ef064d0e461e6839707223fdc20a91ff002d0e461e6801702a60be429a83910daa0a2420a8ff4872f0f3416142b988260e5c15c8fb100160ef41d18d2885730ae405b8fea872f104c1cb8fb1079a002c1de83a3064e0fac00b812d1a610ef628486ac872f0e5c7f583cd066e3e9c1de83a3095e005c0fb853500850ef61e68399807247621cbc4130016003412783970746359c144839887470f0c0b183b1023a0dba1ccc4191ac90e5e2848cc88723054c17c8535223503f61be80fc871f090410784e68713081c379436b9c9e02c4724423d967e00842fd836b071108e6204866c826704cc941419588122a4209ac1e10e821d940ca88452311040e352823c8147033c08140a18b16028a04fc0a1013d034e11c80d2825f032409a410f87fe04ba028c10f00a10dae24d844a86cf17342da406d8b1a01b21acc0c507450ce61b98338868f0324282432d8a6a0bec2b442e585f60d9a168c5310c39097e68780091b4d09367f0823181623f6a05ec429100102ee221800d017602f4017805d0462005c168912f0a8908c6064800d06a60ae492341e783be0bd436640bb804200bc02e80bb04620dac172800d02ea01042518ed90702150c897800d0d5a37ec6e781e7073e02c41a389b11ba108c605d825f05ca0034005805d005e0c0c12682d1225e3b642a184a30082330c6fe811f03ce02c406c839f065a08c44d8425f805e02f48f5800d06a502ee05e802f04be4174020912f1b96077c00690450bae16040fb906b0c622e3421d8607093a134405d425f805e01741ac825f001a002c8978dd90b62330a12fc3ef0a1e097a1b5c359017a41721acc0bd005e06941a9d12f1bdd0d168978dc4865b44bc700432ba09e3b5c820839120a908a617a8016817b008405e805d058502f61728229001a00bc02e80bd097201d418140bda25e002c0068dd919860f0c31880bd1bf90c0e8978de685cb0174172841320a10b9628783ef005e097e12f82d1a25e37ea03ac075002d08a6168822905ca00bc02e912f1b96005c00680f720d10b9602e8017034a00bc0de82e5225e3612172c531225e37f41728abf1c0108a6168805d20a200bc032805d1de644bc6f3800d002e31d46398003077a1e943e990c105ca431425b835b17f211ec11483aa85a300bc0cd841d001a002c195912f060635fc1688cba860700bc897800d1b0a017400b82a106050cae20e800d005e0ca68978dd8863344bc6c0401f803e005a181c02f225e01740cd84cb05a232fa178c531002d0b7602e82d78542005a161c191002d0ae61428188856314c4088428fa25e3722145c9e71be9097e3b28741080d0936207834506d508d60588d5682432e340908ef122a642ea0d2c4310e8606920f4d12f1bd106de8978cbc817b0b7405e41a5a366101a0bad12f1b8d0586384825682332bb40008cb4805f0174017801680230a3400841159d2a02c474b40ff8bfe03fa088c40f151d041e0638e5c814f12dc03ac5f50fdd015e20787f6805f008402e8075005e029c02b8e7d0996002c0db828f0a1e152c3a68e8d033a398c88e8e9080af029c1d0802f00ea017402b8e7d09463b641c084891d1a041c26383850c760e7c3cc89b0820f3b642a184a30912010462b84ed0732173408c876902c103964d8839e80af00bc03a80e500ae333c57684a314ce33643328cda81cb01d41a58041005e0a2c66a40a780ea04d40178e6e80630bd4252402f80ea017401780310016029c6a180ab89463b641818488814f00c40178075001a002c2518d37071e0e242018cc2811b34cc65f807389460e3c20183888063073c2878073006207a2039c02f0afe168a018c1b70a96444415c826504be09ec046402f80ea00bc02080310822128c76c84890a3a150c25482b107a1017e3528465015500c603a80e5005e00c4006804100ae4bcc2518ed9091214742a184a903ce14241cf83eb00be054c1428101101a1c1a02fceed081a360202bc041033624dc1a983c7046900c60e780e4805f0394125807500ba0104017800d00be0e842518ed90912150c0a38de703ce10341cf853909da14ac08c814501d2015c16b803080bf039403a805d20fe0bd49798ad9050a0484088402f81ca01d402e805f00e6430408a8041033624dc8c3828b005e0d4c5b1846308de16fc956860880bf152c8888041049641fc05381110952131426884d700be0cb40838ef6822b3bcc10085ce81cb045403a805d034a0394828910902e9039608a80e500ba41440d2c11500ea16dc12681a48563))))) (q (q (q (ReplayFast.packedGroup 6 0x345c00ac01525b1115689784510552061408d82e302a21b52228c5eb1a2d113e22583af089e005c298851509723aea227c31d0a4a342c207844f1c7e0c3c7d9444fa25e368478e800905a1112e1d78fcc85e7105c10382f2863b0c741c0844a888316a47b2443f80e63f8a18ec43f075e3f2c20784411f3a080c7e58073063910fe21f844b88820ebc7cd847d1ec910fe1d7843e863b443c18e8016888b19ac3da4441875e0e8a21fc40f08770bc454744398bca493a202d10f151d0f8e7e98e07002d0ebe20283e3075e3ed42d48f28885f16a46c54405880a0f8c21785a91e4d10be2ba8551086246cc7238da903ca1a7220cd24b09fd10161d78fb3080a07942e18da0880b177c2a88e3e87eb14ec340929a87c70f341d0836707c63e8c02e8ff708620bdc8d985c9237a3afc95a8e4a87c73e7c02e8feb07420f341b382f7062d0ebe12583cd07420ebc1b343a5874a02721d7c3af018e4a3409b8fd91fca391c7f485ff07ab105c94843d383ee06c499743af819e02fc2518ed90a4a18441ed811f0a82036431984ec817f00d405f43679f7e00167e6836707a60ebc00288e91db90ebe1d78f9687a73e7c0108129251a391a1e4cffd05f63cb21b3c3671f2e3ebc06483af875e4a3471f43af80ba3c742939125259a3ee21cac3d3065d0d9e1b38f9d0a4e44941fb8f1b1f5202748df80351b3e07947d0436786ce3c8c1ca855b1c890e5602e83d51fc50d9e02e80cf251a149c218912502d2389c728809d05f60d9c01a84fe86cf033c9468e4d01ea14742ee8e4886570fac2be40bf87fe128c05f8560864f033c26d851909190b8610392e0856b01dc32282af148e2f92156c16b0542342214ac3cd05ae048a148c1df22e106fe0ef81be839f208409e412380223f6400883cd049600ac00b828d0522002c00882950b4240940e780110246409474385b922a63c0214ac2f500221684812845121c90a462d08d50851f07840b8912f1d0d0a361e6866f002d0a261e182478c0200c211ec431093e46cc0d8887a80630f0c00882bb00620ec20dfc00d186207220a6c20108e500ae0158016806316640bc85cd006104360ef85de8133077c0e940398a5e04c2018c50d0b8a161a015c02b20a20264015814d00720f0c31880210576148c218912f0952464c8d981f3037e02ec0184099805606442d48f9a809f0f0c00883b3076200842cc8367000e13a4043807b035e043404c4039829a0f0c1d983b1004212a40038039263216641e183af073e1114202804f0dc20dba11bc2370a2107d62fa81f2837f2fbc7e8414d805600448278fcb21721f6c85a402ba292004482e83c300560ec459f8021000e0ecc2cc8631002200e40df82f508a205347f0848721d506fe008866f1f3a40a43ed9024829b0fd4242402b8056038e008905c81bf0a3c15a91510fd500ae01580df0022038c0c88fdc81c711f40088f9d0022279c81440df87860ecc1d8802106ce10240038439010e06bc13d84a7073e0fac2bb925d01d60a543da407381763f62015c01100560bd403985db03ea3a22015c01107860ecc1d880210b32111458080070b9a0ebc23389c1007200ac06f80e318a20b840bc8063037e0ab40eb809b035e09ec4934123a04a11f4870407385ea409c2ed401182460a4400840319fae43541658dec802300c40678011225e053428483271db201cc325416383ca030a090c53505f62632060c1e1013902960f2857c811f07941bf408da5fe023c1da403182c6023401880a51d8e048476f84750bd200441d08061065610ec0608e9e824302ec75940a5806202340308011087608f40528f5120b2030483d40a582c60234008843b00c200c411e80a51e62400480680c184ae10c417d8535107646cc33640a588760a3412b8431104a46a40604031811a091c01882890022018421d8475074202940908f191d5a0be429a8473200a1762144c39500620a141238288872b00c4123828508a20e5417a8f82851312941ca82f51f29091e11e808c814b114417a8ea4811b058c052824705120f24835808d0b4e3a7c76b83e31dbd02367a8808d20f50f26804900b1e624004196900c851302940b18289201202ec7da4289814a058c14480bb1d66058c05282890176169c7db4289848e402c80080b1200d02960188163014a0f241448f1508264412144c5a505110f2601880a501763f92052c2470062080c05283c908320f4475643c9a25a005a052c2470176005c88b80a48063058c0188e9d1daa0bd42438eb08063058c1e480311e8240f417a84871f4d0f26284807380e60f22214c2f50b910a261ca845105ea3e3a018c28900620e547a14419a22e212c7ca43378d362b120b1c01102c6142403b80c9225e0cda200c4e109490cde2578995041a08442008572825f1a6c3b7408d85f60c5a03bc64523dd0046123801100ee39f2023c4a9169d00461238077052243140468077008e0044779408d80ee04bc0a68fcd025e02340a6c45b029a178c3d5408d811a1374097408d80ee04bc067808c825f1064097824700ee0a447ea412f848e106403b812f008e3f5c7d683371d6d106620c8247829a091c1d983b5085a155220cc0c9083201dc20fc24f20a1106600b80770832416c2d49020883301dc046c4430742002c00685090119057697f815d0d25104e14283948723) (ReplayFast.packedGroup 6 0x37941738df2810f37e404390668153009c94680171fc612747e5910f042a2c2c61d914304f60bec05482a5053e00cc6d3898d1fb502a67f182fb1f5e029e12a877b0eee454489291c9012706543364033806602bc069824104ee0522043c1df0b7901de2d48f1e804f01dc013928d0a9e021c8978137017a013c082829f0126005c2998c29011a0bec2118c29016a01940d58ab101aa0df411f830905f62bbc5608a8b125a2ba40ef81e10bda02a2049c0170542431a043c027251a0b5c03b8027251a30a41e78fd0804f01dc09b928d0a9e021c00b809316160a942758c3b03622c2c1528215026e066c89780a7004e04bc61d81b1042a0bec1a7831901e605ee25d846681e703cc57a412f9baa028600681df05f61b32013c065025e14cc17d8167033e362425c8af5063e2b1c57180a1004e088c557412f8a66067c6f5812f1df5029e05380011bc504be0068362814f04bc0538e0f08aa3c62097d23f1bd9024e09b912f012614cc09b82fb025e11940bd80971bc105ee0b3832d1bb904be09b812f02ce067c0d18e0a825f0bec0cf8deb012f179404c409381264c2485884970a4a3bba049c0930a62029c1ad40938c0637b2043d28d00ee04dc8878087012e024a079d261063d025e00b8137225e0bec04b8fbb025e368a04bcb0b054a0dec1808fcc8127005c09b80151f863f1c1968fba810f3ff455f8fc88107026496e8b1280ef01dc041928d0a9e024c00b802b0616021c1509050810f005c23485232326302427982f90a661c7c09d855f027e04f42c4817b09520ed46148065000e0c4464c808700f602d45588265239224b4574822105221ae422f927e8127020c94680170b520a8482d4083812601dc946854f225e03cc94680170a6630ec0d88b0b04f608542f4830b05f62b0404b808303b20d3c6e241d982ce076465783011afd07660cf8dd0810741046e38083001a0b1204bc2fb0a6601940cd85232236099c04b871f23260d040ee81d902763024105855f189503ce03b928d225e024c00b853305f606440798083042237144c690468423059c6e7840f234e08b48c28d7e81070bec29990411b8e003404c800706c61d9476b91930a5a0abc0f98083057903ce17d853301e6084482590491b8a0cdc96e80988423059c6e793051ba1059e17d800d01324b7c3b240f3a08241649869054812701dc946912f0126005c0798caf0322413482d8dd308aa3b7a079c191209a416c053907a8127005c07980930836413482d8dd320f200340ef840f04224614117409385ea148c8a8809302a300340ef8c3104cd03ce00b83a3209a416c83d930720f1024e7068ded00ae378a03bc093225e4a342a7910f061630a400b802b023603440a89175262a059c0b98a2700ee48cc6d08d0b0012121a03bc02b1f5a3adc234865901e601dc4c1415182360234577815124663edc00d8fb482a33f5434d8fd082373ee49198fd6812744bc231811b262a05445858caf012609ec8878017055608e4166840904fe313425c8eb2859b0b3425c833f1d650aae7dd8fad17da3ada0a8c463002a01a478f8da30a664a347dd812f931a3f0208dc30b08c60344946854f221e046c585801704f604bc11c82ab1f6e30b488d83f30952054422887510f7d0aae58a84b708120b3211cc2391f5504be1b28fba823700547d58fc31f8e1a6c415812f15de12a434286950556046a231cfb91f923cbc00a8b0b251a3f5c6168463096e0abc7fe44af863a3eba24ec0151f79121e01c8fac855300547e1412f8bd200547e48fc71d6a447c097401b8a6a0bec34d82a925fa10242f781f707622c8400d81aa89074b1c6fc447b888e3502237c1df0ace4682234c1f324da1f3413d91250b5e06ba233d12f1bc111968418569210d08e617b8c470ef61ddc8a89125239208e41eb44639f723f5c76284b91859118620782a888ab00344d7435b82224412162c2c506b641621bdcec5033e3b0a1b2cfad1fae3f5425b926c842341e40c18ede820b06b40d78105039608441bd8c4f06c9113e0588fe0889b3adc76180b11d79112e7628e111d363b0c17d82070a664bf221fc2a503122b5a1e7c137251a3f5c7ea8017221e0bec34d872b190e07dc56b8eb6875f033405940b5816a17ca1c6c5a919e50c760918fca862736940f28fce85df493c7d042e78a6a0442168c1f70e950afe0048da485531a6c29a82d084f34cf458887aa83f30a9435a913d095207e2115c5a91e45080e2d48e26802b3f9400a8381089507e617183ec8167136c2464015863a0ebc2258015002e07e420780570f6244a45d38edc802b112c207831d075e00540598faf002e08ac7ce8203045a10fa115c1371fc2042c13c8eb8837b054425486b48167103c189801700ae14c43d887b50f7244a488888090e3a46cc5d3838d016608ac0de8eb105520614171813d02a20d62115c40f162a06f47d340b3881e2ffc7cb82030ee24b4c96c89cb231e14542fc82e705de0afc115921701650c4e2078313002e015c58a87b122522e9c75981371d850c4e7d882a5002e14c42268514802b00547ec42d185f60c4a00ac44b081e0c741d7844f079e005c02b853105a21ec428a9129222212e458e8cdf002a3ac21e7c40f1f62005c02b8531162a0b443d88515225244442548b1d08aa11840c281bd05c60f3c71e44619f4e)) (q (ReplayFast.packedGroup 6 0x2407180bd00aa00241e680ad00160bc409840ad879a00ac69592ab1a5a008405640bd80aa002405e412b8d5a110a05ec3cd005602f4058906e80ab002402a806120a101560048e630012015401590551a4a04ac82940558012149c892857500aa1a74835400980120e8a03bc0b11a7100260108009026a01da0a4c547089104d6004924b079a001c09a81591ebe00340ef84b4826b04d43ed8583001a37ea09ac2f502a2377a095c567040e07848e04009802200240958135024639ea09ac017246639f2095c00904060024030808d0aea0ae408d827b09fe2e0413382f51c6d00261d1808d00c215d408d827b088604ac1c68009085d04ae005812b1ac60724662412b840e2ee417a8d05037e32da08dc189035d02b659f86591e0a1e6c594833906de0ad410780ac822f344c0048daa81bf0afc68640d5a27239b2046c0b90055020e3388ee8807b006c06480d50036007c01e80a7011a020c89783811b9d035600d803d08a6023423a812b003600f4046845302ea020e00f803d014e005400685d70a1e020a01ec01b019200f205ac2fb002d02a60ef81e11b0d029e10a879a811b006c064808c803f006c064801f0036029c05a80a90022412c0589046816b44bc05380a9003e035461d81b1016a00041aa8dd081ab007c00d80a7015203541c0907681ab02c41c090728153006c064801f014e006c008803d1f5641348258345000206c40548c3b209102a600880a8807b007c1e680a701aa00f461d81b1002e44bc06f82fb04ae10c4291883b2366454404940df8002374a01ec01f079a029c00b852320e2454401e906a81ab029c7dc80d1225e368421c8fb281530cb47a240a7851a007a049c5350125007e00d80c9003e029c0548fac814f007c220404f85ee459a013c0272519007e373801b803e12c405380d501be048c00d86330056417c2e08d268037007c05384b1009e037c06a801b088e354200dc01b003e12c402785c10469037e053801f096242ca06ac0a70036007c25884af1f963f6c319844e814f008405340bd888e34aa053c0bd225e037c06a8633003e12c482890691b96007c25880a7002d035600f84b1017a44bc02780df01aa0b5c08283ef034a37a2082c00d001632fa06ac01f09621ab416b9053047a371a05ec02101be02f43198fb0817b006c00f84b101be041422c82930a4a1134903804f225e02f400b862f048208340d580d5178a10247e685310fee125c3dc84510005041605a8fac81bf007c25883a2815b004c1b680e7189e0d8203ec00d001632f2032c00d0016330200fc0ad003e01f400d8c3b00424a3406f81b100ca44bc1478499001a002c0168cc081bf0b6c06dc24d1f9502b600f80c700fa007c24e912f020a06946f8407d822e037c00f8137015a006c94685232326005c0d2807d026a036c082908081b705ec3f7407da40e26dc06d811b05fe002c03e81b6826b3b8477680b11dcd04be05890a081bf037c08bc0c7003d03ce317838e81bf007c05680df022e04dc89780f2822f2c2c13d8215096e2a9434c8637104a095a03ec2a5026e05f40e0824103520b6499d811702da01f425540f3834a380206fc01f026e02b400d928d025e037c00680f3020b078421885fd0e8646cc17181d104c207dc1328c3d00f1037e09b83ef020a037a097c4b70a46464c20e800d025e005c3f781e8825f02c4181411b88621d0c4db80db05c609942ed83d3032d041606d8265026e165c0d280f3a25e382206fd0ff2196060c78940ad803e006c05680c70ab604dc7e380d39f7602c47e040ad8036007c00a80fb251a2c2c14f852505b630ec10a844d002a18bc05691070c0d007e010801e815f07842bc401f803e02bc0698faf187606c489780011b91034e06980af003e4a3406f8b0b04f644bc00b82f504ce077c14540df961609ec8978de5039242e2069c01f045502be00f849d251a02bc8309043209e417c20780de815f007c24e928d00ca0a3c2de80168153149c892912f1b8e077c4248000803f0234946801b015e02a410a80d3003e30ec0d8912f0002373200fc0b1187606c410a912f0f36007c6e840d38f3602d67d980b11f6d02a661d81b101523eb2057c08d016a4a34057801701a6411c1a280a7801a0fc4053813481a744bc29882b120e609cc6e740b5802a3eaa057cfad0c0605d2054c00102e9029e8a892928143077c6fd408da51a0e8a041c741034d00ce08d8f2e8037008400d4027842a2c2c21a889915a60d4200dc027006644bc614928d0106005c0508137011a153c05382fb015e4b1c6f9801b1bed029e24190bc8143005c015808705f611ec0918dc908de349a043d0bd0246419a041c027251a005c2a7803318523f8c2578fdd1f9604dc046801b1fc100ce013928d002e02a40438083042a2c2c1528c3b03622cdc14f8033014e02d40508dd6816b009c94680170152021c09b8083042a2c2c1528c3b03622cdc14f8033014e0bec275854f00ca02bc29a80a11bee360c25f8ae306120c841478aae814f00046fc4083814e021c89782fb026e02d48478dd700a6020c84940b585f604dc05780971be611846fb40af812e3792053d12f0c0637e2043c087225e30ec0d88b0b015e09ec17d80a11bca372429a80a6815f37e4833800d03cd021e897808705f602bc83e8dd700a6263484640af880e) (ReplayFast.packedGroup 6 0x3a6474083011c450346068801680af148c8a8801701a23a5c02b8e8081a3148c8c984b70fde39f200ec0090c66002401f801d01a2042c00b81350a46044c8c981f3218d03460bc8008803b0024319803f001200740858017026a148c089919303e60eec868401d807e0e8410f800d001200b4063810b236a18bc90384eb002e05bc0e081350a46044c8ae801d02a60342076c039088600fc00680cb001100fe005800901fe334c0768d411aa200fc6ab82a7028500fe01f8525097e33a2076c0ff0012002c03281e319d2334c67e8153006a0ffc0768d53122e18cc2b081db13be355c204851d027e1b4438c813881db002c6a8841701d903fe00580ff19a9050e07882e30bf903fe0af81430012002c29280ff1a96159467740ff81fe350a0a1c00b001a05d2083c1df074903561038417136e0b8c5e581bd07d9020e291915d097e0adc01f90b68103104401986d121d901de1ff89308073110c040803880a712ec64f4039801218cc005800d0012092c01c8e6d183634d46eb924b021641f47ab8ee30a4e1bd438d807701e6425402981ec80ef39b484780d505c100e6005800d001205ec01c80770106041c0a18e77216214bc0858017050e3bb20a1c00902f600e400580770106042c02985232326323423f41079cd64224063810b000e148c770815900a61c7c0f640839a7a34cc69f8523232614940a18ce480ef0084079804d9a7a01dc6994039801205ec006824b0306013401c81071cee39cc7358e79065a11e201cc10b002e014c291803922a2464c23f808326210136004817b03060034125804d020e39dc735810b08f214c424b8e16809b002426f817b0306087c063810b000e18bc90384eb002e05bc0e0803902a6007425d90ab0ce2421a00ec9e5147606340c789f3141a013413a801d1662280a0c1c00b1a6d05ee00680cb001601f469e83ff03c6076c672851d092d05e601080f3a40e116414980f28197008404fd24b00590206221800b001a002431980310102334c65a857505ae3342040c0090c6600c4221800b0102027c0658d4e813f002403086330062002c04f8d51046a3502018c5250061032e03080090c66002c0bc817b15ae032c152820f035a072c3228c4f053217444fe825a82f733c40b58ce682f3002c156800b1a96353425d81f5002d027e0048b3f00c218cc0058021013e14940dd850b04f60a4c8ca8b7702f2040467380b119d505e659f8061001600346a58cc70026005c63591f114aa0c32040c443001218cc00581790276020408d8ce91aa6019413d82070aea08dc00b417988860024319813b0102046c13d800d001605d46b081010a4e33b4673915919d5040625d82570e1204040a9801682eb15d4661403180620f0c15d82490ab9027e59f850b232a008422c8293240e149403083c3071e05e41be82ff0b8a152404f408180620f0c15d8575010105b601083ee82bf18cc004413b801210fc56b82a51452026c0af83588117149477240838fde022c25d90aa8073020c7704009801200e47d8412b87fe15844ee8024815b1a94056848a81130bd409d931f04a500e600485a91e490026004812b02ea00e4044800d1ada38a41d0857502f639840b68e6905f617f4732417b9cbe38a429885270a4644948c986d91cca10f425b91891c2a4614733417582ea00e4095800902f6273400b8045074205b482d905302fb0bec2fe417b82ea04ac044800d001203240bd80ab1b8d05ee6e683f706d217f20bac00902ea10441e6812b0112005c0bd831b05022a3c1db83eb0a3a0e7c82f84a7061e418420d905f01624a7c352906482f700241e6813482eb04ac044800d1b9615d4828416da3b2128c76c840d028e4a0c0a8c543027b18f42764135882210ea095c12b058504c601a861507ce0fa421983fa825702240068021249616a46ca4113897212dc77d411183be12b2057c3eb0d0202ba071c1b10e7d034677b83d51df502b65158571253d00e601c8089001633dc66786ad001215d469280ad008a349a05ec53505f6070a056c4110a622f3c07f811119c634bc696852d099e07dc1168d30811b0bec29981c2811347ac00440398322110c005800d0012005c01c8cb70112093c684408987ee15848838cfc80cf03ec0a4403999ba078c65b403388222a42004c009007200cc7d5833f1f9100ce019803900223ebc0048fb901123eb42978e3f0056005c2a7830b01a231ac63d8721236604f41c383bf00ce07dc496930103550226004803900663ee471f80611f6a0e4478e4033867e0224008803900123f8c2ba803281130234044802a811b0cfc01c80091b62172c68c4039807202b202ac517079500e602a8039001202347348e5f002205ac730408d8aea35b4006823d1cc900e602a801120ba111c0468055007215d4015816b1a4900e602a808d002202f482e802b0d5a00e482840bd8022018405e8dc9021a418205ec12b05760f0c01084a9000e4c64159408d80aa00248384089878602241234055849e015400485a91c7501560048055067e0a5486340558012015419f80610aea38340df910280ab0cfc02a808d0113116c15d848507fa0222046c0550aea0a2202ac061023609ec1038bb905ea044a004c05500123eac0468fad00220b5c7d7408d811a342c2ba85cb1b41015602a80ad8012411202ac0091cc6))) (q (q (ReplayFast.packedGroup 6 0x3f32018c00324960134221401d8032000c004803100963f8402980031fc600240308fcb002e443c00e82fb00860b9419a81f7081206ac07c81c480a701841188fca8097012c004800300a61494761405380060064030804b1faa005c298805307921a8a029c0ef00060064030804b1faa00240188d17167e008422c8ff10a160a4c0bf919518d647c46d78b77061a0e6c52a404d88ee3442025c0090032018400180c7009601342928eb702d63b12026c5250899012e030845904f6040200cc0090006006472280151c8200c40258e4300060a84713404b8aea0ae4221401d8a4a3ae200cc003001200740188018803b00547df40198006006400b813b023603f413d804d076a0ecc6548be300fe0f041bb804b003a014c99a8ff480a7054c16782e305f60ef488783891fad0136254804b82c2007675f8eb90ce23ada00cc0030aea006467985cb1b150066004811b05260a7c09d80fd0aea000c02683b50766102421691f10d5e007406380070ae60f7c042867d00323afc2258eb88033012c7fa83c908a2006200ec27b00390136254811b04f604ec001801c809712ec0a98da70592343a00ec1611d75000e004801d08ba012c004801d000613c2023ce83018239fa001c009003a000c067924b008d012e004801d00961254001805300de01f474880b10a46159c66b404b81060204025804d0006007402b80171c46387c70c84611c49020e0268003003a004402b8e168103000c025804d001214947118e1901623872026c04b001200742788009003a000c077804b009a01f40678371022901f606780111cfe0fbc006800b1ade33442518ed9000e0544308404d80220cca025c0030012007400880a3017e011e27f85270a7644948b5802d1ad202746bb402d801a00b2001c009003a1174001402d83be066404c4003805a000c004801d009613c40378047009901be06780f2809b125402691eb0016350a025c009003a033c02581a50195012e004801d005a000c03380cf00de44f4035830906e60dd4109804a80df002400e8003005a019c037827705260a7c24a8241041e128c30883db068e29340a78605006a0ffc121406f80120074016800300ce24cc4cb829f06120c8c8b2405b80221eac2d58278809b00445db851d04f21a9c2c7402d8012007422e800300b6005c004801d005a01bc24a80cf009901be06a8047040e0fb4102879f0dea44943d984f923123bd202dc009003a00b400180a300b6125478b8ea905f617f4787405b869607e400880bf0152177a026c0ab1ded00b6004801d08ba00b201fc0cf015500b600e8009008e00b400e800909e2000c0168017007e03bc00e8009009a002c067823b0022016c0038ed90a8604f410c405b8156351a026c0cf07de30e4864403f882e081c5a58204805b000c004801d008e033c00880a3007e00b405f8d991f0a00341f7402d819e004405f804d001a002c0168cc4809b0fbc88081071c0900fe20b8207040a1e7c37a912525c246247c482f31f15000e004801d08ba002400e84950022000c7768ee703c200fc77080b11dde005c008853505f6070c775403f892a004477380cf007d000e004801d019e04dc00e80030022427201fc05b07dd000e02683cd0012007401f8003002201bc85380170a6a0bec975871d0e3e1ed43b1883d012501be004801d03c210c42fe874323660b8c8c4893303ee099461e8192809b002400e803f000600440268017211205f4840404d892a033c008805b009a0fbc7ad404d892a013402dc0cf001a027c008812b00f90136067801107de429c17d85d3012e14746fd803501e9000e02980170102033c00880030c5603cc005804c8007033c1f7850f034215643b28dfb000609ec4cb913d04ca0b8c2f080e303a9000e0eb853f0dea000c3dc81530b3e016c25481cd0f5601bc28e8095062a455c09f91f28103014c008907e80a7033c0a4403f80a600740088009010200fc041808b04e23ba407090aa8117004485880e11ddd00fe02983cd003a00240408083002e033c008803f026e42aa01fc153007e14d41c4403f819e004401f4083803a0204004862b00a60f3427840818012007402980810022022a040c3cd002e033c9038153010604dc00890ab01ba0202041c3cd002e054c06792070c5603740408011025d020620a820707120a0c5e5405380a6002400e8011010214947704081803a004405f80571dd204346c04057892a0022029c009003a033c008805700a6020484389d3054e0d3425180d70c210206004801d019e02040068137002202fc6f040818102033c00881371ec1014e004801d00ae00440299083211218ac0ae834b002e054c17d809a80a718ac0ae80cf00220d2c068800d00a6054c07682fb0106026e103869b141228bc04d91ec81db004405f8de281a300440408f5d017e081c2eb8d908103033c008850f07de1d9404081df0b260274856408180220204041c0bf1bb90206287876525f2429a02bc0cf00ae04dc00880a3210d015e008862b0146420c2ef81e12101014e9258d90807f04dc858403985f6014a00ec039088603b400e8e85001218cc01c844301da007401f800900ae05e408580170a464544859808100663c1a040d15d22a2020202bc03f003a00240858eff0106437200ec03f00120074319800900ae05e4004810b01a2) (ReplayFast.packedGroup 6 0x10c427791b3008d01be01b80c7225e005c15084cb02523342033c017054242fa01bc0130aa200dc033806f1fb63f3c75e830102d63f02037c067006e443c00b80ef182a3f6c7e78fef05f6149c420812d0d62176c38d84930922073a033c0371fe5019604e8f64806f004c0338037230e0f34032819b00fa0d9c009803700de01dc2098eb480fb004c7ef8fe3093a08cc1af8da707d6029203bc01504660d7c1f588e91d8202946bd406f802600dc7e488e91d89019e032819b00de019c1b383e31f95019e03785270f6e004c01080671fbe1a04403929480cf14bc033406f80263f5c010912f1b62443c139406780d6005a032c0130aa2004c00b910f075a019c03582fb00c901ae293921f2299019e7f182a11fad019618981c31fa5017e008808680b7019412f4059820a037a01fc011063900f600880be8063004413c402f8022056a00fc0191f39007601e80088037007c004401980360022009c0190026391400e80111c8200540048e3d00ba00bc72480b11c9e03ec056851d05d61acc263838500be18ec112853905be35ac171898c803b006472884312366007400c8e430032004c72280c91c4e106404e401d8a2244a400c80131c8a004472084a325063b64254851d075207ec8a640138032002471e801d00ba00bc0098e41002a148c8c9836b05d612a43f78e26803b00647268e51003a38fc17b801904ae2f5c335401d80260074004824b06cd007600c8e4d003239442978e490032007472840138012006471e803100ba004c71f802f0862148c390877d2326389c29880210772123c04440138032031c0098e4b001200641f28e3c802700c400c80091c7a0174017836b0026389a018c0191ca2002471e80311c96149c89289cb1c4d00c600c8e4d1ca201847218e49003214bc00ec5dd05f6389a00cc019003a00247ce8073003200747f1801d003200240188f9c803b00fc004801d1f3201647cd80611f46081c21885752366367c3608fa080b300fc00483cd003a0b5c7cc404b85f6012a01fc01d00b215bc01f8fab00ba3eec78f82010a620bd41ae85ad237a4c6c160405980b200fc02e805b1fa215bc7d6847d002d016e01f805900ba080400480170ade3eb49798fd506ba0a74201405985ba00fa029ca8f229a324c20483eb091e184a009c0210d4a14c414b81eb17ce0b8c29b81030812109c21b87f700261ed4075871d150d00fe7f5803f02d600fc00e8fc51f923f0429785dd05f63c7a01fc03f1fae080405a85da807f00fc2ba806100a63fdc7f9808f1b61014e21891b300a601847f6837f13962052029c431236608043608da8807f00fc03540438fda0dfa01fc03f029a3fdc1048042807f00740338061029a3f2200ec01d0032002401f80731f3900fe0048f9f007e104400e805d087500fe00e805d1f99007600e8019001200fc7ce814d1fc500fe00e8019001200fc0298fa91f4a3e6c17b84110a5e11141eb4053829a3f5c2088404807f0074004803f00a624d46cf40539f520bdc21891b305dd00fe49a801d086246cc0a68db103023fca018c201006100761d08009003a00fc0298fb909ea3eb2029c431235246cc0298f9b004207f2029c431236646a4291915108221ac454187f71f5249040fe401d8032002400e8f9c807f0f341b3401d8ade3eba00cc011001200647cc8475003a00fc7e380531f56128c5338f1f15f600e2029c011003200247cc801d007e3f1c10080590436014a02cc0110032007478f847500123e6401f8fc701c200e402e82eb044e12a419e82d4807f004402e80d2803b00640088fc91f8a00247cc8475040200747e38fc1007e3eac05b82f724ee00e43b180cd016620ec28e8a68807f004400c8009007e3e6200cc05b07ee005402d801901f6015c291915d09463b6494183dd0952460c1cf405780ae07c42e683f9065d015e24d839d065d006602b800900323e847d48fa500b244242ee406b80120d9a02dc0150022002402b805b00d60bac254802109b6131c056851d070a2edc00b805f1f363adc0a982d080d701147cd8067829a3f5a02dc04505d9015e004804500220d9a029c01500223f0c0048f9900ba3eec20a821f08ea0c9c151803902de280478f401d8192004412c801c807f033c01f404d8a8e02b2025c15323c9010e1e88f2e807f0804239801d886205a47d5401984020d0c2398ffc80130074004815f003100260018009002200fc00a8fc31db2149423a8039002214741038f1f02a6010c1c48fc90a8e3eea01fc009092a033c23a8003007e00e475e8e9b00963adc0338ec51d820bec21c85dd00ee35ea025c475015600e201fc00908ba033c0088003007e3f0478f8153009605247e48fc505f61a0488491e4809700447e38fbb016200447dd8f1f02a63f2417d853523d23f1201fc009019e000c01f804b02923f32025c4950a4e44940258ffd1e5a0f247f88ff9070e01342ee404b8a46457412b8709019e012c792403f807e0022026c1f70a3a016a025c6d12416102413d826300d606e4260830880733ae40088eb48033006400ec0031c8d006600c801c8063176c17d8f22803b000c7ec40198032000c7f440198012000c00c85251d75006600e8019000600c4218870d000600240dd827b058e3c92018cf1f00723f2200cc01d0032002401080f300063efc0188017179e)) (q (ReplayFast.packedGroup 6 0x7c0088f98800b1204002405d804202ac72d405b808a407a02cc0011ffd00de0089017006e0e0480f40578dce407a01bc3f7139a40fc81b8dbf006e3cfa02ac1e1097900a6135860a800f03342a3802902122bc41ed810f093605940034053804e0022027cec91d62013c76580611da615d46be810d0962384a027c2951d9101262a38011091a042428384ed0b76138a011c0c5024e008c26d83af0a860122023c69d2029010e1ff8035072900fe0108056806f0bec21c402b8a4e0bec29a838b025900a62a383ae8047078c1d78a6709b6108495b4007a53e166c2364005898e0e14215863b01c9000600080bb000a3b6428e84a3250612a4008819b000e0d9c288914d22520fac1cf83b707523efa003c001000a0fdc00b8ed90a3a128c06484310e421df40444005800202ec02e8013000a005c0038021225e008c15080728047017405d8431236600840098fad1f9e369418984390d820dfc17181f71fa2098c31883c3038d001e00080bb00ba001400b803f0542017405d801305ea00848978da508723f3a002c001017600147de80210002017405d8fbb1f8202c47e3800700520aa2003c013225e010a002c023075a000405d80070336001403980bb002a01742919193005600dc25b87ef002d00de6d780251fe100ae02e80298056005a012c4312366493c17185270f6e0fc48a68711100d001e01183ad0002017400b800700ba02ec06d825722be303c7ea8daf1fe214c417a898c800f000405d8015004600842218511033a06c40128007005200dc0158072806f01740cd8429080500ae29880528053049c8fe802900f6185a012c1171b520bd421c4023800202ec009400180560324012912f004600ac251933d00021844325839f076e005c254851d049600440cd803706ce144489483a91f9201ac7e040378056128c0008023267a192c1cf8611076e005c254851d0022149c01b91250222027486340258056128c011933d0c22000401280470b2204742a640478056008c25186110952032400883b70a2244a41d481291cdd009600083990055000601584a30046184499e859101920f6c4e6811f0002036402783308003008c015819b049600441e6836707b6128c99e80c9023e0364198805f0001008e01580c9004a44bc01580250dce008c10c84a300220e4c02c84d509923b64325854d03160e7a011c02500561b9c02d802b0946009437380c9225e00442448ed90952134c325854d073e15b41db80e70046146c0f7830b00d21fb44ea84fc806f146c02340258056009401b85c70b7e153476c4037806e009401580130946032402a80e70002052c03184891db213542a64063872601660088ed90a26086201bc0250056004c2518059078e0e7c1f58ed9028e147412b915f229a107c01b40598056009410c80110732016425180c9098e134c76c855304de0e7c2b684a101ce0504554802300c5016e10c801100b3051c2898ed8804b00ac00984a300220f6c02d806700ca0fe41cf8219004a0edc25485610a360162032c3db0946032402a814501d2047c1c18aa9006a0ffc68d40558946004402a821900ca0e7a033c3db0946032453381f11db20d1c2e6924b078a047a02dc02b0026128c064801100be07c410c85750a2244a4033805980b60162033c4a907b6128c06483a907560edc204839f0ac20872032c52b1db1017e1e383f9073d013e1d38356808f425c1398dd8806f435482d83791df900ae01b802b008e0084033402b80ca011c01b802b09de10c43be8e8521be41749468c47050a491a015c0370056011c032804e80b710c48d984ef00bd013e277805b0aa210c48d984ef009e017e02f80991ae1013e01a81e311d2013a02dc55100b501960238037018e0194033d28d249601bc7454065818e4a340f084ef086246cc749809d1c61013e70a8e25060e3882023c037008e0194218877d21ea41a402790f080cb13bc2fe805f0c060eb41b4405f9d260bdc7314047805600dc02390d7006e00ac02390bf006e00ac02380c721ea425c35884111d1644bc7bd81671bf5011e02381e1018e10c427791b321be436c742806501860d4a023c1e1018e10c427791b300be06cc0da806700ca46242fe837f03fe011a032c065218d011e0f08047013a1ac417487ad08160fc410b8e8f170a474c1fa40479d2644bc70180471f05019e84d907f213e39bc061832880bf14ec212916b0bfa09ec12e807880b739d472e83071cf101668238e71214e09648524047801a03da015c037005615d42a880b9000100ae02380370056016c02f85e500b1016e85a812320bd01660f0809d002d00ae02380370056016422b8067062e005c83990fd13ce432202cd0691d16053487a402b8a7645ac01581e119620ab437d4047808e00dc02c817100b60f0c03b863106fe436203bc2fd1d09016e0bb805b09310166023803700b20f0c21891b300ee18c403e8157002e463c15084ac80fb3df415090c080ef031c11d4059808e016400b406784ae46445c6801709520a840f990cc80b3148c150805925bd0006033806f15da00046b9406f81420bf2033c53b22d607842778cb10231011e02390d7008e031c897803700ce001c03b81e109de0dfc744406782ee13bc24f800b19a5011e063912f006e01bc1e1804700cd01de1e18b3f04a20ec2023c01718d6) (q (ReplayFast.packedGroup 6 0x14001800d1b76005c1d6853100f9002e005800f8c06000c2ba8dba8017407c00285230006159c14d8d22800b00148128003801e002c80f800305ae0022007c0052045002e2ba85511cb6000c004806103c2149c892869d0c0636f2001c3a10006002c0f0800f0fd2396c18282e3030a149c892852322a2078c80f8411002e00140f0809d00ce02c43fb902a801f0e84001808f1b71002e00283a10006078429185270e16464c89287b7239e004480f918903a60b8c819800f02da03c4005800d04f616cc6db8d7d04da2a0c4dd843d00da1634205849109264a3a007c0110742000c0028527224a078480f81d305c61edc8e78523232605b4078800b002e003c68f843d19c1003e002803b0a4645441d6800f1cb6104403887f71d99004681980110026180c2ba8d7c802710c43a185232326078454189bb0972102423f85610a3a0f841f585790c4e182c6dc4011800a0e840018575011e36da001c0130006407c0048011088600346d9803503c623a476340138006407c2ba80888023001480190250b423cda001c003000a0e5c8014003872e180c0048db31e6214c41d691a3000500260028001003240cc002800100260064004808503be14ec182916b05c600a4305801500b100260008005003200448098013079a0eb40018017001216847ff4009800a00648078531049600ac9558a8f0db2019c80a840909520c940044011800a000400c80111a3a111c009c00500c9004600080050022006480f4011800a00647cc80051e66154472d900f2066110c0068db507fe404c5f0843103c200448d980690262011a004c0130002006c29391250f66002405890128013019c0048f3280370014000801900363ffc7cc83ad08e236d200dc00500321544000801b003a3e9c1a4807a803b001400c901f096e01d200dc0010aa2001400d80072056407c058902480370eb40028019003e005c6db840700cd005613292d48027000480c401183c20232004ce5b002600cc0609012800f0064002c001000e004400d84430016003400480051cb600546dd8d230086016a003c0110012001400a8007003a019c0268062803b002400380110036110c00680051cb6005402285fd203e0bec01f80351b19001e00d8009000e019c2fe82fb1e71001e0088009000a017480f80070091004600d84430016003400480150022404c6da8d1d008640cc799901f0fb6016400e9019016213c200ec4a30022002400d901320663ccc3ed8059267a14740028e5b0046103476480670d02012a00dc013000b00041ec8009000a36ec7d0800d00aa006c26190068037002400d83cd07b200147d08055010e005a00dc00900ad001600483d9003600740108067016200147d340218012367c0b19032803b0f64004801b1b3e07948198015203e013c195835e8037002481980150036407c02780af06bd006e00483d900aa40cc1e68017003602f4033401b801202c41ec8005004a3702002c015004200140994009811600b400e80150012006c0928027007200b400890471b8a4104017904d02423d12017c01b014e005200dc01b005b11ac14f8015092a117403f8053001230ec10a8031005e0244122802d2472182452686ab0b2a494a018c015001211ac24a829302f20eb4020862f00e6053c251806a805b171c2df854d0061005601680010022005480890971f7e022c0478dd8805b004400a9097002200540169049007205540009014805b004400a802d010200dc028803d206602ec8574051802a017a01ec527224a14ec8b580110b420784014869d00f100de040800100be0c1c01b402d8022005482281550071005600a8009002a00b401e845d0aa213c201ec01d002900b600a801d002a0eb422e805100de03740dd858f18a6061c3bc9164802b000400a901f070200b200ac02d00021b9c00a8e5b0a4e449434e8055007a016a016c0150126025429391250a7645ac000809700ee00b46de803d0105025e2d08f3c812b000481a4093802a0074045853b0a4e45ac892802d1bf9023e006816c80ef000480440038006396a017c02f00ed01ce03991ee81170eb40044085800236d201cc24b0072007404280111f7d021601c8011010a0bd417b8f630006114c00b4085880200e60008039010a02242a880128113015404386031b19021e28f9032810b15d401cc039000200447cc80010072004481982d32025020e1d6806380b6396a01cc03900c6020c2f480392066407c022801704ae457c293912505ea064476d81d5094a094c5fb8bf304460cec105827d04d1020e161801480c708a42e4404fa03e114c03340398002092c027801d002211d401c903300c61f6c74e404f809e00442d48ea0809f0004027405f88ea000402f408180220162017c0110a2600ba03fc75702e501f68d18e5a80f70eb46e04021804202b2024c02100910136010804c80f3008423c407780421b72039c02101b101be010920680d700840734067804201a4008901b00d6407c0338e5b206644bc7a18dc31f520b2c006900d07de40e2034cfa900d6407c034901b00ce396c81683ad0692370a034c0690c06370a034c3ad00d101ae2ba8dc3088600347d440699e86008472d8011205a0a8480f924b00c240ec02a85de80cf01141e68f352345019600c8f9880733ac400e803880c73b4400e8ee680bf) (ReplayFast.packedGroup 0 0x400380030002001c7cf40038886003c80f800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32864 : (runProg 6 (evenMask 217) (s32864,get4 s32864 0) p32864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h34 h50 h51 h52 h53 h57 h66 h67 h74 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s32864 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,Z7580,(R u1 Z7 1)⟩,⟨(R u21 Z1160 21),Z5227,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1959,(R Z6366 u82 82),Z1959,Z1959⟩,⟨Z2833,(R (R Z7025 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z336,Z4247,(R Z7771 u118 118),Z336⟩,⟨Z1369,Z5442,Z1369,Z1369⟩,⟨Z2110,Z6628,Z2110,Z2110⟩,⟨Z3163,Z7150,Z3163,Z3163⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4773,(R Z7845 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨Z1505,Z5812,Z1505,Z1505⟩,⟨(R u48 Z2259 48),(R (R Z6788 u77 77) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3397,(R Z7378 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5004,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6140,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6923,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3566,(R (R (R Z7477 u52 52) u77 77) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z184,Z3852,Z7611,Z184⟩,⟨Z1201,Z5257,Z1201,Z1201⟩,⟨Z2004,(R Z6396 u82 82),Z2004,Z2004⟩,⟨Z2958,(R Z7065 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z365,Z4535,(R Z7787 u118 118),Z365⟩,⟨Z1398,Z5480,Z1398,Z1398⟩,⟨(R u74 Z2169 74),(R (R Z6680 u118 118) u122 122),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3235,(R Z7298 u77 77),Z3235,Z3235⟩⟩,⟨⟨(R Z588 u10 10),Z4809,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1547 96),Z5865,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R (R Z6812 u52 52) u116 116),Z2302,Z2302⟩,⟨Z3449,(R (R Z7403 u77 77) u82 82),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5068,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z6265,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6948 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3647,(R (R Z7496 u82 82) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z262,Z3873,Z7697,Z262⟩,⟨(R u96 Z1241 96),Z5298,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z6446,Z2025,Z2025⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7086 u82 82),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z404,Z4715,(R (R Z7804 u52 52) u116 116),Z404⟩,⟨(R u32 Z1419 32),Z5537,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,Z6724,Z2212,Z2212⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7317 u82 82) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z692 u10 10),Z4908,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1580 32),Z6029,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,Z6856,Z2332,Z2332⟩,⟨Z3495,(R Z7421 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z1023,Z5116,Z1023,Z1023⟩,⟨(R u98 Z1846 98),(R (R Z6294 u77 77) u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2475 112),Z6969,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3680,(R (R Z7534 u82 82) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3995,Z7714,(R Z298 u66 66)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5422,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z6576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,Z7121,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z501 74),Z4749,(R Z7823 u118 118),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),Z5707,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z6766,Z2234,Z2234⟩,⟨Z3333,Z7362,Z3333,Z3333⟩⟩,⟨⟨Z742,Z4933,Z742,Z742⟩,⟨(R u32 Z1631 32),(R Z6081 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),(R (R Z6872 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3521,(R Z7459 u77 77),Z3521,Z3521⟩⟩,⟨⟨(R u21 Z1102 21),Z5192,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6330 u77 77) u118 118),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2754,Z7007,Z2754,Z2754⟩,⟨Z3724,(R Z7550 u82 82),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,Z7584,(R u1 Z36 1)⟩,⟨Z1167,Z5234,Z1167,Z1167⟩,⟨Z1977,(R Z6372 u82 82),Z1977,Z1977⟩,⟨(R Z2838 u115 115),(R Z7029 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z346,Z4339,Z7775,Z346⟩,⟨Z1376,Z5456,Z1376,Z1376⟩,⟨(R (R Z2133 u97 97) u121 121),Z6640,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3181,Z7154,Z3181,Z3181⟩⟩,⟨⟨Z544,Z4779,Z544,Z544⟩,⟨(R (R Z1516 u77 77) u85 85),Z5826,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2273 112),(R Z6792 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3427,(R (R (R Z7383 u52 52) u116 116) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5011,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6154,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),Z6930,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3589,(R (R Z7481 u77 77) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3859,(R Z7615 u122 122),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5264,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z6414,Z2010,Z2010⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7071 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4583,(R Z7791 u122 122),Z377⟩,⟨Z1402,Z5487,Z1402,Z1402⟩,⟨Z2189,(R Z6692 u122 122),Z2189,Z2189⟩,⟨Z3255,(R Z7303 u77 77),Z3255,Z3255⟩⟩,⟨⟨(R u74 Z594 74),Z4817,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1557 96),Z5872,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,(R (R Z6833 u52 52) u116 116),Z2308,Z2308⟩,⟨Z3455,(R (R Z7407 u77 77) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5072,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6273 u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2459 48),(R (R (R Z6953 u52 52) u82 82) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3654,(R Z7500 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3878,Z7701,(R Z272 u5 5)⟩,⟨(R u96 Z1247 96),Z5306,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,Z6505,Z2029,Z2029⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7090 u82 82) u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4733,(R Z7808 u118 118),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1430 32),Z5583,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z6730,Z2219,Z2219⟩,⟨Z3318,Z7323,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z714 74),Z4913,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1600 96),(R Z6042 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),(R Z6860 u122 122),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3501,(R Z7437 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R Z1040 u116 116),Z5140,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1859 98),(R Z6307 u77 77),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2479 112),Z6985,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3688,(R Z7538 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z309,Z4039,(R (R (R Z7718 u52 52) u116 116) u118 118),Z309⟩,⟨Z1314,Z5430,Z1314,Z1314⟩,⟨(R u112 Z2067 112),Z6588,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7127,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4757,(R Z7827 u122 122),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u21 Z1475 21),Z5743,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2238,Z6772,Z2238,Z2238⟩,⟨Z3339,Z7366,Z3339,Z3339⟩⟩,⟨⟨Z748,Z4955,Z748,Z748⟩,⟨(R u32 Z1638 32),Z6105,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R Z6886 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3533,(R (R Z7465 u77 77) u122 122),Z3533,Z3533⟩⟩,⟨⟨Z1121,Z5209,Z1121,Z1121⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6338 u77 77) u122 122),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2787,(R Z7011 u118 118),Z2787,Z2787⟩,⟨Z3756,(R (R (R Z7555 u52 52) u82 82) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3825,(R (R Z7599 u52 52) u116 116),Z141⟩,⟨Z1191,Z5247,Z1191,Z1191⟩,⟨Z1990,(R (R (R Z6380 u52 52) u82 82) u116 116),Z1990,Z1990⟩,⟨Z2864,(R Z7054 u82 82),Z2864,Z2864⟩⟩,⟨⟨(R Z351 u67 67),Z4355,(R Z7779 u122 122),(R Z351 u67 67)⟩,⟨Z1385,Z5462,Z1385,Z1385⟩,⟨Z2139,Z6652,Z2139,Z2139⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R Z7161 u52 52) u116 116),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z557,Z4800,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5848,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6800 u52 52) u82 82) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3434,(R (R Z7389 u118 118) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z900,Z5058,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6168,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2428 112),(R Z6937 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,(R (R Z7486 u77 77) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3863,(R (R Z7619 u52 52) u116 116),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),Z5277,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R (R Z6425 u52 52) u116 116),Z2016,Z2016⟩,⟨Z3009,(R (R (R Z7076 u52 52) u77 77) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z383,Z4631,Z7796,Z383⟩,⟨Z1407,Z5497,Z1407,Z1407⟩,⟨Z2198,(R Z6708 u122 122),Z2198,Z2198⟩,⟨Z3261,(R Z7307 u82 82),Z3261,Z3261⟩⟩,⟨⟨Z622,Z4858,Z622,Z622⟩,⟨(R u96 Z1561 96),(R Z5942 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6838,Z2313,Z2313⟩,⟨Z3462,(R Z7412 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z989,Z5093,Z989,Z989⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6281 u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2464 48),(R Z6958 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3663,(R (R (R Z7516 u52 52) u82 82) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z281,Z3882,(R (R Z7706 u52 52) u116 116),Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5312,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R Z6516 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3077 u52 52),(R Z7094 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 Z486 74),Z4737,Z7814,(R u74 Z486 74)⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z6740,Z2226,Z2226⟩,⟨Z3322,(R Z7327 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z724,Z4919,Z724,Z724⟩,⟨(R u96 Z1604 96),(R Z6048 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u77 77),(R Z6864 u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3508,(R Z7442 u77 77),Z3508,Z3508⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5145,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1892 u53 53),(R Z6315 u77 77),(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u112 Z2483 112),Z6990,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3704,(R Z7542 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4123,(R (R Z7722 u52 52) u116 116),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1330 u10 10),Z5434,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),Z6604,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3141,(R Z7140 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z518,Z4761,(R (R (R (R Z7834 u52 52) u116 116) u118 118) u122 122),Z518⟩,⟨(R u21 Z1481 21),Z5749,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2242,Z6778,Z2242,Z2242⟩,⟨Z3378,Z7370,Z3378,Z3378⟩⟩,⟨⟨(R Z772 u77 77),Z4965,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1643 96),(R Z6113 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3543,(R (R Z7469 u77 77) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5215,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1934,(R Z6348 u77 77),Z1934,Z1934⟩,⟨Z2807,(R Z7017 u118 118),Z2807,Z2807⟩,⟨Z3761,(R (R Z7559 u82 82) u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3830,Z7603,Z159⟩,⟨(R Z1196 u85 85),Z5253,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1998,(R Z6385 u82 82),Z1998,Z1998⟩,⟨(R (R Z2887 u116 116) u118 118),Z7060,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z356,Z4379,(R (R Z7783 u52 52) u116 116),Z356⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z6668 u52 52) u116 116),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3211,Z7172,Z3211,Z3211⟩⟩,⟨⟨(R Z563 u67 67),Z4805,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),Z5856,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z6805 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3443,Z7397,Z3443,Z3443⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5063,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6257,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2432 112),(R Z6942 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,(R Z7492 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3869,(R Z7626 u118 118),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1232 96),Z5283,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,(R Z6432 u118 118),Z2021,Z2021⟩,⟨Z3031,(R Z7080 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z392,Z4647,(R Z7800 u122 122),Z392⟩,⟨Z1411,Z5505,Z1411,Z1411⟩,⟨Z2204,(R Z6717 u82 82),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7313 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4904,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),(R Z5974 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,(R Z6851 u118 118),Z2319,Z2319⟩,⟨Z3467,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z1010,Z5101,Z1010,Z1010⟩,⟨(R (R Z1839 u34 34) u52 52),Z6288,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u48 Z2471 48),(R (R Z6965 u52 52) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3670,(R Z7521 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z289,Z3886,Z7710,Z289⟩,⟨Z1292,Z5414,Z1292,Z1292⟩,⟨(R u48 Z2045 48),Z6569,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3101 u122 122),Z7100,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u74 Z492 74),Z4743,(R (R Z7819 u52 52) u116 116),(R u74 Z492 74)⟩,⟨(R u96 Z1451 96),Z5679,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,(R Z6745 u122 122),Z2230,Z2230⟩,⟨Z3326,Z7346,Z3326,Z3326⟩⟩,⟨⟨Z738,Z4923,Z738,Z738⟩,⟨(R u96 Z1608 96),(R (R Z6077 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6868,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3514,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3514,Z3514⟩⟩,⟨⟨(R u21 Z1096 21),Z5184,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1899,(R Z6321 u77 77),Z1899,Z1899⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7003 u52 52) u116 116),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3710,(R (R (R Z7546 u52 52) u82 82) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z329,Z4195,Z7729,Z329⟩,⟨(R (R Z1355 u82 82) u122 122),Z5438,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨(R Z2105 u9 9),Z6613,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z3155 u117 117),Z7144,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4768,(R (R Z7838 u52 52) u116 116),(R (R Z533 u3 3) u9 9)⟩,⟨Z1485,Z5798,Z1485,Z1485⟩,⟨(R u48 Z2249 48),(R Z6784 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3388,(R Z7374 u122 122),Z3388,Z3388⟩⟩,⟨⟨Z777,Z4973,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6125,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),(R Z6917 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3559,(R Z7473 u77 77),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1149 21),Z5219,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u98 Z1951 98),(R Z6352 u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7021,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3765,(R (R Z7564 u82 82) u122 122),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3774,Z7581,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u21 Z1161 21),Z5229,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u98 Z1963 98),(R Z6368 u82 82),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7026 u52 52) u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z340,Z4315,Z7772,Z340⟩,⟨Z1373,Z5453,Z1373,Z1373⟩,⟨Z2113,(R (R Z6630 u52 52) u116 116),Z2113,Z2113⟩,⟨Z3165,Z7151,Z3165,Z3165⟩⟩,⟨⟨Z539,Z4775,(R Z7850 u122 122),Z539⟩,⟨(R (R Z1513 u77 77) u85 85),Z5813,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2260 48),(R Z6789 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3399,Z7379,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5007,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6142,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6925,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3568,(R (R (R Z7478 u52 52) u77 77) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z185,Z3854,(R (R Z7612 u52 52) u116 116),Z185⟩,⟨(R u32 Z1203 32),Z5260,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,(R Z6398 u82 82),Z2006,Z2006⟩,⟨Z2959,Z7066,Z2959,Z2959⟩⟩,⟨⟨Z366,Z4539,(R (R Z7788 u118 118) u122 122),Z366⟩,⟨Z1399,Z5483,Z1399,Z1399⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z6684 u118 118),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3236,(R Z7300 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z590,Z4810,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5869,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,(R Z6813 u118 118),Z2304,Z2304⟩,⟨Z3451,(R (R Z7404 u77 77) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5069,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6268,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z6950 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3649,(R Z7497 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z263,Z3874,Z7698,Z263⟩,⟨(R u96 Z1242 96),Z5303,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,Z6497,Z2026,Z2026⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7087 u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z405,Z4719,(R (R (R Z7805 u52 52) u116 116) u122 122),Z405⟩,⟨(R u32 Z1420 32),Z5540,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,(R (R Z6725 u52 52) u116 116),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7318 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4910,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1581 32),Z6037,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R (R Z6857 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3496,(R Z7422 u77 77),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5122,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u98 Z1848 98),(R (R Z6296 u77 77) u82 82),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2476 112),Z6970,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3682,(R Z7535 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3999,(R Z7715 u122 122),(R Z299 u66 66)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5423,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R (R Z6580 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,(R (R Z7122 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z504 74),Z4751,(R (R Z7824 u118 118) u122 122),(R u74 Z504 74)⟩,⟨Z1466,Z5738,Z1466,Z1466⟩,⟨Z2235,Z6768,Z2235,Z2235⟩,⟨Z3334,Z7363,Z3334,Z3334⟩⟩,⟨⟨Z743,Z4935,Z743,Z743⟩,⟨(R u32 Z1634 32),(R Z6084 u118 118),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2363 48),(R Z6878 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3522,(R Z7460 u77 77),Z3522,Z3522⟩⟩,⟨⟨(R u21 Z1104 21),Z5193,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1919 u97 97),(R (R Z6332 u77 77) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7008,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3733,(R Z7551 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,Z7586,(R u1 Z38 1)⟩,⟨Z1173,Z5236,Z1173,Z1173⟩,⟨Z1978,(R Z6374 u82 82),Z1978,Z1978⟩,⟨(R (R Z2839 u115 115) u117 117),Z7032,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4343,(R (R Z7776 u52 52) u116 116),(R Z347 u67 67)⟩,⟨Z1378,Z5459,Z1378,Z1378⟩,⟨(R (R Z2134 u97 97) u121 121),Z6646,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3182,(R (R (R Z7158 u52 52) u116 116) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z545,Z4780,Z545,Z545⟩,⟨(R (R Z1517 u77 77) u85 85),Z5827,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u112 Z2274 112),(R Z6795 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3428,(R (R Z7384 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z894,Z5053,Z894,Z894⟩,⟨(R u96 Z1656 96),Z6156,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3591,(R (R Z7482 u77 77) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3860,Z7616,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5265,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z6415,Z2013,Z2013⟩,⟨Z2999,(R Z7073 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z378,Z4607,Z7792,Z378⟩,⟨Z1403,Z5491,Z1403,Z1403⟩,⟨Z2191,Z6696,Z2191,Z2191⟩,⟨Z3258,(R (R Z7304 u77 77) u122 122),Z3258,Z3258⟩⟩,⟨⟨(R u74 Z606 74),Z4848,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1558 96),(R Z5895 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R Z6834 u118 118),Z2310,Z2310⟩,⟨Z3456,(R (R (R Z7408 u77 77) u82 82) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5077,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6274 u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2460 48),(R (R Z6954 u82 82) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3656,(R Z7513 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z275,Z3879,Z7703,Z275⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨Z2030,Z6507,Z2030,Z2030⟩,⟨Z3052,(R Z7091 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),Z4734,(R Z7810 u118 118),(R u65 Z446 65)⟩,⟨(R u32 Z1431 32),Z5597,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,(R Z6733 u77 77),Z2223,Z2223⟩,⟨Z3319,Z7324,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z715 74),Z4915,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1601 96),(R Z6044 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),Z6861,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3503,(R (R (R Z7438 u52 52) u77 77) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5142,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1869 u116 116),(R Z6308 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2480 112),(R (R Z6986 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3699,(R Z7539 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z310,Z4043,(R (R Z7719 u52 52) u116 116),Z310⟩,⟨Z1316,Z5431,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z6596,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7137,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4758,(R Z7830 u122 122),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1476,Z5744,Z1476,Z1476⟩,⟨Z2239,(R Z6774 u118 118),Z2239,Z2239⟩,⟨Z3341,(R Z7367 u122 122),Z3341,Z3341⟩⟩,⟨⟨Z749,Z4959,Z749,Z749⟩,⟨(R u32 Z1639 32),Z6108,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2377 112),(R Z6887 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3536,(R Z7466 u77 77),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5211,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1924,(R (R Z6340 u77 77) u122 122),Z1924,Z1924⟩,⟨Z2795,Z7014,Z2795,Z2795⟩,⟨Z3758,(R (R (R Z7556 u52 52) u82 82) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3826,(R Z7600 u118 118),Z152⟩,⟨Z1192,Z5249,Z1192,Z1192⟩,⟨Z1991,(R (R Z6381 u82 82) u118 118),Z1991,Z1991⟩,⟨(R Z2865 u52 52),Z7055,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4359,Z7780,(R Z352 u67 67)⟩,⟨Z1388,Z5463,Z1388,Z1388⟩,⟨Z2142,(R (R (R Z6656 u52 52) u116 116) u118 118),Z2142,Z2142⟩,⟨(R (R Z3206 u118 118) u122 122),(R (R Z7162 u52 52) u116 116),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R Z559 u67 67),Z4802,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1521 32),Z5849,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R (R Z6801 u82 82) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3436,(R Z7390 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5059,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6237 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2429 112),(R Z6939 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,(R (R Z7487 u77 77) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R (R (R Z7620 u52 52) u116 116) u122 122),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z5278,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,(R (R Z6426 u52 52) u116 116),Z2017,Z2017⟩,⟨Z3018,(R (R Z7077 u77 77) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z385,Z4635,(R (R Z7797 u52 52) u116 116),Z385⟩,⟨Z1408,Z5499,Z1408,Z1408⟩,⟨Z2199,Z6712,Z2199,Z2199⟩,⟨Z3262,(R Z7309 u82 82),Z3262,Z3262⟩⟩,⟨⟨Z628,Z4868,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5953,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,Z6848,Z2314,Z2314⟩,⟨Z3463,(R Z7414 u77 77),Z3463,Z3463⟩⟩,⟨⟨Z990,Z5094,Z990,Z990⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6282 u122 122),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2466 48),Z6960,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3665,(R (R Z7517 u82 82) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z282,Z3883,(R Z7707 u118 118),Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5314,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6520,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3078 u52 52),Z7096,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 Z488 74),Z4738,(R Z7815 u122 122),(R u74 Z488 74)⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z6741,Z2227,Z2227⟩,⟨Z3323,Z7328,Z3323,Z3323⟩⟩,⟨⟨Z735,Z4920,Z735,Z735⟩,⟨(R u96 Z1605 96),Z6050,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6865,Z2348,Z2348⟩,⟨Z3509,(R Z7443 u77 77),Z3509,Z3509⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5146,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1894 u5 5) u53 53),(R Z6317 u77 77),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R u112 Z2484 112),Z6991,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3706,(R (R Z7543 u82 82) u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4131,(R Z7723 u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z5435,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),(R (R Z6605 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3147,Z7141,Z3147,Z3147⟩⟩,⟨⟨Z519,Z4762,(R (R (R Z7835 u52 52) u116 116) u118 118),Z519⟩,⟨Z1482,Z5784,Z1482,Z1482⟩,⟨(R u48 Z2243 48),(R (R Z6779 u77 77) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3384,(R (R Z7371 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z773 u77 77),Z4968,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1644 96),(R Z6114 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R Z6896 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3553,(R Z7470 u77 77),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5216,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z1945 u34 34),(R Z6349 u82 82),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7018,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3762,(R (R Z7560 u82 82) u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3831,Z7604,Z160⟩,⟨(R Z1197 u85 85),Z5254,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1999,(R Z6386 u82 82),Z1999,Z1999⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R Z7062 u52 52) u116 116),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z357,Z4419,(R (R (R Z7784 u52 52) u116 116) u122 122),Z357⟩,⟨Z1395,Z5470,Z1395,Z1395⟩,⟨(R u98 Z2164 98),(R (R Z6670 u52 52) u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3222,(R (R Z7293 u77 77) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z564 u67 67),Z4806,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1534 32),Z5859,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,Z6807,Z2292,Z2292⟩,⟨Z3445,(R (R Z7398 u77 77) u82 82),Z3445,Z3445⟩⟩,⟨⟨Z936,Z5064,Z936,Z936⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6260,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u112 Z2433 112),(R Z6944 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,(R Z7493 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3870,Z7629,Z247⟩,⟨(R u96 Z1235 96),Z5286,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2022,(R Z6437 u122 122),Z2022,Z2022⟩,⟨Z3032,(R Z7081 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z400,Z4695,Z7801,Z400⟩,⟨Z1412,Z5506,Z1412,Z1412⟩,⟨Z2205,Z6720,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7314 u52 52) u82 82) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4905,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2326,Z6852,Z2326,Z2326⟩,⟨Z3488,(R (R Z7418 u77 77) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z1014 u52 52),Z5104,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1843 u52 52),Z6289,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2472 112),(R Z6966 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3672,(R Z7531 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3979,Z7711,(R Z294 u66 66)⟩,⟨(R Z1301 u81 81),Z5417,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2047 48),Z6572,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R Z7101 u52 52) u116 116),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R u74 Z495 74),Z4745,(R (R (R Z7820 u52 52) u116 116) u122 122),(R u74 Z495 74)⟩,⟨(R u96 Z1452 96),Z5692,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z6746,Z2231,Z2231⟩,⟨Z3327,(R (R Z7347 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z739,Z4924,Z739,Z739⟩,⟨(R u32 Z1628 32),(R (R Z6078 u52 52) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6869 u52 52) u116 116) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3515,(R (R Z7456 u77 77) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1099 21),Z5185,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1901,(R Z6324 u77 77),Z1901,Z1901⟩,⟨Z2748,(R Z7004 u118 118),Z2748,Z2748⟩,⟨Z3712,(R (R Z7547 u82 82) u118 118),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z330,Z4211,Z7732,Z330⟩,⟨Z1360,Z5439,Z1360,Z1360⟩,⟨(R (R Z2107 u9 9) u57 57),Z6616,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7145,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4769,(R (R (R Z7840 u52 52) u116 116) u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1486 21),Z5803,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),(R Z6785 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3393,Z7375,Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4974,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z6128,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,(R Z6918 u82 82),Z2401,Z2401⟩,⟨Z3560,(R (R (R (R Z7474 u52 52) u77 77) u116 116) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1151 21),Z5220,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1954,(R Z6357 u82 82),Z1954,Z1954⟩,⟨Z2821,(R (R (R Z7022 u52 52) u116 116) u118 118),Z2821,Z2821⟩,⟨Z3767,(R (R Z7565 u82 82) u122 122),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R (R Z7582 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u21 Z1163 21),Z5231,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u98 Z1968 98),(R Z6369 u82 82),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7027 u118 118),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z341,Z4327,(R Z7773 u122 122),Z341⟩,⟨Z1374,Z5454,Z1374,Z1374⟩,⟨Z2122,(R (R Z6632 u52 52) u116 116),Z2122,Z2122⟩,⟨Z3167,(R (R Z7152 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z541,Z4777,Z7851,Z541⟩,⟨(R Z1514 u85 85),Z5816,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2261 48),(R (R Z6790 u77 77) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3424,(R Z7380 u122 122),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5008,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),(R (R Z6145 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),(R (R Z6926 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3572,(R (R Z7479 u77 77) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z186,Z3855,(R Z7613 u118 118),Z186⟩,⟨(R u32 Z1206 32),Z5262,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,(R Z6400 u82 82),Z2007,Z2007⟩,⟨Z2962,Z7067,Z2962,Z2962⟩⟩,⟨⟨Z372,Z4547,(R Z7789 u118 118),Z372⟩,⟨Z1400,Z5484,Z1400,Z1400⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6686 u118 118),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3248,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3248,Z3248⟩⟩,⟨⟨(R Z591 u10 10),Z4811,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1549 96),Z5870,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,Z6831,Z2305,Z2305⟩,⟨Z3452,(R (R (R (R Z7405 u52 52) u77 77) u82 82) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5070,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1787 u3 3),(R (R Z6270 u52 52) u116 116),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2456 48),(R Z6951 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3651,(R (R Z7498 u82 82) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R (R Z7699 u52 52) u116 116),Z267⟩,⟨(R u96 Z1244 96),Z5304,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,Z6501,Z2027,Z2027⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7088 u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4727,(R (R Z7806 u52 52) u116 116),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1425 32),Z5541,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z6727,Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7319 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z4911,Z695,Z695⟩,⟨(R u32 Z1582 32),Z6040,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R Z6858 u118 118),Z2335,Z2335⟩,⟨Z3498,(R Z7435 u77 77),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5127,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1851,(R Z6300 u77 77),Z1851,Z1851⟩,⟨(R u112 Z2477 112),Z6983,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3684,(R (R Z7536 u82 82) u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z300,Z4015,Z7716,Z300⟩,⟨Z1307,Z5427,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R Z6584 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,(R Z7123 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4753,(R Z7825 u118 118),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 Z1471 21),Z5741,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2236,Z6770,Z2236,Z2236⟩,⟨Z3335,(R (R Z7364 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z744,Z4936,Z744,Z744⟩,⟨(R u32 Z1636 32),Z6088,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z6882 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3524,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u21 Z1105 21),Z5202,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6334 u77 77),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7009,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3735,(R (R (R Z7553 u52 52) u82 82) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3823,Z7587,(R u1 Z41 1)⟩,⟨Z1180,Z5241,Z1180,Z1180⟩,⟨Z1988,(R (R (R Z6377 u52 52) u82 82) u116 116),Z1988,Z1988⟩,⟨Z2840,Z7033,Z2840,Z2840⟩⟩,⟨⟨(R Z348 u67 67),Z4347,(R Z7777 u118 118),(R Z348 u67 67)⟩,⟨Z1380,Z5460,Z1380,Z1380⟩,⟨(R (R Z2135 u97 97) u121 121),Z6648,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3184,(R (R Z7159 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z548,Z4782,Z548,Z548⟩,⟨(R (R Z1518 u77 77) u85 85),Z5833,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2275 112),(R Z6798 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3430,(R (R (R Z7385 u52 52) u116 116) u122 122),Z3430,Z3430⟩⟩,⟨⟨Z895,Z5056,Z895,Z895⟩,⟨(R u96 Z1657 96),(R Z6160 u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),(R Z6933 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,(R Z7484 u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3861,Z7617,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5266,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6416,Z2014,Z2014⟩,⟨Z3005,(R Z7074 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z379,Z4615,Z7793,Z379⟩,⟨Z1404,Z5492,Z1404,Z1404⟩,⟨Z2192,Z6697,Z2192,Z2192⟩,⟨Z3259,(R Z7305 u77 77),Z3259,Z3259⟩⟩,⟨⟨Z616,Z4854,Z616,Z616⟩,⟨(R u96 Z1559 96),(R (R Z5930 u52 52) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z6835,Z2311,Z2311⟩,⟨Z3458,(R (R Z7409 u77 77) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5089,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1796,(R Z6276 u118 118),Z1796,Z1796⟩,⟨(R u48 Z2461 48),(R Z6955 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3658,(R Z7514 u82 82),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z276,Z3880,Z7704,Z276⟩,⟨Z1255,Z5309,Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R (R Z6510 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3056,(R (R Z7092 u82 82) u122 122),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z447 65),Z4735,(R Z7811 u118 118),(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),Z5603,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,(R Z6734 u82 82),Z2224,Z2224⟩,⟨Z3320,Z7325,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z716 74),Z4916,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1602 96),(R Z6045 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u77 77),Z6862,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3505,(R (R Z7439 u77 77) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u21 Z1044 21),Z5143,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1871,(R Z6313 u77 77),Z1871,Z1871⟩,⟨(R u112 Z2481 112),(R Z6987 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3701,(R (R (R Z7540 u52 52) u82 82) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z320,Z4047,(R (R (R Z7720 u52 52) u116 116) u122 122),Z320⟩,⟨Z1325,Z5432,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z6597,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7138,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4759,Z7832,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1477 21),Z5745,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2240,Z6775,Z2240,Z2240⟩,⟨Z3352,Z7368,Z3352,Z3352⟩⟩,⟨⟨Z768,Z4960,Z768,Z768⟩,⟨(R u32 Z1640 32),(R Z6109 u77 77),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2378 112),Z6890,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3540,(R Z7467 u77 77),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5213,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1927,(R Z6344 u77 77),Z1927,Z1927⟩,⟨Z2796,Z7015,Z2796,Z2796⟩,⟨Z3759,(R (R Z7557 u82 82) u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3828,Z7601,Z157⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨Z1993,(R (R Z6383 u82 82) u118 118),Z1993,Z1993⟩,⟨(R Z2866 u52 52),Z7057,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z353,Z4363,Z7781,Z353⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6660 u52 52) u116 116),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z3207 u122 122),(R Z7163 u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z560 u67 67),Z4803,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1522 32),Z5852,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),(R (R Z6803 u82 82) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3437,Z7393,Z3437,Z3437⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5060,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2430 112),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,(R Z7488 u77 77),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,(R Z7623 u118 118),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),Z5281,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2019,(R (R Z6427 u52 52) u116 116),Z2019,Z2019⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7078 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4639,(R Z7798 u118 118),Z386⟩,⟨Z1409,Z5503,Z1409,Z1409⟩,⟨Z2201,Z6713,Z2201,Z2201⟩,⟨Z3264,(R Z7311 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z634,Z4900,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5956,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,Z6849,Z2315,Z2315⟩,⟨Z3464,(R Z7415 u77 77),Z3464,Z3464⟩⟩,⟨⟨Z991,Z5097,Z991,Z991⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6283 u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2467 48),Z6962,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3666,(R Z7518 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z287,Z3884,Z7708,Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5368,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6528,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3099 u116 116) u122 122),Z7098,(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨(R u74 Z489 74),Z4740,(R Z7816 u122 122),(R u74 Z489 74)⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,(R (R Z6742 u52 52) u116 116),Z2228,Z2228⟩,⟨Z3324,(R Z7329 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z736,Z4921,Z736,Z736⟩,⟨(R u96 Z1606 96),Z6066,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z6866 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3510,(R Z7453 u77 77),Z3510,Z3510⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5147,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1896 u5 5) u53 53),(R Z6318 u77 77),(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R u112 Z2485 112),Z7001,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3707,(R Z7544 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4147,(R Z7726 u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u74 Z1336 74),Z5436,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2083,(R (R Z6607 u52 52) u116 116),Z2083,Z2083⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7142 u122 122),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z522,Z4763,(R (R (R Z7836 u52 52) u116 116) u118 118),Z522⟩,⟨(R u21 Z1483 21),Z5785,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),(R Z6780 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3385,(R Z7372 u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z774 u77 77),Z4969,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1645 96),Z6118,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6897,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3555,(R (R Z7471 u77 77) u122 122),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5217,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1946 u34 34),(R Z6350 u82 82),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7019 u122 122),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3763,(R Z7562 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3832,Z7605,Z161⟩,⟨(R Z1198 u85 85),Z5255,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,(R Z6387 u82 82),Z2001,Z2001⟩,⟨(R Z2890 u118 118),(R Z7063 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z359,Z4507,(R (R Z7785 u52 52) u116 116),Z359⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨(R u74 Z2166 74),(R (R Z6672 u52 52) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3229,(R Z7294 u77 77),Z3229,Z3229⟩⟩,⟨⟨Z565,Z4807,Z565,Z565⟩,⟨(R u32 Z1535 32),Z5862,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z6809,Z2295,Z2295⟩,⟨Z3446,(R (R Z7400 u77 77) u82 82),Z3446,Z3446⟩⟩,⟨⟨Z941,Z5065,Z941,Z941⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6261,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u112 Z2434 112),(R Z6945 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3644,(R Z7494 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z258,Z3871,(R Z7630 u122 122),Z258⟩,⟨(R u96 Z1236 96),Z5290,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2023,(R Z6440 u122 122),Z2023,Z2023⟩,⟨Z3035,(R Z7082 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z401,Z4707,Z7802,Z401⟩,⟨(R u32 Z1414 32),Z5507,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2206,Z6722,Z2206,Z2206⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7315 u82 82) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4906,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z6014,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z6854,Z2327,Z2327⟩,⟨Z3491,(R Z7419 u77 77),Z3491,Z3491⟩⟩,⟨⟨(R Z1015 u52 52),Z5106,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6292,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2473 112),Z6967,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3675,(R Z7532 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3983,(R (R Z7712 u52 52) u116 116),(R Z295 u66 66)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5418,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),Z6573,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,Z7119,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z497 74),Z4746,(R (R Z7821 u52 52) u116 116),(R u74 Z497 74)⟩,⟨(R u96 Z1456 96),Z5704,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R Z6764 u77 77),Z2232,Z2232⟩,⟨Z3328,(R Z7348 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z740,Z4926,Z740,Z740⟩,⟨(R u32 Z1629 32),(R (R Z6079 u52 52) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R (R Z6870 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3517,(R Z7457 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R u21 Z1100 21),Z5186,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1906,(R (R (R Z6328 u52 52) u77 77) u116 116),Z1906,Z1906⟩,⟨Z2749,Z7005,Z2749,Z2749⟩,⟨Z3716,(R Z7548 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z334,Z4227,Z7769,Z334⟩,⟨Z1363,Z5440,Z1363,Z1363⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6620 u122 122),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7146 u52 52) u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4770,(R (R Z7843 u118 118) u122 122),(R (R Z536 u3 3) u9 9)⟩,⟨Z1489,Z5807,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R Z6786 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3394,Z7376,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4977,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z6133,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6919,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3561,(R (R (R Z7475 u52 52) u77 77) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1152 21),Z5221,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u98 Z1955 98),(R Z6358 u82 82),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2822,(R (R Z7023 u52 52) u116 116),Z2822,Z2822⟩,⟨Z3769,(R Z7566 u82 82),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3813,(R Z7583 u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u21 Z1164 21),Z5233,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1974 u118 118),(R Z6370 u82 82),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7028 u118 118) u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z342,Z4335,Z7774,Z342⟩,⟨Z1375,Z5455,Z1375,Z1375⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6636 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3175,(R Z7153 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z542,Z4778,Z542,Z542⟩,⟨(R Z1515 u77 77),Z5823,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2269 112),(R Z6791 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3425,Z7382,Z3425,Z3425⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5010,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),(R (R Z6148 u52 52) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),(R Z6927 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3579,(R (R (R Z7480 u77 77) u118 118) u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z187,Z3858,Z7614,Z187⟩,⟨(R u32 Z1209 32),Z5263,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,Z6413,Z2009,Z2009⟩,⟨Z2965,(R (R Z7068 u77 77) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z375,Z4551,(R Z7790 u118 118),Z375⟩,⟨Z1401,Z5486,Z1401,Z1401⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6688 u118 118),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3251,(R (R Z7302 u77 77) u118 118),Z3251,Z3251⟩⟩,⟨⟨(R u74 Z593 74),Z4812,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1556 96),Z5871,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,Z6832,Z2306,Z2306⟩,⟨Z3454,(R (R (R Z7406 u77 77) u82 82) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z967,Z5071,Z967,Z967⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6272 u52 52) u116 116),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6952 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3653,(R Z7499 u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3876,(R Z7700 u118 118),(R Z270 u5 5)⟩,⟨(R u96 Z1245 96),Z5305,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,Z6503,Z2028,Z2028⟩,⟨(R Z3050 u115 115),(R (R (R Z7089 u52 52) u82 82) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4731,(R (R Z7807 u52 52) u116 116),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1426 32),Z5572,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z6729,Z2218,Z2218⟩,⟨Z3317,Z7321,Z3317,Z3317⟩⟩,⟨⟨(R Z697 u10 10),Z4912,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1599 96),(R Z6041 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z6859,Z2338,Z2338⟩,⟨Z3500,(R Z7436 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5137,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u98 Z1857 98),(R Z6305 u77 77),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2478 112),Z6984,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3686,(R Z7537 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z308,Z4023,Z7717,Z308⟩,⟨Z1309,Z5429,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z6586,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7126,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4754,(R Z7826 u118 118),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u21 Z1474 21),Z5742,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2237,Z6771,Z2237,Z2237⟩,⟨Z3337,(R Z7365 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z747,Z4953,Z747,Z747⟩,⟨(R u32 Z1637 32),(R Z6092 u122 122),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2375 112),Z6883,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3525,(R (R Z7463 u77 77) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z1114,Z5203,Z1114,Z1114⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6336 u77 77),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7010 u52 52) u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3741,(R (R (R (R Z7554 u52 52) u82 82) u116 116) u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3824,Z7598,(R (R Z61 u10 10) u34 34)⟩,⟨Z1181,Z5242,Z1181,Z1181⟩,⟨Z1989,(R (R (R Z6378 u52 52) u82 82) u116 116),Z1989,Z1989⟩,⟨Z2843,Z7036,Z2843,Z2843⟩⟩,⟨⟨(R Z349 u67 67),Z4351,Z7778,(R Z349 u67 67)⟩,⟨Z1381,Z5461,Z1381,Z1381⟩,⟨Z2136,Z6649,Z2136,Z2136⟩,⟨Z3194,(R (R (R Z7160 u52 52) u116 116) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z550,Z4799,Z550,Z550⟩,⟨Z1519,Z5837,Z1519,Z1519⟩,⟨(R u112 Z2279 112),(R Z6799 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3433,(R Z7388 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z897,Z5057,Z897,Z897⟩,⟨(R u96 Z1658 96),Z6162,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R Z6935 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,(R Z7485 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3862,(R (R (R Z7618 u52 52) u116 116) u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5267,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,Z6417,Z2015,Z2015⟩,⟨Z3006,(R Z7075 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z380,Z4619,(R Z7795 u122 122),Z380⟩,⟨Z1406,Z5494,Z1406,Z1406⟩,⟨Z2197,Z6700,Z2197,Z2197⟩,⟨Z3260,(R Z7306 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z621,Z4857,Z621,Z621⟩,⟨(R u96 Z1560 96),(R Z5934 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6837,Z2312,Z2312⟩,⟨Z3460,(R (R Z7410 u77 77) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5091,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6280,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R Z6957 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3660,(R Z7515 u82 82),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z277,Z3881,Z7705,Z277⟩,⟨(R (R Z1275 u9 9) u17 17),Z5310,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),(R (R Z6512 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R Z7093 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z452 65),Z4736,(R Z7812 u122 122),(R u65 Z452 65)⟩,⟨(R u96 Z1440 96),Z5648,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z6737,Z2225,Z2225⟩,⟨Z3321,(R (R Z7326 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z721 u77 77),Z4917,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1603 96),(R Z6046 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u77 77),(R (R Z6863 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3506,(R Z7440 u77 77),Z3506,Z3506⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5144,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1873,(R Z6314 u77 77),Z1873,Z1873⟩,⟨(R u112 Z2482 112),Z6988,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3703,(R (R Z7541 u82 82) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4115,(R (R Z7721 u52 52) u116 116),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1328 u10 10),Z5433,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2073 112),Z6600,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3134,(R (R Z7139 u52 52) u116 116),Z3134,Z3134⟩⟩,⟨⟨Z512,Z4760,(R (R (R Z7833 u52 52) u116 116) u118 118),Z512⟩,⟨(R u21 Z1480 21),Z5746,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2241,Z6777,Z2241,Z2241⟩,⟨Z3375,Z7369,Z3375,Z3375⟩⟩,⟨⟨(R Z771 u77 77),Z4961,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6110 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z6893,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3542,(R (R (R Z7468 u52 52) u77 77) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5214,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1932,(R Z6346 u77 77),Z1932,Z1932⟩,⟨Z2797,(R (R Z7016 u52 52) u116 116),Z2797,Z2797⟩,⟨Z3760,(R (R (R Z7558 u82 82) u118 118) u122 122),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3829,(R Z7602 u122 122),Z158⟩,⟨(R Z1195 u85 85),Z5252,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,(R (R Z6384 u82 82) u118 118),Z1996,Z1996⟩,⟨Z2876,Z7059,Z2876,Z2876⟩⟩,⟨⟨Z354,Z4367,(R (R (R Z7782 u52 52) u116 116) u118 118),Z354⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨(R Z2159 u10 10),(R (R (R Z6664 u52 52) u116 116) u122 122),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3210 u118 118) u122 122),Z7168,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R Z562 u67 67),Z4804,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1523 32),Z5855,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R Z6804 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3439,Z7394,Z3439,Z3439⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5062,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 Z1749 98),Z6252,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2431 112),(R (R Z6941 u77 77) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,(R Z7490 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R (R Z7624 u118 118) u122 122),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z5282,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2020,(R (R Z6428 u52 52) u116 116),Z2020,Z2020⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7079 u77 77) u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z391,Z4643,Z7799,Z391⟩,⟨Z1410,Z5504,Z1410,Z1410⟩,⟨Z2203,(R Z6716 u77 77),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7312 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4903,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),(R Z5970 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,(R (R Z6850 u52 52) u116 116),Z2318,Z2318⟩,⟨Z3465,(R Z7416 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z992,Z5100,Z992,Z992⟩,⟨Z1818,(R Z6284 u122 122),Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z6964,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3668,(R Z7520 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z288,Z3885,(R Z7709 u122 122),Z288⟩,⟨Z1281,Z5413,Z1281,Z1281⟩,⟨(R u48 Z2044 48),Z6532,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3100 u116 116) u122 122),Z7099,(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨(R u74 Z491 74),Z4742,(R (R (R Z7818 u52 52) u116 116) u118 118),(R u74 Z491 74)⟩,⟨(R u96 Z1450 96),Z5671,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R Z6743 u118 118),Z2229,Z2229⟩,⟨Z3325,Z7345,Z3325,Z3325⟩⟩,⟨⟨Z737,Z4922,Z737,Z737⟩,⟨(R u96 Z1607 96),Z6074,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6867,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3512,(R Z7454 u77 77),Z3512,Z3512⟩⟩,⟨⟨Z1095,Z5183,Z1095,Z1095⟩,⟨(R (R Z1897 u5 5) u53 53),(R Z6320 u77 77),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u112 Z2487 112),Z7002,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3708,(R Z7545 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z328,Z4155,Z7728,Z328⟩,⟨(R u74 Z1339 74),Z5437,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2084,(R (R Z6608 u52 52) u116 116),Z2084,Z2084⟩,⟨(R (R Z3153 u117 117) u121 121),Z7143,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z531,Z4767,(R (R (R Z7837 u52 52) u116 116) u122 122),Z531⟩,⟨(R u21 Z1484 21),Z5788,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),(R Z6782 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3386,Z7373,Z3386,Z3386⟩⟩,⟨⟨Z775,Z4971,Z775,Z775⟩,⟨(R u96 Z1646 96),Z6120,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6900,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3557,(R Z7472 u77 77),Z3557,Z3557⟩⟩,⟨⟨Z1148,Z5218,Z1148,Z1148⟩,⟨(R Z1950 u34 34),(R Z6351 u82 82),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7020,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3764,(R Z7563 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3848,(R (R Z7606 u52 52) u116 116),(R Z164 u3 3)⟩,⟨(R Z1200 u85 85),Z5256,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2002,(R Z6388 u82 82),Z2002,Z2002⟩,⟨(R (R Z2892 u116 116) u118 118),Z7064,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z360,Z4523,(R (R Z7786 u52 52) u116 116),Z360⟩,⟨Z1397,Z5479,Z1397,Z1397⟩,⟨(R u98 Z2167 98),(R Z6676 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3234,(R Z7296 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R Z587 u10 10),Z4808,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1546 96),Z5864,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2300,Z6811,Z2300,Z2300⟩,⟨Z3447,(R (R Z7402 u77 77) u82 82),Z3447,Z3447⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5067,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6264,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2435 112),(R Z6946 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3645,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z261,Z3872,(R Z7631 u122 122),Z261⟩,⟨(R u96 Z1238 96),Z5293,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨Z3044,(R Z7084 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z403,Z4711,(R (R (R Z7803 u52 52) u116 116) u118 118),Z403⟩,⟨(R u32 Z1418 32),Z5508,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,Z6723,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7316 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z671,Z4907,Z671,Z671⟩,⟨(R u32 Z1579 32),Z6016,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6855,Z2329,Z2329⟩,⟨Z3493,(R (R Z7420 u77 77) u122 122),Z3493,Z3493⟩⟩,⟨⟨Z1021,Z5107,Z1021,Z1021⟩,⟨(R u98 Z1845 98),(R (R Z6293 u77 77) u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2474 112),(R Z6968 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3677,(R (R (R Z7533 u52 52) u82 82) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3991,(R Z7713 u118 118),(R Z296 u66 66)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5420,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2050 48),Z6575,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,Z7120,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z498 74),Z4747,(R (R Z7822 u52 52) u116 116),(R u74 Z498 74)⟩,⟨(R u96 Z1457 96),Z5706,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,(R Z6765 u82 82),Z2233,Z2233⟩,⟨Z3331,Z7352,Z3331,Z3331⟩⟩,⟨⟨Z741,Z4932,Z741,Z741⟩,⟨(R u32 Z1630 32),(R (R Z6080 u52 52) u116 116),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6871 u52 52) u116 116) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3519,(R (R Z7458 u77 77) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u21 Z1101 21),Z5189,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1912,(R (R Z6329 u77 77) u118 118),Z1912,Z1912⟩,⟨Z2750,(R Z7006 u122 122),Z2750,Z2750⟩,⟨Z3719,(R (R Z7549 u82 82) u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z335,Z4243,(R (R Z7770 u52 52) u116 116),Z335⟩,⟨Z1364,Z5441,Z1364,Z1364⟩,⟨(R (R Z2109 u9 9) u57 57),Z6624,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3158,(R Z7147 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R Z537 u3 3),Z4771,(R Z7844 u118 118),(R Z537 u3 3)⟩,⟨Z1499,Z5811,Z1499,Z1499⟩,⟨(R u48 Z2255 48),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3395,(R (R Z7377 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5001,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z6137,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6921,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3564,(R (R (R (R Z7476 u52 52) u77 77) u116 116) u122 122),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1159 21),Z5224,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u98 Z1957 98),(R Z6359 u82 82),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2823,(R (R (R Z7024 u52 52) u116 116) u122 122),Z2823,Z2823⟩,⟨Z3771,Z7579,Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32864 ok32864)
