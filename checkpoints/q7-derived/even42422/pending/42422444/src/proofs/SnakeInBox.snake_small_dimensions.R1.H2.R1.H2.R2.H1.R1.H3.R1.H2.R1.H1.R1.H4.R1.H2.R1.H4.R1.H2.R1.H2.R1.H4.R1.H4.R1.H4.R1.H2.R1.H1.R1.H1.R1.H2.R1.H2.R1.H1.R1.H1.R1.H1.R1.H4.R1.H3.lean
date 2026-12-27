import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28081 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 6862891436130552741904) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 891802894830452772) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 9224470993237368012814) (lf 122609439662223) (lf 122609439662223)) (lf 62129856913489)) (node (node (lf 927837191354310794) (lf 6862963500321660567580) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16577454263) (lf 882780298318921736) (lf 16577454263) (lf 16577454263)) (node (lf 65426915254343) (lf 1107976775717404698) (lf 65426915254343) (lf 65426915254343)) (lf 113643749955258445145505848)) (node (node (lf 10478164998020239958028) (lf 8043708244528061857822) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 6124994649384040972300) (lf 12819325087) (lf 12819325087)) (node (lf 122060556427474) (lf 9076870031144286797860) (lf 122060556427474) (lf 122060556427474)) (lf 3391773)) (node (node (lf 89464347826477860678582280) (lf 738678858970333196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135164195684672269221896) (lf 6124994650483552600078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 9224434995226674561094) (lf 1990851) (lf 1990851)) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 6715371526736136437776) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 1062940778772611105) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 7748371183765775745046) (lf 7583965257) (lf 7583965257)) (lf 16846332147)) (node (node (lf 7674638256168252850312) (lf 8855274910680699322396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 9076536749378697986056) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 1044950569250865178) (lf 135804116164807) (lf 135804116164807)) (lf 139105067032763)) (node (node (lf 999887088878010510) (lf 7527109346167288709164) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 466993) (lf 6125057699778824273932) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 9002902911963730853926) (lf 16980353243) (lf 16980353243)) (lf 3424565)) (node (node (lf 128104984289417) (lf 891801246435426318) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 1125977980355690510) (lf 128107132035209) (lf 128107132035209)) (lf 136355549880488) (lf 878288798956634136))) (node (node (node (lf 95117487743115) (lf 8043483061248158040088) (lf 95117487743115) (lf 95117487743115)) (node (lf 16241836212) (lf 6051162634893771505672) (lf 16241836212) (lf 16241836212)) (node (lf 5772050515) (lf 8707745990788493377558) (lf 5772050515) (lf 5772050515)) (lf 68177573347380)) (node (node (lf 29688827412503) (lf 6862963501421172195358) (lf 29688827412503) (lf 29688827412503)) (node (lf 8254873627) (lf 9076680864566774104072) (lf 8254873627) (lf 8254873627)) (node (lf 5973401625) (lf 7748380198661611896868) (lf 5973401625) (lf 5973401625)) (lf 139105067180221)) (node (node (lf 3557105701) (lf 9150566947541339553850) (lf 3557105701) (lf 3557105701)) (node (lf 1614019) (lf 9224119711366920847372) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 9076897053841562697766) (lf 1827035) (lf 1827035)) (lf 3539273)) (node (node (lf 7315365933) (lf 1062938032812687382) (lf 7315365933) (lf 7315365933)) (node (lf 5167947789) (lf 9002758783581515202574) (lf 5167947789) (lf 5167947789)) (lf 68177036410924) (lf 900827138461597726))) (node (node (node (lf 43433863553039) (lf 6346391615862070296604) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154597) (lf 8559928836122088685576) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 882795691481792538) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 65978684325942)) (node (node (lf 84628054252200188107210760) (lf 6863008537417445982238) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 9003056017858387312648) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 8560181053094384680996) (lf 16711884953) (lf 16711884953)) (lf 1056881)) (node (node (lf 11678318759) (lf 74769005494280) (lf 11678318759) (lf 11678318759)) (node (lf 47284235075655) (lf 8560235083095773691916) (lf 47284235075655) (lf 47284235075655)) (node (lf 1056849) (lf 9076861041537218084932) (lf 1056849) (lf 1056849)) (lf 3473761)) (node (node (lf 1433647) (lf 127554154201114) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8560235084195285319694) (lf 1695823) (lf 1695823)) (lf 7517102158) (lf 963883583041880142)))) (node (node (node (node (lf 565257) (lf 6346391609265000529936) (lf 565257) (lf 565257)) (node (lf 1071961176731410574) (lf 1044925280483049505) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 999913480378695822) (lf 882787994900316182) (lf 999913480378695822) (lf 999913480378695822)) (lf 111225898279995991730552880)) (node (node (lf 82209907429036952849072140) (lf 6862972507520915324956) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 1062924286098096136) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1044942872669356058) (lf 47834326425623) (lf 47834326425623)) (lf 1121531563521802424)) (node (node (lf 1302559) (lf 7896161313535881281566) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 8781325796003048243212) (lf 1564855) (lf 1564855)) (node (lf 6241869909) (lf 7305793449980110340134) (lf 6241869909) (lf 6241869909)) (lf 3359007)) (node (node (lf 92919941079177) (lf 882782501436162060) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125765) (lf 8707538820807587446798) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 8707908153360427843666) (lf 66528037642281) (lf 66528037642281)) (lf 3506557))) (node (node (node (lf 109961364504713) (lf 8043555114444149587984) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879686313) (lf 1098969579348983846) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 9076536757075279380502) (lf 14027448521) (lf 14027448521)) (lf 16577880275)) (node (node (lf 14295670937) (lf 8043699236229295472668) (lf 14295670937) (lf 14295670937)) (node (lf 12416622745) (lf 7748380183268449107976) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1108000964973576218) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 1318945) (lf 8043744281021662281772) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 8560027917512914272268) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 8707809049979369701414) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 8560118005452542083208) (lf 1062938032275816462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 7748371179367729233934) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235) (lf 918841536568459288))) (node (node (node (lf 112711552835723) (lf 6641539518842936737816) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 7748263089678137262088) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929206034056162730178) (lf 7748524306153106620438) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104933028021)) (node (node (lf 47282624118807) (lf 7895981169550786134046) (lf 47282624118807) (lf 47282624118807)) (node (lf 137451705696443) (lf 8707754990291166740488) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 9002758795676143108132) (lf 8120901705) (lf 8120901705)) (lf 1139544861982818492)) (node (node (lf 98967590600869) (lf 8043744303011894837332) (lf 98967590600869) (lf 98967590600869)) (node (lf 46734412161093) (lf 8707745985290935238668) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 8707755023276515573828) (lf 14967038111) (lf 14967038111)) (lf 3440975)) (node (node (lf 130304007577765) (lf 90162369667098) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 8560172033800502018062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307900154029) (lf 963877533244899358))) (node (node (node (lf 42884040622095) (lf 6862900449926877265948) (lf 42884040622095) (lf 42884040622095)) (node (lf 16443154597) (lf 9224011622776840503304) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 1062939679260966938) (lf 134705007206611) (lf 134705007206611)) (lf 16712130775)) (node (node (lf 7969822190145161576584) (lf 7527109338470707314718) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 9076870015751124008968) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 9076689887159191650340) (lf 67626206978075) (lf 67626206978075)) (lf 3514795)) (node (node (lf 26940786663461) (lf 747686057956655112) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 9076743917160580661260) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 8560235114981610897478) (lf 1827033) (lf 1827033)) (lf 3375473)) (node (node (lf 3154436111) (lf 130850541649946) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9076743918260092289038) (lf 6375989319) (lf 6375989319)) (lf 16175194347) (lf 1080983770423492698)))) (node (node (node (node (lf 1170973288927690760) (lf 7379409277394614468624) (lf 1170973288927690760) (lf 1170973288927690760)) (node (lf 3288719377) (lf 1071946879925600292) (lf 3288719377) (lf 3288719377)) (node (lf 1071978770998018190) (lf 1062931982679490582) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 132507192107185)) (node (node (lf 97316511015053) (lf 6863008536317934354460) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 1125974681820807176) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1107993268392067098) (lf 119311441748167) (lf 119311441748167)) (lf 68727731871803)) (node (node (lf 34636696870927) (lf 9150566932148176764958) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 882782497342177292) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 8781532975879558823974) (lf 6241820749) (lf 6241820749)) (lf 3375401)) (node (node (lf 101716168335497) (lf 675618011645919246) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 747675606019424270) (lf 114912455614601) (lf 114912455614601)) (node (lf 65978214719528) (lf 9076861049233799479378) (lf 65978214719528) (lf 65978214719528)) (lf 878288798419763216))) (node (node (node (lf 9597722763) (lf 8043618164838932889616) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 945863684692525124) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 7748380190965030502422) (lf 16174948557) (lf 16174948557)) (lf 1990867)) (node (node (lf 14228553880) (lf 8043744272225569259548) (lf 14228553880) (lf 14228553880)) (node (lf 16711622809) (lf 9002758780282980319240) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1108013059601661978) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329366077)) (node (node (lf 270353) (lf 8043618185729653817398) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 9224110704167666089996) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 9224317884044176670758) (lf 6376087639) (lf 6376087639)) (lf 3440961)) (node (node (lf 376876) (lf 1125988427059118094) (lf 376876) (lf 376876)) (node (lf 6107553869) (lf 9002749776382260445198) (lf 6107553869) (lf 6107553869)) (lf 1941613) (lf 878288799225069596))) (node (node (node (lf 112711552966797) (lf 8043492068447412797464) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136868) (lf 9076428662987640897544) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954113218) (lf 9002902903167637831702) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1135043461982863540)) (node (node (lf 100066162573463) (lf 6862972508620426952734) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107771) (lf 9224263824355973709832) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 7748515306650433257508) (lf 14564384969) (lf 14564384969)) (lf 16577847487)) (node (node (lf 1368103) (lf 10805583898) (lf 1368103) (lf 1368103)) (node (lf 46184589230149) (lf 9224254819355742208012) (lf 46184589230149) (lf 46184589230149)) (node (lf 778333) (lf 9224263857341322543172) (lf 778333) (lf 778333)) (lf 3539285)) (node (node (lf 130303739076749) (lf 107756703195162) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 9076680867865308987406) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965) (lf 900827139132686376))) (node (node (node (lf 113809185431691) (lf 7822131141761518780444) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424633159703) (lf 7231799291609604079624) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416787) (lf 1125990074983677978) (lf 16443416787) (lf 16443416787)) (lf 1117028513516011702)) (node (node (lf 50031738740763) (lf 8043618172535514284062) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 7231763265011608305676) (lf 4228341815) (lf 4228341815)) (node (lf 8255135827) (lf 8781596025174830497828) (lf 8255135827) (lf 8255135827)) (lf 3490065)) (node (node (lf 26940786663433) (lf 1098966828892192776) (lf 26940786663433) (lf 26940786663433)) (node (lf 117661570228418) (lf 9076842996352382992396) (lf 117661570228418) (lf 117661570228418)) (node (lf 1810641) (lf 9076743949046417866822) (lf 1810641) (lf 1810641)) (lf 3506545)) (node (node (lf 61026049777679) (lf 747687700647411745) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 9003056021156922195982) (lf 6375989263) (lf 6375989263)) (lf 132507191861423) (lf 6420151563962208682000)))) (node (node (node (node (lf 2751668233) (lf 7895918111459421437968) (lf 2751668233) (lf 2751668233)) (node (lf 7583703085) (lf 882796797234806822) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 1125982378402201622) (lf 5436465169) (lf 5436465169)) (lf 1085498367919390896)) (node (node (lf 97316510998665) (lf 7600896313666168111132) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 7748371176069194350600) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 1062958370958917658) (lf 135804250415255) (lf 135804250415255)) (lf 8255127610)) (node (node (lf 86441664369572614550798350) (lf 9298275992726942973982) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 1062926485121351692) (lf 1056831) (lf 1056831)) (node (lf 6241755165) (lf 7748524314949199642662) (lf 6241755165) (lf 6241755165)) (lf 3522857)) (node (node (lf 128104984289445) (lf 738668412871671822) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 1044913185855062030) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 9224444009022999085138) (lf 136905372803241) (lf 136905372803241)) (lf 954870333050617872))) (node (node (node (lf 24740957921293) (lf 6420169582758764707864) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953269) (lf 1126027460996972648) (lf 16308953269) (lf 16308953269)) (node (lf 16174948497) (lf 9076545764274534137878) (lf 16174948497) (lf 16174948497)) (lf 68727329169461)) (node (node (lf 30238650343447) (lf 6641584558137745408030) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624059232283) (lf 7748515291257270468616) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798001593970114710) (lf 1126029657402867738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792886373586534460)) (node (node (lf 1319057) (lf 7896161328929044070458) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 8707610877302113878028) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 9003074048749571244070) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 7315267629) (lf 882787994900373526) (lf 7315267629) (lf 7315267629)) (node (lf 1679437) (lf 7305658328797149446158) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 878296495940796446))) (node (node (node (lf 918828892453732493) (lf 7600842268271616311320) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058213) (lf 6051171642093026263048) (lf 12685058213) (lf 12685058213)) (node (lf 64327672045651) (lf 8707809041183276679190) (lf 64327672045651) (lf 64327672045651)) (lf 2023543)) (node (node (lf 117659959279767) (lf 8855220868584682405918) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107757) (lf 9002956938666584981512) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 9002893903664964468772) (lf 16711885013) (lf 16711885013)) (lf 137454927200446)) (node (node (lf 3624206375) (lf 725156514947497992) (lf 3624206375) (lf 3624206375)) (node (lf 116561655931074) (lf 8781541968785162420236) (lf 116561655931074) (lf 116561655931074)) (node (lf 761937) (lf 9002956971651933814852) (lf 761937) (lf 761937)) (lf 3359067)) (node (node (lf 1062946280693858444) (lf 108860308766746) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027648652) (lf 8707754993589701623822) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1135037413930401964) (lf 981891933633462330))) (node (node (node (lf 783713206245908618) (lf 9150296715071022415900) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577405111) (lf 8707538817509052563464) (lf 16577405111) (lf 16577405111)) (node (lf 9003002018649834406084) (lf 1044926379994693658) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440393785)) (node (node (lf 51129237069837) (lf 8043681222930297585694) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 9002650696090946486284) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357961242) (lf 8781695104366632828964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473689)) (node (node (lf 57728185999397) (lf 675616912134291468) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 9003083041655174840332) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 9003056051943247773766) (lf 1712289) (lf 1712289)) (lf 3449251)) (node (node (lf 131403519221903) (lf 882795697723179044) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 9076861011850404134926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1080995317913600174) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 1589386) (lf 7895909104260166680592) (lf 1589386) (lf 1589386)) (node (lf 855780697969049742) (lf 945846087204503585) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532684431) (lf 9224480000436622770190) (lf 131405532684431) (lf 131405532684431)) (lf 62129722695761)) (node (node (lf 26939175854089) (lf 7527046286976412385308) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282290327) (lf 891787497707880456) (lf 12282290327) (lf 12282290327)) (node (lf 48934106488855) (lf 1125991174495322138) (lf 48934106488855) (lf 48934106488855)) (lf 113643749955257345633878072)) (node (node (lf 12684861581) (lf 8855364983772758523934) (lf 12684861581) (lf 12684861581)) (node (lf 1564859) (lf 7231799293808627335180) (lf 1564859) (lf 1564859)) (node (lf 137453853442267) (lf 9076897052742051069988) (lf 137453853442267) (lf 137453853442267)) (lf 3440925)) (node (node (lf 89464347826477860678565896) (lf 738667313360044044) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 7231799294908138962958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16242262210) (lf 9076870049835984470086) (lf 16242262210) (lf 16242262210)) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 6862963493724590800912) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 1062940780182470694) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 8707601875600417259542) (lf 5436416017) (lf 5436416017)) (lf 16443662547)) (node (node (lf 7674638256168252833928) (lf 9150422815860589019164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 9224110701968642834440) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 1062964968028782618) (lf 118211661586583) (lf 118211661586583)) (lf 16846250171)) (node (node (lf 999903581619609750) (lf 8043618180232095678508) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 466977) (lf 7231862344203410636812) (lf 466977) (lf 466977)) (node (lf 14832853149) (lf 9076689888258703278118) (lf 14832853149) (lf 14832853149)) (lf 3473717)) (node (node (lf 6789194545579406164104) (lf 945844441963970574) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906121) (lf 6125057700878335901710) (lf 128107668906121) (lf 128107668906121)) (lf 131957033337000) (lf 878296495538143256))) (node (node (node (lf 112709673787531) (lf 6198817661073102192664) (lf 112709673787531) (lf 112709673787531)) (node (lf 16241868980) (lf 6124949611188743929864) (lf 16241868980) (lf 16241868980)) (node (lf 6040485971) (lf 8781532967083465801750) (lf 6040485971) (lf 6040485971)) (lf 139104664576213)) (node (node (lf 47281013456919) (lf 7379472335485979164702) (lf 47281013456919) (lf 47281013456919)) (node (lf 11585104751533025091610) (lf 9224254817156718952456) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 8560036937906308562980) (lf 5973385289) (lf 5973385289)) (lf 139104664527069)) (node (node (lf 3557138469) (lf 9298140900131284402234) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 7305793435686459179020) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 9224471006431507546150) (lf 14967070879) (lf 14967070879)) (lf 3457357)) (node (node (lf 7315234829) (lf 1071945232067444758) (lf 7315234829) (lf 7315234829)) (node (lf 7315628109) (lf 9224119712466432475150) (lf 7315628109) (lf 7315628109)) (lf 132507057873101) (lf 918841536971112478))) (node (node (node (lf 43433863667727) (lf 6420178592157042720796) (lf 43433863667727) (lf 43433863667727)) (node (lf 2007221) (lf 8707502788712033533960) (lf 2007221) (lf 2007221)) (node (lf 119311307530437) (lf 891802890870751258) (lf 119311307530437) (lf 119311307530437)) (lf 7986659382)) (node (node (lf 10330573028833030774792) (lf 8043600158137004769310) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 9224416946743304585224) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 8707755005684329529380) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 12215189671) (lf 88519813054472) (lf 12215189671) (lf 12215189671)) (node (lf 5235081287) (lf 8707809035685718540300) (lf 5235081287) (lf 5235081287)) (node (lf 663585) (lf 9076870048736472842308) (lf 663585) (lf 663585)) (lf 3490145)) (node (node (lf 3288719399) (lf 129753177489434) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 8707809036785230168078) (lf 5436465223) (lf 5436465223)) (lf 7517102126) (lf 963886881576763476)))) (node (node (node (node (lf 303117) (lf 6420178585559972954128) (lf 303117) (lf 303117)) (node (lf 8781505959783715618958) (lf 1062939680670842916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416623758) (lf 891795194289274902) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 111225898279994892218925104)) (node (node (lf 82209907429036952849072136) (lf 8043564128240474112028) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 1071931485487054856) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1062957271447273498) (lf 65426781003799) (lf 65426781003799)) (lf 1121531562716496056)) (node (node (lf 17044242358287) (lf 8043735266125826129950) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9076473701182937939980) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 7748515307749944885286) (lf 6241869901) (lf 6241869901)) (lf 3408159)) (node (node (lf 128104447402149) (lf 891801246301208588) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 8781325797102559870990) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 8781695129655400267858) (lf 62129453998121) (lf 62129453998121)) (lf 3539325))) (node (node (node (lf 109962438246537) (lf 9297933711458680799248) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686289) (lf 1098969577201500198) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9224110709665224228886) (lf 16174948559) (lf 16174948559)) (lf 2023667)) (node (node (lf 14295670941) (lf 8043708243428550230044) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 8560036922513145774088) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 1126015363751493658) (lf 135804653068439) (lf 135804653068439)) (lf 68727732084845)) (node (node (lf 270367) (lf 7600878309163263246382) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 8707601870102859120652) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 8781596026274342125606) (lf 16980353229) (lf 16980353229)) (lf 3440955)) (node (node (lf 8560118009301034123400) (lf 1071934784021995534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 8560027918612425900046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603) (lf 927848735823216664))) (node (node (node (lf 95118293082253) (lf 6862900447727854010392) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299813) (lf 8559919828922833928200) (lf 64325524299813) (lf 64325524299813)) (node (lf 981902380739748034) (lf 8560181045397803286550) (lf 981902380739748034) (lf 981902380739748034)) (lf 136905641074869)) (node (node (lf 100615985504407) (lf 8043555122140730982430) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 8781541966586139164680) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 9076545771971115532324) (lf 5973286937) (lf 5973286937)) (lf 16846348527)) (node (node (lf 11544101029) (lf 9150548947436481200212) (lf 11544101029) (lf 11544101029)) (node (lf 5167980613) (lf 8781532961585907662860) (lf 5167980613) (lf 5167980613)) (node (lf 1827023) (lf 8781541999571487998020) (lf 1827023) (lf 1827023)) (lf 3539279)) (node (node (lf 130304007577741) (lf 90170758299674) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8707745986390446866446) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091597) (lf 981891931754414110))) (node (node (node (lf 42884040736783) (lf 7379409283991684235292) (lf 42884040736783) (lf 42884040736783)) (node (lf 1499191) (lf 675614712641273864) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 1071946878649925658) (lf 14832804051) (lf 14832804051)) (lf 16712130743)) (node (node (lf 32437673631771) (lf 7600896314765679738910) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9076897037348888281096) (lf 12684992669) (lf 12684992669)) (node (lf 6376087635) (lf 9224263839749136498724) (lf 6376087635) (lf 6376087635)) (lf 3547567)) (node (node (lf 31338833174565) (lf 882780298318979080) (lf 31338833174565) (lf 31338833174565)) (node (lf 963883583378350274) (lf 9224317869750525509644) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 8707809067571555745862) (lf 1827025) (lf 1827025)) (lf 3441009)) (node (node (lf 7449468967) (lf 134151224066074) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 9224317870850037137422) (lf 7449731143) (lf 7449731143)) (lf 132507192090831) (lf 5756068777307456864272)))) (node (node (node (node (lf 1122313) (lf 7526983229984559317008) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 1098968476816801825) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 1071939182068449302) (lf 5436465229) (lf 5436465229)) (lf 132507192074449)) (node (node (lf 114908697059469) (lf 8043600157037493141532) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 6125057697579801018376) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 1126007667169984538) (lf 119311441748119) (lf 119311441748119)) (lf 8322506842)) (node (node (lf 52228882915343) (lf 9298140884738121613342) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 891789696731136012) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 9002893904764476096550) (lf 8389369941) (lf 8389369941)) (lf 3424553)) (node (node (lf 128105521160359) (lf 88520215707662) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 882783596853805070) (lf 128107668906183) (lf 128107668906183)) (node (lf 61579698176040) (lf 9224435001823744327762) (lf 61579698176040) (lf 61579698176040)) (lf 878294295977984016))) (node (node (node (lf 9530605707) (lf 7896161305839299887120) (lf 9530605707) (lf 9530605707)) (node (lf 16174686353) (lf 1071964470836232225) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 8560036930209727168534) (lf 14027432081) (lf 14027432081)) (lf 2007157)) (node (node (lf 14228553884) (lf 8855419025868775440412) (lf 14228553884) (lf 14228553884)) (node (lf 1531963) (lf 9076545756577952743432) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1126027458379579418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672658419772)) (node (node (lf 1319071) (lf 8043681238323460374586) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 7231871351402665394188) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 9076843010646034153510) (lf 6376087631) (lf 6376087631)) (lf 3473729)) (node (node (lf 475180) (lf 88520752578582) (lf 475180) (lf 475180)) (node (lf 639052) (lf 9076536752677232869390) (lf 639052) (lf 639052)) (lf 68727060930637) (lf 878304192388087836))) (node (node (node (lf 774704907479523466) (lf 8855148807692109463576) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622757) (lf 9224002615577585745928) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 9076689879462610255894) (lf 1744981) (lf 1744981)) (lf 1117027414004367540)) (node (node (lf 117658348617879) (lf 7600842271570151194654) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074909) (lf 8560235080896750436360) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 8560172045895129923620) (lf 16711885015) (lf 16711885015)) (lf 16040845503)) (node (node (lf 30239724216359) (lf 134151224172660) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 7748524300655548481548) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 8560235113882099269700) (lf 778321) (lf 778321)) (lf 3359063)) (node (node (lf 130304812884109) (lf 107762944606234) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 9224254820455253835790) (lf 130305886822541) (lf 130305886822541)) (lf 1135039063399416012) (lf 963877534318641198))) (node (node (node (lf 96217938927759) (lf 7895918118056491204636) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570728470) (lf 7305586267904576503816) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368581) (lf 882796790993436698) (lf 14564368581) (lf 14564368581)) (lf 2039929)) (node (node (lf 49480036745243) (lf 8855274911780210950174) (lf 49480036745243) (lf 49480036745243)) (node (lf 4228341807) (lf 7305550241306580729868) (lf 4228341807) (lf 4228341807)) (node (lf 6107586587) (lf 9002956954059747770404) (lf 6107586587) (lf 6107586587)) (lf 3522833)) (node (node (lf 31338833174537) (lf 1125988426656464904) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9224416948942327840780) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 9224317901636362715206) (lf 1810593) (lf 1810593)) (lf 3539313)) (node (node (lf 91277957943850287122137102) (lf 747687708901818404) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 9224416950041839468558) (lf 7449731087) (lf 7449731087)) (lf 16040943823) (lf 6715299469142098378768)))) (node (node (node (node (lf 22541666230281) (lf 8043492064049366286352) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 891803990382395425) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 6125057705276382412822) (lf 5436448841) (lf 5436448841)) (lf 1085498367650955440)) (node (node (lf 114908697043081) (lf 7822257242551085383708) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 8560027915313891016712) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 1071965570347876378) (lf 122609976631495) (lf 122609976631495)) (lf 16980599027)) (node (node (lf 86441664369572614550765582) (lf 7600842277067709333544) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 1071933684510310412) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 8560181054193896308774) (lf 8389369885) (lf 8389369885)) (lf 3506477)) (node (node (lf 101716168319113) (lf 882783596853862414) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1062927584632979470) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 9224435013918372233320) (lf 132506789159081) (lf 132506789159081)) (lf 963877532305375248))) (node (node (node (lf 42333143965709) (lf 6862891440528599253016) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308986039) (lf 1126029660020228204) (lf 16308986039) (lf 16308986039)) (node (lf 1728595) (lf 7305793441184017317910) (lf 1728595) (lf 1728595)) (lf 68177774944340)) (node (node (lf 47830836387863) (lf 6862945487022662680606) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341787) (lf 8560172030501967134728) (lf 4228341787) (lf 4228341787)) (node (lf 5973401685) (lf 1126035154961088538) (lf 5973401685) (lf 5973401685)) (lf 139105067245805)) (node (node (lf 1351717) (lf 8043735281518988918842) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 8781397853597086302220) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 9076861025044543668262) (lf 6375989279) (lf 6375989279)) (lf 3424585)) (node (node (lf 4094009381) (lf 882787998994300950) (lf 4094009381) (lf 4094009381)) (node (lf 5436448837) (lf 7748380186566983991310) (lf 5436448837) (lf 5436448837)) (lf 68177238007884) (lf 878297595452440606))) (node (node (node (lf 1171471) (lf 8043618169236979400728) (lf 1171471) (lf 1171471)) (node (lf 1548469) (lf 7231763262812585050120) (lf 1548469) (lf 1548469)) (node (lf 64327135158341) (lf 8781596017478249103382) (lf 64327135158341) (lf 64327135158341)) (lf 66528440148023)) (node (node (lf 1253401) (lf 9297942726354516951070) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 9076743914961557405704) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 9076680879959936892964) (lf 14564368537) (lf 14564368537)) (lf 135255903944894)) (node (node (lf 3624255527) (lf 639585916092006408) (lf 3624255527) (lf 3624255527)) (node (lf 116561924366530) (lf 9002902897670079692812) (lf 116561924366530) (lf 116561924366530)) (node (lf 761889) (lf 9076743947946906239044) (lf 761889) (lf 761889)) (lf 3375457)) (node (node (lf 1062952877965025420) (lf 115454224113690) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062970472298815628) (lf 8781541969884674048014) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1135039063399170220) (lf 963880284506996808))) (node (node (node (lf 927828394321764490) (lf 9297870667660967264284) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101717107859607) (lf 9076473698983914684424) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1062940778772611098) (lf 1761367) (lf 1761367)) (lf 66528440295513)) (node (node (lf 10478020867438799962124) (lf 8043699237328807100446) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228243487) (lf 9076437672385918910476) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 9003056033251550101540) (lf 138003542139091) (lf 138003542139091)) (lf 3490073)) (node (node (lf 57727112224777) (lf 725162012774154252) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 9076870017950147264524) (lf 57729796874311) (lf 57729796874311)) (node (lf 999920078052524192) (lf 9076843028238220197958) (lf 999920078052524192) (lf 999920078052524192)) (lf 3473785)) (node (node (lf 105015105872015) (lf 882795695575695396) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 9224434964440348983310) (lf 131405666967751) (lf 131405666967751)) (lf 1974385) (lf 8043465042451602014224))))) (node (node (node (node (node (lf 106505) (lf 8043483056850111528976) (lf 106505) (lf 106505)) (node (lf 1071961176731410598) (lf 945846092506480676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491791) (lf 738672804676976662) (lf 131406606491791) (lf 131406606491791)) (lf 62129722695729)) (node (node (lf 26939175837705) (lf 8043555121041219354652) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577388711) (lf 945830694041632776) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907539) (lf 891820483057057818) (lf 65427317907539) (lf 65427317907539)) (lf 136905775554793)) (node (node (lf 14832345229) (lf 9150512888952648220702) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 7305586270103599759372) (lf 12819292335) (lf 12819292335)) (node (lf 137453719216338) (lf 9224471005331995918372) (lf 137453719216338) (lf 137453719216338)) (lf 3473693)) (node (node (lf 97318121824421) (lf 882782497342234636) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 7305586271203111387150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 9076897071433748742214) (lf 1908841) (lf 1908841)) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 7527046280379342618640) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 1071947981584711718) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 8781388851895389683734) (lf 7583965201) (lf 7583965201)) (lf 2007283)) (node (node (lf 12147990681) (lf 9297996768450533867548) (lf 12147990681) (lf 12147990681)) (node (lf 16711622839) (lf 7231871349203642138632) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 1071972167417741338) (lf 135804116164759) (lf 135804116164759)) (lf 16846119099)) (node (node (lf 999903581619609742) (lf 8043699245025388494892) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 401441) (lf 7305649320498383061004) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 9224263840848648126502) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 8560118009301034123428) (lf 1044913185855119374) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 7231862345302922264590) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136355079848104) (lf 878297595049787416))) (node (node (node (lf 95118293049483) (lf 6346391613663047041048) (lf 95118293049483) (lf 95118293049483)) (node (lf 16241868982) (lf 7231754255613330292744) (lf 16241868982) (lf 16241868982)) (node (lf 6040502355) (lf 9076680872263355498518) (lf 6040502355) (lf 6040502355)) (lf 139104664576181)) (node (node (lf 47282624069655) (lf 7527046288075924013086) (lf 47282624069655) (lf 47282624069655)) (node (lf 16845873339) (lf 7748524298456525225992) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 8707610890496253411364) (lf 8120901717) (lf 8120901717)) (lf 1139548161054572732)) (node (node (lf 28590255439909) (lf 7896161338824648720460) (lf 28590255439909) (lf 28590255439909)) (node (lf 1728707) (lf 7748515293456293724172) (lf 1728707) (lf 1728707)) (node (lf 14967038159) (lf 7748524331441874059332) (lf 14967038159) (lf 14967038159)) (lf 3490125)) (node (node (lf 90673421238059478307602444) (lf 1098966829831716886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7315496973) (lf 7305793436785970806798) (lf 7315496973) (lf 7315496973)) (lf 132507057873069) (lf 927848736225869854))) (node (node (node (lf 25290780835855) (lf 6641539521041959993372) (lf 25290780835855) (lf 25290780835855)) (node (lf 12416622757) (lf 9002650693891923230728) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 945846087204503578) (lf 14564368595) (lf 14564368595)) (lf 16712130803)) (node (node (lf 10268893321) (lf 9297978755151535980574) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 8781713103371979554824) (lf 12685058221) (lf 12685058221)) (node (lf 6241869907) (lf 8781541981979301953572) (lf 6241869907) (lf 6241869907)) (lf 3457285)) (node (node (lf 12215238823) (lf 74775447945224) (lf 12215238823) (lf 12215238823)) (node (lf 5771952199) (lf 8781596011980690964492) (lf 5771952199) (lf 5771952199)) (node (lf 106390194915959185433296928) (lf 9224444001326417690692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 7449485359) (lf 130849265950746) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8781596013080202592270) (lf 7449747535) (lf 7449747535)) (lf 61580100878382) (lf 981902379597906006)))) (node (node (node (node (lf 565261) (lf 6641539514444890226704) (lf 565261) (lf 565261)) (node (lf 1071961176664227982) (lf 1071946878649925665) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978771065200782) (lf 945838390623027222) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 132507192107241)) (node (node (lf 82209907429036952849055752) (lf 6862999529118679597084) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 1098953083653931016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1071964470836232218) (lf 65426780905495) (lf 65426780905495)) (lf 1121530463204868280)) (node (node (lf 34636696870935) (lf 8043744273325080887326) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564847) (lf 738667307118837772) (lf 1564847) (lf 1564847)) (node (lf 8389369947) (lf 8560172046994641551398) (lf 8389369947) (lf 8389369947)) (lf 3490079)) (node (node (lf 97318121824393) (lf 945844441829752844) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 9076473702282449567758) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 9003056058540317540434) (lf 66527500509225) (lf 66527500509225)) (lf 3383707))) (node (node (node (lf 109962438312073) (lf 6715398548333900709904) (lf 109962438312073) (lf 109962438312073)) (node (lf 16174686381) (lf 891820483057057825) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 7231871356900223533078) (lf 14027448465) (lf 14027448465)) (lf 16846315731)) (node (node (lf 12080873624) (lf 7896161312436369653788) (lf 12080873624) (lf 12080873624)) (node (lf 12416524441) (lf 8707610875103090622472) (lf 12416524441) (lf 12416524441)) (node (lf 135804116066455) (lf 1062977062656868378) (lf 135804116066455) (lf 135804116066455)) (lf 68727732084797)) (node (node (lf 270365) (lf 8043618181331607306286) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 8781388846397831544844) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 9002956955159259398182) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 8560118009301034107016) (lf 1098966829294845966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 8707601871202370748430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987) (lf 963877532842246168))) (node (node (node (lf 112710479126669) (lf 7526983234382605828120) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387141674337476644) (lf 8707493781512778776584) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1089988771796639938) (lf 8707754997987748134934) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 139104664330421)) (node (node (lf 118209782161559) (lf 9297933719155262193694) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 9002902895471056437256) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 9224119724561060380708) (lf 8120901657) (lf 8120901657)) (lf 16846282975)) (node (node (lf 12080971941) (lf 88520082333708) (lf 12080971941) (lf 12080971941)) (node (lf 5704851525) (lf 9002893890470824935436) (lf 5704851525) (lf 5704851525)) (node (lf 14966972575) (lf 9002902928456405270596) (lf 14966972575) (lf 14966972575)) (lf 3391829)) (node (node (lf 103915460010125) (lf 90168610816026) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 8781532962685419290638) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091565) (lf 1080971123556745246))) (node (node (node (lf 87420906365067) (lf 7526983236581629083676) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508519) (lf 6051207670890045292552) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1098968476816801818) (lf 134704470319301) (lf 134704470319301)) (lf 136905775308983)) (node (node (lf 50029859676187) (lf 7822257243650597011486) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9224479997138087886856) (lf 16980091053) (lf 16980091053)) (node (lf 6376087579) (lf 8560235096289913225252) (lf 6376087579) (lf 6376087579)) (lf 3440913)) (node (node (lf 22542605918217) (lf 882780302412906504) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263121064130) (lf 8707908114877520871436) (lf 113263121064130) (lf 113263121064130)) (node (lf 1826977) (lf 8781596043866528170054) (lf 1826977) (lf 1826977)) (lf 3457393)) (node (node (lf 7449600047) (lf 135250735710234) (lf 7449600047) (lf 7449600047)) (node (lf 5302181903) (lf 8707908115977032499214) (lf 5302181903) (lf 5302181903)) (lf 16175194319) (lf 5829855753602429288464)))) (node (node (node (node (lf 1677860873) (lf 7600770206279531741200) (lf 1677860873) (lf 1677860873)) (node (lf 3288703017) (lf 1098968477689872420) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 1098960780235325462) (lf 5436465225) (lf 5436465225)) (lf 132507192074417)) (node (node (lf 97316511015049) (lf 7379535384781250838556) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 7231862342004387381256) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 945864778902454298) (lf 135804250415303) (lf 135804250415303)) (lf 8322506810)) (node (node (lf 52231030431771) (lf 9150666011339979096094) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 945832893064888332) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 9076680881059448520742) (lf 6241820701) (lf 6241820701)) (lf 3457321)) (node (node (lf 128104447402121) (lf 738668406630522894) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 891790796242763790) (lf 128106595147913) (lf 128106595147913)) (node (lf 65977744687144) (lf 9003083080138081812562) (lf 65977744687144) (lf 65977744687144)) (lf 878296495001272336))) (node (node (node (lf 1155085) (lf 5829873772398985314328) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1071965573770756166) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 8707610882799672016918) (lf 16174948553) (lf 16174948553)) (lf 68727597867093)) (node (node (lf 116560313417880) (lf 9150566931048665137180) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124059) (lf 9224119709167897591816) (lf 4094124059) (lf 4094124059)) (node (lf 9076770979996205891734) (lf 1071986461069115418) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 114852675792889672658288700)) (node (node (lf 1319069) (lf 8043699252721969889338) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7305658327697637818380) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 9224416963235979001894) (lf 6376087583) (lf 6376087583)) (lf 3506497)) (node (node (lf 475182) (lf 738672804677034006) (lf 475182) (lf 475182)) (node (lf 737356) (lf 9224110705267177717774) (lf 737356) (lf 737356)) (lf 68727060930605) (lf 981891931620196380))) (node (node (node (lf 918820095555379338) (lf 9297870665461944008728) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515701) (lf 5534662808028219293704) (lf 1515701) (lf 1515701)) (node (lf 48933972369477) (lf 9224263832052555104278) (lf 48933972369477) (lf 48933972369477)) (lf 1135041812513849524)) (node (node (lf 117659959230615) (lf 7895990176750040891422) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107765) (lf 8707809033486695284744) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 8707745998485074772004) (lf 14564384921) (lf 14564384921)) (lf 137455464202462)) (node (node (lf 29689901285415) (lf 137449759055994) (lf 29689901285415) (lf 29689901285415)) (node (lf 954875284611965122) (lf 8560181039900245147660) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778273) (lf 8707809066472044118084) (lf 778273) (lf 778273)) (lf 3424599)) (node (node (lf 846773498580074636) (lf 108856349040666) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062970472298815684) (lf 7748524301755060109326) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1135039063399415980) (lf 981891932828155950))) (node (node (node (lf 113811198713999) (lf 8043492070646436053020) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 7748308125674411048968) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 891803990382395418) (lf 14832804037) (lf 14832804037)) (lf 66528440393833)) (node (node (lf 49481915809819) (lf 9150422816960100646942) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341791) (lf 7748272099076415275020) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 9076743930354720194596) (lf 67626072694811) (lf 67626072694811)) (lf 3408153)) (node (node (lf 57727112241161) (lf 639588115115261964) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 9076861010750892507148) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 8707908146763358076998) (lf 1777873) (lf 1777873)) (lf 3408249)) (node (node (lf 97318524477583) (lf 747687706754334756) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 8781713106670514438158) (lf 61028197523471) (lf 61028197523471)) (lf 16040943791) (lf 6862873421732043227152)))) (node (node (node (node (lf 40133852274697) (lf 8855148803294062952464) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 891803996489564198) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 7231862349700968775702) (lf 7583965261) (lf 7583965261)) (lf 1085497268139327664)) (node (node (lf 114910844559497) (lf 7896044218846057807900) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639513) (lf 8707601867903835865096) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 1107994367903711258) (lf 135804653068499) (lf 135804653068499)) (lf 16980599019)) (node (node (lf 122606218043535) (lf 8043618178033072422952) (lf 122606218043535) (lf 122606218043535)) (node (lf 499761) (lf 1107962482066145292) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 8707755006783841157158) (lf 14832853205) (lf 14832853205)) (lf 3359023)) (node (node (lf 128105521160357) (lf 882783600947789838) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 1071934784021938190) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 9224480052113669275756) (lf 136904835670185) (lf 136904835670185)) (lf 981891930814890000))) (node (node (node (lf 42334217707533) (lf 7526974227183351070744) (lf 42334217707533) (lf 42334217707533)) (node (lf 12483739828) (lf 5239505895649074839560) (lf 12483739828) (lf 12483739828)) (node (lf 50033618231379) (lf 7748515298953851863062) (lf 50033618231379) (lf 50033618231379)) (lf 68177774944308)) (node (node (lf 47832447000599) (lf 7895963155152276619294) (lf 47832447000599) (lf 47832447000599)) (node (lf 8254906427) (lf 8707745983091911983112) (lf 8254906427) (lf 8254906427)) (node (lf 5973401673) (lf 7231871364596804927524) (lf 5973401673) (lf 5973401673)) (lf 139105067245789)) (node (node (lf 29140078370853) (lf 8043744288718243676218) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 9002758782482003574796) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 9224434977634488516646) (lf 14967070935) (lf 14967070935)) (lf 3457353)) (node (node (lf 3020201997) (lf 945844442500841494) (lf 3020201997) (lf 3020201997)) (node (lf 7315529805) (lf 8707610878401625505806) (lf 7315529805) (lf 7315529805)) (lf 68177238007852) (lf 878300893987373086))) (node (node (node (lf 25840603766799) (lf 7896161310237346398232) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 7305550239107557474312) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731908) (lf 9076870023447705403414) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 8054038614)) (node (node (lf 10330428900450345598984) (lf 6862999530218191224862) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107381) (lf 9224317867551502254088) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 9224254832549881741348) (lf 16711885001) (lf 16711885001)) (lf 1056893)) (node (node (lf 100617059377319) (lf 725157614459142152) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 9076689873965052117004) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 9224317900536851087428) (lf 1056857) (lf 1056857)) (lf 3408225)) (node (node (lf 1062952877763625100) (lf 115459526115354) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 9076689875064563744782) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1957999) (lf 954875284275494988))) (node (node (node (lf 927837190414786698) (lf 6862945485923151052828) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819292327) (lf 738665108095582216) (lf 12819292327) (lf 12819292327)) (node (lf 48934106587207) (lf 1071947978161569818) (lf 48934106587207) (lf 48934106587207)) (lf 66528440295481)) (node (node (lf 10478164998020239958042) (lf 8855355976573503766558) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 9224011624975863758860) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9224416962136467374116) (lf 138003676356819) (lf 138003676356819)) (lf 3522841)) (node (node (lf 57728185999369) (lf 88520081489932) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 9224479999337111142412) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 9224416980828165046342) (lf 1990891) (lf 1990891)) (lf 3506553)) (node (node (lf 131404458746023) (lf 891802890870751265) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 9003083042754686468110) (lf 114912858267791) (lf 114912858267791)) (lf 62129856946281) (lf 5829873768000938803216))))) (node (node (node (node (node (lf 303113) (lf 6198817656675055681552) (lf 303113) (lf 303113)) (node (lf 1071953480082833550) (lf 945846090358997028) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1071978771065200838) (lf 747680004065935382) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 111225898279995991998988336)) (node (node (lf 44533509398537) (lf 9297933718055750565916) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577388695) (lf 1044909887320178696) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003847) (lf 945863679390810138) (lf 65426781003847) (lf 65426781003847)) (lf 1121531563521933528)) (node (node (lf 990895282853224588) (lf 9298086841542593069086) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 7748308127873434304524) (lf 12819292319) (lf 12819292319)) (node (lf 137453853434066) (lf 9224480012531250675748) (lf 137453853434066) (lf 137453853434066)) (lf 3490077)) (node (node (lf 101716168335525) (lf 882794047046451212) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 7748308128972945932302) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 9224480031222948347974) (lf 66528037642313) (lf 66528037642313)) (lf 3473789))) (node (node (node (lf 92369178460297) (lf 7895981161854204739600) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686383) (lf 1098969576328445985) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 9002749780780306956310) (lf 14027448525) (lf 14027448525)) (lf 16846348531)) (node (node (lf 14295474329) (lf 8043681221830785957916) (lf 14295474329) (lf 14295474329)) (node (lf 12416622761) (lf 7305658325498614562824) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1098993765584617498) (lf 135804653068487) (lf 135804653068487)) (lf 9298289549712696230074)) (node (node (lf 8191210140627843072142) (lf 8855355984270085161004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056817) (lf 7748371178268217606156) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 8560235097389424853030) (lf 16980353237) (lf 16980353237)) (lf 3359035)) (node (node (lf 8560081976655523119240) (lf 1062927584633036814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 7305649321597894688782) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1117024664621220008) (lf 878304192119652376))) (node (node (node (lf 112710479093899) (lf 6420178589958019465240) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 7305541231908302716936) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 9224254824853300346902) (lf 120410953392339) (lf 120410953392339)) (lf 139104933028053)) (node (node (lf 387339256781275159) (lf 7822194193255813709854) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 16845889723) (lf 8560181037701221892104) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 8781397866791225835556) (lf 5973385241) (lf 5973385241)) (lf 1139548160517701820)) (node (node (lf 99517413531813) (lf 9150548944137946316878) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8560172032700990390284) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 8560181070686570725444) (lf 1827031) (lf 1827031)) (lf 3359055)) (node (node (lf 97318390243469) (lf 1125988427595989014) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 7748515294555805351950) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725) (lf 954870333990141982))) (node (node (node (lf 42882966880271) (lf 6715326497336932417564) (lf 42882966880271) (lf 42882966880271)) (node (lf 12685058213) (lf 9076437670186895654920) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 1044925280483049498) (lf 121510330785989) (lf 121510330785989)) (lf 136905775538359)) (node (node (lf 14563877001) (lf 7379535385880762466334) (lf 14563877001) (lf 14563877001)) (node (lf 12685058205) (lf 9224434961141814099976) (lf 12685058205) (lf 12685058205)) (node (lf 6241869851) (lf 9002902910864219226148) (lf 6241869851) (lf 6241869851)) (lf 3482023)) (node (node (lf 1384489) (lf 738678858701897736) (lf 1384489) (lf 1384489)) (node (lf 5772001351) (lf 9002956940865608237068) (lf 5772001351) (lf 5772001351)) (node (lf 1827037) (lf 9224480030123436720196) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 4228243495) (lf 130852689133594) (lf 4228243495) (lf 4228243495)) (node (lf 5436465167) (lf 9002956941965119864846) (lf 5436465167) (lf 5436465167)) (lf 7449722926) (lf 1080981571400237142)))) (node (node (node (node (lf 565285) (lf 6862900443329807499280) (lf 565285) (lf 565285)) (node (lf 3288719401) (lf 1071946882073083940) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125265038) (lf 1044917583901573142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192107217)) (node (node (lf 79724190736521) (lf 8043591149838238384156) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 1107960283042889736) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1098986069003108378) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056315)) (node (node (lf 52228882915351) (lf 8855419026968287068190) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564831) (lf 747674506507796492) (lf 1564831) (lf 1564831)) (node (lf 6241869853) (lf 8707745999584586399782) (lf 6241869853) (lf 6241869853)) (lf 3522847)) (node (node (lf 128104984289447) (lf 1098966829160628236) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 738668406630465550) (lf 128107132035271) (lf 128107132035271)) (node (lf 65978214719560) (lf 9224416987425234813010) (lf 65978214719560) (lf 65978214719560)) (lf 878285499884830736))) (node (node (node (lf 900812294652559497) (lf 7600842263873569800208) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 945863679390810145) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 7305658333195195957270) (lf 14027432137) (lf 14027432137)) (lf 2056435)) (node (node (lf 14228357272) (lf 8043735265026314502172) (lf 14228357272) (lf 14228357272)) (node (lf 16711622825) (lf 8781397851398063046664) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 1071984262045827098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732019261)) (node (node (lf 270361) (lf 8043618184630142189620) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9076536751577721241612) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 9076743931454231822374) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 3959808045) (lf 1107974028549603342) (lf 3959808045) (lf 3959808045)) (node (lf 8560262142083443753096) (lf 8781388847497343172622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 137454927315179) (lf 981891931351760920))) (node (node (node (lf 112711552868493) (lf 7600770210677578252312) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460931514421) (lf 8781280757807751200776) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1089990970819895490) (lf 8781541974282720559126) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1135043461982863572)) (node (node (lf 118209782210711) (lf 6715398556030482104350) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 9076689871766028861448) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 7305793448880598712356) (lf 14564384981) (lf 14564384981)) (lf 16846282943)) (node (node (lf 12081004709) (lf 88520216551438) (lf 12081004709) (lf 12081004709)) (node (lf 5704884293) (lf 9076680866765797359628) (lf 5704884293) (lf 5704884293)) (node (lf 1826975) (lf 9076689904751377694788) (lf 1826975) (lf 1826975)) (lf 3424597)) (node (node (lf 130304812884133) (lf 91270269943834) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 9002893891570336563214) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309) (lf 1135014319085289502))) (node (node (node (lf 96216999387275) (lf 7600770212876601507868) (lf 96216999387275) (lf 96216999387275)) (node (lf 65425170161703) (lf 6124994647185017716744) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916741) (lf 1107975676205760538) (lf 14295916741) (lf 14295916741)) (lf 16577650871)) (node (node (lf 50031738724379) (lf 7896044219945569435678) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 5534662810227242549260) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 8707809048879858073636) (lf 67626341195803) (lf 67626341195803)) (lf 3457297)) (node (node (lf 57727112241189) (lf 1071945231127920648) (lf 57727112241189) (lf 57727112241189)) (node (lf 117661167575234) (lf 8781695091172493295628) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810649) (lf 9002956972751445442630) (lf 1810649) (lf 1810649)) (lf 3482023)) (node (node (lf 7449468943) (lf 137449758998554) (lf 7449468943) (lf 7449468943)) (node (lf 7449862223) (lf 8781695092272004923406) (lf 7449862223) (lf 7449862223)) (lf 16175194287) (lf 6346364587667236257808)))) (node (node (node (node (lf 2751602697) (lf 7822131135164449013776) (lf 2751602697) (lf 2751602697)) (node (lf 3288702993) (lf 882796790993436705) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 1107967979624284182) (lf 7583965263) (lf 7583965263)) (lf 132506789224625)) (node (node (lf 114908697059465) (lf 7527109337371195686940) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 7305649318299359805448) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1044943972181000218) (lf 119311441649815) (lf 119311441649815)) (lf 68177976049722)) (node (node (lf 86441664369572614550798358) (lf 9298239963929923944478) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516129) (lf 1044912086343434252) (lf 516129) (lf 516129)) (node (lf 8389369933) (lf 9224254833649393369126) (lf 8389369933) (lf 8389369933)) (lf 3506473)) (node (node (lf 97318121808009) (lf 738678859104550926) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 945833992576516110) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 9076870056433054236754) (lf 136905372803273) (lf 136905372803273)) (lf 878300893047848976))) (node (node (node (lf 3020038157) (lf 6346382606463792283672) (lf 3020038157) (lf 3020038157)) (node (lf 12550856885) (lf 1071972167417741345) (lf 12550856885) (lf 12550856885)) (node (lf 14027399313) (lf 8781397859094644441110) (lf 14027399313) (lf 14027399313)) (lf 68727597867061)) (node (node (lf 1237015) (lf 9298140883638609985564) (lf 1237015) (lf 1237015)) (node (lf 8254890043) (lf 7305793433487435923464) (lf 8254890043) (lf 8254890043)) (node (lf 9076798002144061472918) (lf 1099008059235991578) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792889672121417788)) (node (node (lf 1319065) (lf 8043708259921224646714) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 7748380185467472363532) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 8781713119864653971494) (lf 6376054863) (lf 6376054863)) (lf 3522881)) (node (node (lf 1417261) (lf 738678859641421846) (lf 1417261) (lf 1417261)) (node (lf 737358) (lf 7231871352502177021966) (lf 737358) (lf 737358)) (lf 62129722466349) (lf 878294296917508126))) (node (node (node (lf 918828891648401546) (lf 6715371531134182948888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443187381) (lf 639585915622244360) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610195) (lf 8560235088593331830806) (lf 64327403610195) (lf 64327403610195)) (lf 1135043461982617780)) (node (node (lf 963870386419859607) (lf 8043564129339985739806) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094009373) (lf 8781596009781667708936) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 8781532974780047196196) (lf 14564368585) (lf 14564368585)) (lf 137455464071358)) (node (node (lf 3087335463) (lf 630578716837249032) (lf 3087335463) (lf 3087335463)) (node (lf 112163609419970) (lf 8707754992490189996044) (lf 112163609419970) (lf 112163609419970)) (node (lf 761945) (lf 8781596042767016542276) (lf 761945) (lf 761945)) (lf 3539287)) (node (node (lf 1062952877965025444) (lf 108862456250394) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 990906280989720716) (lf 8560181040999756775438) (lf 990906280989720716) (lf 990906280989720716)) (lf 1080994218401956012) (lf 963877534855512118))) (node (node (node (lf 96217938911371) (lf 8855148809891132719132) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639127) (lf 8559964864919107715080) (lf 12416639127) (lf 12416639127)) (node (lf 16443416773) (lf 945847186716147738) (lf 16443416773) (lf 16443416773)) (lf 66528440393817)) (node (node (lf 33537051025421) (lf 9297996769550045495326) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 8559928838321111941132) (lf 4228309039) (lf 4228309039)) (node (lf 8255135771) (lf 9224317882944665042980) (lf 8255135771) (lf 8255135771)) (lf 3424537)) (node (node (lf 57727649128485) (lf 725157614727577612) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 9224434963340837355532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 8781695123058330501190) (lf 1777825) (lf 1777825)) (lf 3424633)) (node (node (lf 131403519221927) (lf 882795691481792545) (lf 131403519221927) (lf 131403519221927)) (node (lf 61029271330831) (lf 9003074035555431710734) (lf 61029271330831) (lf 61029271330831)) (lf 16040714415) (lf 7526956208386795044880)))) (node (node (node (node (lf 92919001391241) (lf 9297870661063897497616) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 945847186716147745) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 7305649325995941199894) (lf 5436448785) (lf 5436448785)) (lf 16577896691)) (node (node (lf 7674638256168252850316) (lf 8043618171436002656284) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 8781388844198808289288) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 1126008766681628698) (lf 122609976631447) (lf 122609976631447)) (lf 139105067163835)) (node (node (lf 855771900802154638) (lf 7896134297435675148328) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 499745) (lf 1125976880844062732) (lf 499745) (lf 499745)) (node (lf 14832853197) (lf 8781541983078813581350) (lf 14832853197) (lf 14832853197)) (lf 3506479)) (node (node (lf 128104447385737) (lf 891790796242821134) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1107963581577773070) (lf 128106595131529) (lf 128106595131529)) (lf 136355549880520) (lf 878287699444989976))) (node (node (node (lf 86321394720907) (lf 7600761203478323494936) (lf 86321394720907) (lf 86321394720907)) (node (lf 133053390700724) (lf 630578716367486984) (lf 133053390700724) (lf 133053390700724)) (node (lf 49483795300435) (lf 8560172038198548529174) (lf 49483795300435) (lf 49483795300435)) (lf 65978550091828)) (node (node (lf 47832447049751) (lf 8043537107742221467678) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 8781532959386884407304) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901719) (lf 7305658340891777351716) (lf 8120901719) (lf 8120901719)) (lf 139105067245757)) (node (node (lf 3020234789) (lf 8855419042361449857082) (lf 3020234789) (lf 3020234789)) (node (lf 855787295642878112) (lf 9076545758776975998988) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967070927) (lf 9003083055948826001446) (lf 14967070927) (lf 14967070927)) (lf 3490121)) (node (node (lf 7315234853) (lf 1044923634303172630) (lf 7315234853) (lf 7315234853)) (node (lf 7315497029) (lf 8781397854696597929998) (lf 7315497029) (lf 7315497029)) (lf 61579966644268) (lf 878304192522305566))) (node (node (node (lf 43432789811215) (lf 6198817663272125448220) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482917) (lf 7748272096877392019464) (lf 1482917) (lf 1482917)) (node (lf 12544308438262711230546) (lf 747687700647411738) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8054038582)) (node (node (lf 10330573028833030774806) (lf 7896017198347805163550) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 8781695088973470040072) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 7748524313849688014884) (lf 14564270233) (lf 14564270233)) (lf 1056889)) (node (node (lf 100067236446375) (lf 725162012505718792) (lf 100067236446375) (lf 100067236446375)) (node (lf 47834058006599) (lf 9224263826554996965388) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 8781695121958818873412) (lf 729121) (lf 729121)) (lf 3440993)) (node (node (lf 8707709976289488437388) (lf 115457378631706) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9224263827654508593166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856700463) (lf 963882483530252364))) (node (node (node (lf 927837191354318991) (lf 8043537106642709839900) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819292311) (lf 747672307484540936) (lf 12819292311) (lf 12819292311)) (node (lf 65426915254355) (lf 1098969576328445978) (lf 65426915254355) (lf 65426915254355)) (lf 113643749955258445950812216)) (node (node (lf 85837127663781805736280076) (lf 7896134291938117009438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 6051207673089068548108) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 9003074047650059616292) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375389)) (node (node (lf 89462576903014139050622984) (lf 738667307118895116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874309) (lf 6051207674188580175886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 9076861042636729712710) (lf 1925315) (lf 1925315)) (lf 3539321)) (node (node (lf 131403384938639) (lf 891802896977936420) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 9076870019049658892302) (lf 131406606491847) (lf 131406606491847)) (lf 62129856946257) (lf 6346382602065745772560))))))
set_option maxRecDepth 524288 in
private def p28081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ba3afc2a71c011a0e36f86828d031b7c34040ff825a03fa07ec12d01f919fe36f867e8d671b74359408d82620232044c1310111182e370860a81c704bc07140df825e037a06ec12f01b9038609780e08d6b1b7435a46b98dba1ae235bc6dd0d6d181e37086068e7f1d9439f470d8eca1c32008c76f00211d0e3b787428eab1de43aa474f8ef21d3a39dc7790e751ca63c187288eb31e343ac45658ece15923aec7610ac91d6e3af85648e6b1d742b247338eb61592194c73506511b96399832880231b940084ec9868236aa08bc12b022d04660958118811704c4045411b8256046a756c1391d593a9609c8ea49d3b0d1474e4e9185aa3a42744c1311d1139563708e549c67135c7194e4d826a3932725c1331c9538be2178e2e814704e405140a1827202821abc34106ad027e09c809e820f04d408341278266049a091c133024511361a2844c88970d142254449868a1122210c6e108410d561a0835486df0d0c1b7436d86860db2227c345089d11461a28450824b04cc0924e5d86823972028c2eb00a11c4e3bc87129d8f1aa43534e1f8786387a72fc5fb07c217e270fc3b9077a0efc72f87378652159470f87369cbf285c72f8a269d8b17ec2fc472d8e5a0ca239cc3290e721cda208c031011e015a205cc6306e30d0c2018370841b10442b5840a840f081c197820c9d871da438ec78d0e393b060b381589d7f12341b34ebd821601aa40cc06100c6206275dc2b31bad3ae635586969d6f13dc1db4eb5890e1112759c05f00c2235a758c12d0532038a757c01d042e00e472c46438c86160a756c22b013d3aae2a086da9d53151c25743ab84fe091418080d087530ea42ba83aa9d4f10bc28f857a8c131b843044ea5886e027a326c64d1d47149c3624ea1855619243444e9f8456076a74ec62b08a13a6e16d86b69d330d2420d83c89d2f04ac20980631cdb1594736811a86b717441ad4e95898202ec06f4101826200ec28c81009d2704b416b803902013a4636e85130c721ae2747c623068a11c422746ef853a13342b286ef01bd3a360f38de68dc704c414e84cd0dc6022a14dc29b03053a2e3b886f18eca1bc2744c21f084a0222743c343071a0d5a383c7650e0d3a1630f85829d070e340164e818c4a098c121470f86a60f7a375c6eb0e1d39fe2c4829b1bcb37943054e7d858206ca73dc38d005139e609680e30e0203f273bc51b1ceb04b40804e73825e146c73747158ede1c52733c12f1ccd1bde3bc86f68e631cc41944e59825e3962738c6f70ef21bb2392c78d0e4937f609680ed0a6a37f407f46fb8eca1bea737c2db0201394e31b8e528dd31ba409786fb01c539b6384875a9cd71594377c6f70ef21d7a373c6e70ddd1c263c687089cd30d041ad4e6781c61c040804e6584d6198a731c0e501a939861a08e5f88ee0d6a72ec39f06ad1bce37586f28e031c043c186f48edb1b9c3b64e5b8082000a39ec76f0e791c6637587189cb30234371c6ed0dc61bdc0714e578092000a72ac21f084a182a729c2d50d711dd616d851b0d061ae43ba87818f061e0237ec6eb0df91c863c2824f8dc61c841274daf83a236ba728c4a31c91393e2a5857a9c9b148c0834e4b86020492443c5990d190b6616c82d1059a221a16cc88105b22292724c34306e138ce2178e329c8f37f40804e45859a071270ec5651c3a1182721c34509613906182822302ba080a71fc13505c238f617e833e9c470c140ae8e229c770b2471cc62f048138de31085829c6b097c0a64e3386a60e9a718c4350c3938be1a9852507ad1cbe39783289c5b0ffc2bd4e278852389c2bd4e2b84be02ca714c44b089a18b4281435986820d62090c1330241389e1c484089c4b0d0c0014e23851a388631582429c3f1bac3b347778dc61dda6fec5650e021e0c3ae445d8a12117207dcdfd01f51176298845c89771e840014051826a14b4028810688bb12ec21e856508ba38763ae874d8f061d323b1c6e90ec615923a2c4f701e9071628885b703891c6e0238002838b07141e4871b0eca1d1270dc165034538662798cf69c2f05340ea4e158b561762709c2c704fa384631782449c1f16743464e0d8b56175a705c981067d382611482e5028e0752703c35308f138163bc87209c07189c2c14e0185ca08a419f411f8266047a6ffc5ab0b0537f638383290dd21cd26fdc265030e053226dc0ad09b602ca6f0c3411bc137e612f824289b7136c6f94df784be02b26fac3410005137e2d68dcc81d304dc26f80e89be704dc0744df182660c0408f4deb85b637aa6f7c25f04811c9e3c687269bdb16b42c1436b86860daa6f5c6dd0a360ca4080872f1bd31e0c3804de78dc218246f2c3290eda1dbc3994de38dba1b842de4de188de113a6efc34107160daa6eec62b0b051d4e3c687528e8f1e343a34ddb84d2053a6ecc3450005375e0f481b49bab0f841db4dd387da0eda6e8c48706cd373e22d84429b9b18bc2c14dcb8716167a6e4c1eb0361371e3168dbc9b8b05bc0ac4dc1868a37026e1c03100f93706237835a9b7f0ee41da4dbd868a160a6ddc3bf076936e60188db7811e01f26dac26b048936ce1a983d49b630fac2f24daf84be053a6d6c2630ca115fe2bf8dab8062000a6d4c1c30365369e15981b49b4b0acc6d04da387d60d9a6d0c1eb03691086210821d0b1618226cfc3690749) (q (ReplayFast.packedGroup 6 0x19841358ec9048a3aec5c74f018c5e27642d68f59090e3c045928ec9174e3d4e0f48dd702b63d461598db493b305bc0df8dc5028a06cc1358247056608fa0bbcc6313b227540b781bf1b8a05140d8817703653c0623d85ad06de392410e837307c20edc1d984f3087a3b3c63680071e013c967a88f531eba121c7924f539ea216b47ad862f1d323d647a94f5f9e520d627adc62f090e33840df81b11eb207a45aa8ec917ad3d467a88f5b1c9211ec7aece991912003c6334f5b87c2100c1d983bf19a63d3c5e44f518b5a18bc7ac8f511d323d4a7acc1c3078a3d5e7638f5589c60ed27a9cc67162e06fc0d881e91d922e627a8c47b1c920f8420183b709e6319c5cc8f4f837e3d360f481b09e970ddc1b24f49888a0ec41b34f47811e00aa7a2c0e500593d0e229843e9d8f06cc2e082b31d8d3d062798f3f876a3cf62218f3b87723ce62298e689e6f0ee479acf291cd13cce135816702c537be1418dee9e6316b4797c3411b993cb614182408c7f19d431f4f2b87da0eca794c45308813c9e16282429e4b351c64b8f23877e3c8627983b48d7f18842d686a70d9e1afc19f4f1f8b5a3c761a18dcc9e3713840584f1984ce053a78bc69b0b053c5615981b29e2707dc786c18502c13c0e1e88e688c0711d4734437f86fe3c0c3018f0d1e23339424386049e1f0dcc1b24f0d8c063c2e302847b1c920f841db8f0789e631aa302ce9918d5180e0df8de3036606c40f082f30c063bf40f0848709163b5c627460382ca05841358167028a0b2c331847b08fe12141b78e4906e60f842ca8593076e19f4302860309e613944f287369e0733e47818d77090e3a646574f03801e001c6af8adf195e3be61c68ef29da329b40048c1c87e3121c2458c1e86ff3be478185ad1da23a641f88f0b0372070477e81e103fe06d4331826b05e2058c0b3865d0cea19ec33e8c6d171e318c10e8dd30dbe13ac2728f0d1e0e164c1bb837f13fa1cda783c6df1e0d3c3666789f7174a1cdc1f6837b06c13c2e7688efe87e33be47688e991e0616b477f81b903823bf40f081ff036a2e3c4e489cd1e1219d433d867d18da087463083bf07660ed41f883e709ca1cdc17886629e131984135816302ce16542c883730b6e3ac41b64f078c061cdc095813100ca2652768cf03090e122c7838c1f1e12078476881b49e133c0c2438f0709163b5c60f4f0788f63c0c1b78e4906e60f841db83b309e60efc78385b70b26059c2fb81609e0f16b40d881e102ca09ac32f867518da08746304f039e063c160df8efe9e0706fc0d981b105e607846f1847b090e11fc24584851e0616b40b2826b001e197c33a8f05043a0a0c61d4f0585063142781c0070b5a0dbc724816106e60f840b385950b260edc1d981450cea19f4302860309e613941df82cb1e02274439b4f01843a0e345464ef99df2319c2798e99076e11ec24383e11c92338277fc1b11df7078477e4ef9837e06c40f08efb1df23bf673281649df33b5c77c4efb82ca09ac331847b001e001c724836f07c20edc2798c89071a2a1a77cc4870916312a77bce991deb0edc76ac47b1da93bce2798ef19baa0db2777c16702c13bb60ff81609dd706c41d985bf03c2397a774c1e103611af631086bd0d4d3b9e0d885bf1d8b07847624ee188a60d5276bc28302c93b461598e958c5e0a0c1224d3783620bde0b381e102c108761a08e3682f30bdc0bc821d1d29288e33a8660843b34dc2d68a21144611ec243847f090a34741a18e371c920dbc69c83e106e619d42ca858f076e0ecc20e821d09ca39ba0bcc2f702f23b4463e84f3076a110c1dc83bf08a639a46884ed18b5a3b443178ee11dae1102772c2df03b53b5e74c84531dae31fc33a866104d637ba76bc2610caa1aa476b85c09dc7116c2204ee19d320efc6398edd8682160a768c4871dba31d42798ed09dbf0bec74b4edd88f616b41a18e3706de39241b983e1076e0ecc279843d1d9e31fa76dc0e5015d3b661b9836c9daf06dc0a74ed587c23922769c1c3078a1702768c3b508860ee41df84531cd23422767c6750c7616cc2c7417982f2317c2798e99076e11ec24383e11c9232fa766c3c51d973924758c3e107650bde17b8e9918f13a0e1d98e1f86e61cae1dc835685ef11ec2438d1b1c920f846198c78849f0f141d9417982f23a5423d84871a3a39241f08e83076d05e60df81791c3e06ca0bbc2f7051e0b2c12782c30cea1c9c396817704261642127c2cb0586093c3954e1f85662aae1358e1082f306fc0d982b3155605e43314a1d89c637520bcc1bf03660acc243848b02f2083e50e8c2f0c5e0914121827f04ee091c0a2800b000e059c59a8aa704b6039419f8099004d05e624281bf036206cc17983431d62051410781790cbe387c2c482d10b793ac615982471d5f18bc1214c3389e60eda555c62f0cc6121c2458d1b18662aac74dc24704853a6627984449d2b1114741c4f318f539fe1f683669cdf181c729c76d0eb92aae0a28167001e001c6868aab01ca3a0a70fcde30b1219d433d8e1f0b7d391e10e8e7e838b08640e24e45825a391a07dc12d01f538a610c8e449c47108c75746ef825e1bba3bac6dd0ee937f62878dfc9c030a847114deb868a38a23c6c12d1bd51e0e2638eb086b70d041ad4779825e3a523b7c5111d311d9e36e8e9a8ecb1b7c7294761825a) (ReplayFast.packedGroup 6 0x654774816082e7054c1bf8585037e1a3c0b981791d320ecc0d881b30b7e17041798213082e1da20bcc1bf08f6121c2458f0f02f2313c0d882b583c23b5a0bcc1bf0b5a3baa0b9c15306fe0ee479a83b908f6121c7878f311cd2114c64d817189e6110a0a9c17102e605e415a868f02a627c40f585ff1d3206c40da81b90382178c370866304de09b4161872713921cb22ffc47b1d963b320b8c17902a605cc15a89f10bfe0efc4fb89fb03d611ec243847f090a333c1c08cd306de0e540b88a9493e3335c1df8f0707690ad60bc817302a61a3c0df81b10366378c0f581e703c60ad41da85c109e60b444f8866304da0b0c393800f14661cb24f8c179056a0ecc0df83e1036207ac0b9815308f6121c0078e491a950ad60df8179036207ac0f481e1000e05cc0a983c5077e2d2c5e68abf0062023c03e83e1076e13cc646417982e605e465e83bf1e9108562df85bb03821ad20bcc17302a606fc0bc81b11eb60efc10a8d0907d6121c7a14215837e0efc6f182151d3231ca10ac35d077e285c7be847b08fe0e04686836f072a3daa0bcc00f1a2105ce0a9817913e2085415a81730bfe3b361d983eb1ec505ce15a848702e63d8a754c5fd0bc505ce2438a0113fa121423f81eb068e0ee41c08ce11cba2a5c0b8c15702e206c40e081729aef0e341ac4a09853a1cda4fac38706d90ad615a81eb1d3217fc1d983e10bc617f4633860587160db22ffc1eb036216dc7bb85e4856b11ec0f581b103720704787848508fe178c37085fd0bfe16dc5048ea9076908564f88f11042a27c4302421593e22834508847b08fe12147668b2d1d9231ac5d784f303d2375c1da815702b606c415a83c3077a08544eb49f18d1e06fc0d881b303d6079c0f189f1000e35dc74c89f51d3216147bd836506ce0dcc20a872b0b7e17043b4c60905a21da439382c29ef72b2c1cf8f5e9aef06fc00389f1036207ac2438d77159639741dc83b509e6326a6bbc1bf036207ac6bb8f758c5e27624f8c9f11d3227d47b8c38b1d870db41f0872b076527d60df81b103d618bc4ec8cae93e306fc0d881eb03d211ec787862f13b22fbc764800b16dd05f60f781b082f3054c0bc817d197e121c74c8c5e82fb054c0bc8cc71ee20d741a3817d1eea330a0bec153198e3df44fa89f10bfa3b0c7bd81e5070206e40e083b3076a0f94272817c9efb13ac1f783b69ef719ec2c784c308813dc61ae89f513e20d1c23d847f090a3c3c6618f49070317f40f28ec3037207041c04f49876a13cc62f438187860e02761c1ed0bc507962fe81b3036216f42df82f303ca145c1688381877a05f639b875d0cfa1cf42c7859102fa0e020bccf49037e3dec0d981b105e605e42c28f711a3e11147be83b30b7e3cac1f182130c123b0c0f94f7d8e560ec41b9836082f306fc0d885b102f23d6c2d881791d320ee4220845306aa0dcc63a83eb06c13dee7a48f7b1eeb0e2c7ba4f7b837e06c42d881791ee33cdc7adc3b30bbe16fa7abc1bf1ead3d2624584871e9206fc0d982b3041d3d2623d8e4906de0f841c683b709e63b9e0038a7e9d5313944eb815a82ef09c40ad415382ee3b9c7988153036a0acc6dbcaab02b5102e386832882a716b40a9840b038636dc0f481e11d520d941b38e9907c231845c78b0d06f2370c0478a7c9d5316b40a9840b038636dc74c8f1f18c536de0f481e108f6121c7a48b25199e2e9c0188f791d520f846db8a968817054c7ad840a9ed3138c1db4f5b890e3d6a205c1530b5a102c7adc5ad1d323d6c775440b88f611fc242840b1e9a3d2672483e108063de45d24f2983d2056a754c48713fa2804242847f08f6102c0dc81c11ec605ce1e183bd13ae056c0ac81e702e61cda4ebc26f04da1cda205c9fd140217740d88eeb03d20f0c1de8ba70e661d1c1fc83b709e6102a0a9c5ad037e06c40f48eeb1ed20efc74c815313ae3aa47a48c849d530db42018b9293af0dcc4eb83651909275e1ca891f800e2a020a9c5ad037e3bac1dc8f29037e06cc0d885ad1dd60dcc1c5839b02a60f841b089d682a7078421d86590bf23aa42cd866302a63ddc48f4f698b5a06fc77583bd078606c40f48de30bba11ec243847f090a003c7988f711ed20dba7b8ca2d0e661d1c1fc83b709e632127b4c47b1c920e542018f2f800e296a4ebc2b30b5a0f841d983b70772138c27986cd0c5e0e5c1cd86a71cd2149c4eb857a9e1f0e2c1b74ee79e5e3da47738cbf1e1e32f47b6c441069a0d92787cf691e5e3b9c65f8f0f1ebd3b9e2d681bf1dce3dec7a1cf7906ce3422773cf71037e16b47b683e11dce0ee41d88f4306a93dee1f08ee71eef0ec42224f719d320dcc1b28c749ed33cbc0bb8f711ed20db41f08f791eee32f27bcc3bf07653dde7b48f7586da3dce1f08f6c9ed30e541c58f689ee33a64007844108a63dc41ac8c729ee30e541c58f669edf134c3444f6d87660ee4794cf2906a93cbe0bb85ad090e3db465f800f1e5e34227b6c47b06de0e541c58f6b9ece3da6549800919793d9e0078f5d800e2a920bbc5dd0b6205dc0bc4f2586e6114c1ac4f0182da055a0bbc68f0c5e3c944ec8f011eba3a6478f81771e9631827b2c3430b053d7623d84871eba333c1df8f63876a3d862798c629ebb39241f083b7076613cc7adc3bf18c13c0631789d90b5a3d647808e990c5e08746368b0d0cea))) (q (q (ReplayFast.packedGroup 6 0x2f346a58db907c20d9c1db84bf88f6138c0a943c3837e06cc0d882f303c6002c0f481e10566378c31683450b5a3d5c1e183bd139a138c1db83e10bf217ec2de82d1048a09ac331865f02b214dc25f816b0e6e26146d5899a9b6b18b42274aaf837e18b46e083b9076a16fc27185fb089e0d4c231846d0b46167c517c2af0d11276607981e5041e0d8431681bf097a344468485ad03663d641598b330bfe054c395c47b1b6917fe0df81b103c2138c7848f66897b18b422ac46f06ff113c27183b5077239a21b0c585037e06c46f181e106c2355c2ff8a2f1a8a16b40038eeb1572002c1e183bd168a36e41f083b706ce0d8c25e8531070a1cf43ae4361837e06c40f08f311a56001c0f48ad717ca002c1cf8b650e563ac46dc420f83ca0dfc316820f000e0d8422a89d909c613ec27e83b5077211bc1aa844d06e611ec2688365146a2b2c1cc857a93b318b46f04361837e06c40f481e103660acc31685ad1eae3d641dc8361155e138c1db83e11d9e27645e48db9168d3b3e00389d9157536d66da8662955f06fc0d98a29856627360a9847b14510d862d681e10b620d8427183b707c217e44e6862d1c6210d419e8ecf1e5d0d862d6862d0b621a9c35485bd0bf616b40f085f9139a0f841b98153085211ec26883611e223c144c5420f86fe18b40f281bf036207841078d1f08aa001c557846f089e138c1da83b71ba60f141f08bbf1b722cea797c4fb09fa15ea788c62d02a6151c2bd8467089d083e0df81e5036207840d982b306fe18b42d68f571eb2083c6868d091666001c5528f0909c60ec435386a90b7a054c23d865d0b0e0d82784c3b71ba60f846dc8bb6841f16b43168f570772083c4e64f05867a0cdc09a813903ae0162107c5ad0c5a06fc0d981b103c20acc2d8820f0bf217ec71884350d9a16f419e86a90d4e13ec2bd8ecf88c61344226420f86e619641f083b709c61b340a9847b09a20d8425b80b7041d0dfe0f280f306fe354c7ba8d0a86ff06fc07981b106fe16b41a08ecf03d218bc4ec8be11eb236ac5b04ecf9a3206fc0d885ad0b623bac1dc83c5166e0d5c0f0837306c60f841f685f9177638c40488dc29d9728642bd862d0d4e149c2274e978c5a16b47b24e2787160e5455c4d9587160d5a6c5c38d06da0f841d98aab87723a1a51bc2711b8907960f281bf03660acc514caab0cc5287e0038aa8939b11bc1aa437f8c5e0dfa0f2c1bf01e611ec0f28f0f1c920dbc2148393072a3b340d981b1056616b41ff84030bfe18b44e68a190af613ec22485270d4d27360f48f2e8bff342c0f48bc683cb11ec0f28eca88ab34444ec8d5e842b11b473441e588f639241b783e1076e138c1b983bd037e378c23d80f303ca11540a98d8b146e085222ac373068616b4201845508bb18b42c14455837e0ef40d880f308aa07a47ba8be088ab349c50f821588ba3b3a0f2c3e1076e138c0df81b3056606c407981e5042a11441bfc0f31a5627646c542158c5a18846ca41e587c20edc27183430b5a0ffc2018215000e07a40f28bcf071a29920f2c621043a1a9c0f28bc6842b08545148d2d1a2618b422484671c4d0856310821d0d4e342c0f2c6430891054e316845081e707942ff8e9901e6054c10a8f7907c20fac631836d06e60bdc0048c67072a29f210ac1e50bfe3a5c74c80f302a61a3c1bf85851ef23bfc0dc83b509d61394220845508b631ac4e489cd18da16b471b834318c60f8c39a875d0f021db430482149df716b471b41e583ca03cc2ff8e9918c1064e0c9827b02c53a5e2ff8e9903ca0efc0798c608bff17fc24380f31ec617fc67dc47b1d9517fe07981e5090e0efc667847b1c920f846198c6083cb33ec2ff81e508ff0fac1d941e59d2e3a64079847f03ca318a74bccfb01e611fc0f284871ec533ee79b83b901e611fc0f284871cd2318c2298170945b167c509c42b0c3111fe07983470bfe284c23f8e9902a6319c77d8ea8890b0dcc1aa447f890e11fc2428ce113fa28041c08f629427284c5168e9902a617fc07983b307c20db41b98c6705ef17f475482f70b2528b65098f36942b19d47844a1388f639241f083b302a611ec72483e10bfe03cc50985b70bc1284e23d836f06e639241f081b1076e0784279816118ce059c0bc49d599f6284c50a83808bff17fc0798e991e6231aa2ffc15301e60dfc0f284871e6233920f2c38b1e1e0db423d8f7282e716b410e40f382a606fc0b981b103663d6c07983bf03ca3bec159847b090e122c2ff8e95187507960df81b101e63bec0df81b11eb60efc0f08de31efa11ec243847f13aa28b40f28d4693ab0efc724836f02c20f841b98167076e05e42798c8881e706fc0d88f5b078a0ee40f780f31cba3cd423d84871e1e001c52e81ed9d92291a079c1bf03623d6c1dc8f35037e06c47ad81bf036606c40f0816102ce0514165848b08fe121c0058f05068e07b46f18f7d07860ef472289d509e603cc74b83b693ab325c4ea83809e0b07840b0816502ce09ac7828f0788f6198a782c0071c920dbc1f08373071a0edc2798a8702f317f42c9417382a60dfc0b981791e093b360038abe946707dc4f8c18f02c11da60ca839502c2058c1b685f104f61a242d34727832a0e541b6836f005a0ffc26a84b282f306fc23d8487001e05e42ffce4906de0f841ca83b709e6247a0bcc007156e) (ReplayFast.packedGroup 6 0xf0c22f857e8bff386c0af457f8afe18b40df87268aff15fc0df81b11eb60efc1e281eb166634242ff83eb02a611ec7a1457f837e06c47ad83bf078a07bc0f581e103660acc4b4862d176e2ccc4ec8d0d14323d741ca8db90afe3a5c1fe840109223cbc76549d9837e17f400385bd154a1aa44ec445f8786079422f81bf036228343168eff08f611bc2264a0d837e3d6c1e281ef03d6283450ec3eb076e138c0a98a0f88f6368a506cbb91d922cd24eccdb90afe0f847b486a688bf0f0c0f281bf03623d6c1dc81eb08be25a677f847b143a392222fc00708de18b4227844d1aee0d5427d849112d20e1c3a843c383ca06fc0d88f5b077e0f140f781eb03660acc07983c31a162f1c5a280311c4a35141f58ebf1d2a30f21e1c1e5037e06c47ad83c503de03cc1e1845f0e970fac136445f97aa3b245a943c383ca06fc0d88f5b077207ac0f080f307863bfc0b0847b02ce001c787836f06e60e340bc8ad287873a1c50f41e58e96117c4ec8ce5078628340f28cd6941b0d147bc83ed175e281e006800300622cb225fc39f06b107963a5845f13b233941e181e506c22ebc7648b2d03860f1477f84bf0769276622f874b078618b47168cd7141e11bc316844f1306138c1c38ef09333128c728836f085226624ebc1e1036926661b7815307263cba4c1c62d089e11342488f2e8ed30fec4fa47519e5e15ec24d81528e9706fc1e1862d03ca1c9e0d981b1056607840b081671d36051235fc6a706123aaa33ec2a50d1114de1fd838f06d9117e77083c383ca03cc1e18cf11e6233447bc83e11db22c9c22f83e70a6d117e0798f3119a23b645938f7907c2117c29bccdf07da2ea400481ff1b722a6222fc0f319da3cc466885ad077e3bac0e081b9076a3de41f08a03140e0db4724837308f60d4432e8a151dfa142433d867d03c2117c0da8c650ea20aec39c43e786da0e5467c43c387860f9c24bc00f1aad0f9e1e181bf0362001c0f08ad71b160f9c6b6448187da09b21f3c00b04da2d941f083ed1b722f921e1c1bf0cb23cc424083e7092e003c0d982b30c5e3a5412283c31879125e319800f1a8a003c0038e2715720dbc39384970ed10f9e2408f31037e003c6a981b103c20f9a240cf31037e12040078a3103623b6400381e1168a2ae477e816102ca12340b38191031a30f40a280e50512091c19f81030159120679881bf001e35145188d59036606c477f80070566078423d8ab902c239240c8818d07c23da435f4415801e354a1f3c67502ca09ac32f43c384d60f0a1bac5ad1db909be1c6836e84db3a0c1b141e58a6e079450683bf1ef20ed41f084e3090218b41f383ed04da27645d7837306f22a7c0068b2d011e36e401581e102ce055a136c537141a3de41f383ed07c6120431683bf076a138c29981e50b5a3b6476381b903823c24136826f06ea0d1427183bf02a611ec1b28377082a000c018897f13062c3427389d6882b26644ca87371bce14342dd43e7890218b429b8a0d077e0ed42718f790a660f9c0f28ce50b5a3b1c0dc81c11e1228044fe826b04de09b439c874b048a113c15984531bae0d4420a83f89e133c1c0a94481941a14dc1f381e501e633c466f85ad1db22c9c1ba8f7907c6280c50383bf076a14cc7758f09037207044eb84e718c90dd61ba848106c93c261f68ba907c2056c0f08db919f3002454c4a0d87ce079467c8a0d19ae333c76c8b23068a0d84508cdab1749283629b81e507ce3cc46728a0d14220d845d78ec9165a070c1e28ed3036606c41d983b50a1a0b440f183e307d2138c0a9847b0cba0d9433184c913ad3c16227835509c636fa770c5ad1b8d33e60f280f319f2334276cc5ad03860f147754cf983ca03cc7988cf08e9b03c4035453787ce07940798cc1198e32fc31685ad0a6e32f41df8f7907da2e8c1da8f5909c62c842278ec70062114c0db835100120dcc549808f0052029c02945378b5a03cc660862d1db90f9e0f280f30a6e0efc7bc83e1076a138c1f38cf10c5a3b644ec43e78b5a0efc77581c31ef20ed429984e307c203cc1b6837306a2002422985091b6a0f84724847b06da0d0c5038a03164e2a641ca8ced0cba19d433d800308be00c43a68ba907ce1cd229bc53703ca33e2767c46d06b13a5e1b58a1d943a054a67ccecf1d2e335c782836d1ca20e2c1c68c2519f23b8454f4f05941e0f841d983b913993b86138817502b13b3e0798cd101e633c42d68ecf07660f841b68e49071611ec676865d0cea08746794ecf8772365407983c5164e0ee467885ad19da087467986751d9e16dc2dc858f0c760dcc7704ecf836207a47648ba88a6f07940798cc1198e18b429b8cbd1c5b0efc7bc83e106da0ed41b984e313b30d44229844e8d7b11ac227453781e633044f9862d0b5a14dc6618f5916421af44ec83b307c20db47248389070e126c2bd84671e0527664f983b90b6e27641b9858f0cea085466449d986da0ffc4ec46bd81e633044f985ad0a6e330c0d98eeb05660ee436689d907120e1c2bd8f2f0d7a054c664847b155f19d432e49d986aa0db4233846307f615ea4e6c62d08de1134227835509220e1c797453787160d641b6846708c60fec71641e5801e07921e1c48d0cc50d861f68dd3097e0d9a107c46f06b1079607981e5041e0d840df865913b206c40f081e900162abc1e18ecd1696)) (q (ReplayFast.packedGroup 6 0x58c182829f13b93fce15181629fe30ebc1b74fef8a421b1a7f6c48d01913fae0c582a502c501d61128075013d3fa618486d69ab315246ac4fe789e2110a7f2c14f054e052a0cdc265033605327f1c4350c353f860c48fdc9fbf07fc0b24fdd82960b940a643dd884e10321ecc3dd0ae20f62741c54b1d053f6e15680d09fb313c41db4fd7832a0582333ce2d0cce160a7eac2a11fa1033e18380cf0a92049a7e9c3f3076d3f4611482df067d3f3e0c585a49f9b0da42044fcb827204dc0c480269bef04d409b8df69f9304d409b80ae9f8f18c42264fc585d2172c3268e689f8717542eb82e91f8314ac3624fbf885617c4113861a9d4f11bc7348359089a113c1ce853d1d4d196e1b2865b02b13ef633e86671bfd3eee336867c843316d410c4fb989a61a2a7dbc2e505be090a7dac4a50c521132707c2af1c1d0a3e178828f0e5d18de28d87811bd21adc16080fe852f0a5c31b867e843308643034fb18a8e3ec27d9c07f0a92033c18381229f630c2433786d69f5f0bb42e886c69f5b1b1c2d68fab9c6e1b22380c70101bd3ea62a48e4a9f4f138434646458c8a0ba42c185ad0d8d3e96073839d00513e8e1e98356861b0c347d0c60d0bf13e7e28f8525089d37ce2b7810508d602cc05782a91be53e7630685d69dab01ac76a80c89f373e0c4894f9981da22927cbc63108a13e561f98ec69f270f847bc48cb915223ec07589349183218446580ef11813e4604780289f1f1c1c07e4f8d80be0eca7c5c0ff1d121b9c3824f3382ca09140f08da68cc319d42ca8f330cc13e260ba81569f0f06cc2dc86969f0b0b040da4f83928603ac45b4f81894611427bfc4f707693df61e083b29ef718dc2de4f778eee1d6a7bac10b01e93dce2458444817b23bc47080bd10953da60eb80528d631ac439b4f5d87da0d8a7acc3e106c53d5e24384409e9301c400146eb8dd615927a1c14703ad3cde0b781569e4f0f847634f1180623892784c3411e0b16ac6e6469f82ce1a7a77fc5a90b053bf61bb83629de339547458e889dd707ac0ad4ecb89e21112763c3b907653aa63768e9b8dee038a374c6e906513a5e2d58e369d0717dc36d4e2d854a1a2a713c10705ce02c270dc52905c2041a6e1c51d0a0536de17581da9b63089c30c4da5840e082411181629ab30c2c0924cd387120d62661c5fd0b7d2e7633a859096530dcc2d14b1b9b4a090a518c6730cc128b62a58406937f26fc19f4a2983d6055a50fc3f3143b07bc1f7c3ef036128660c58162942b2c6c6d58b9c942316743294a0d84e20562500ce6908a619024fec3e106cd27ee0c4816093e716b422e49dd85ca088419f49d98312052a31ec6a90c7927561f68f78931b263419f496993ba0cfa3a8c6750b2918f633a863c8e5715cc2bc813502720f5402a4727878a0efc59942598c5e0964793422d845a186234fc247029919ee12f819f029916de049858f8c5e079612f81e48aff09ac0ac44c98d62143439b43e5836e06ca1e1c0e500510e06243836485ef10ac1b64293831605820f2c14f048606dc78a41c184c209020dcc69f0ca903ce1b9847b06dd024e04980f30786079417b8381036206d40dc81c10afe3aa41d983b507d60f9427189fd1402333c3168153089e11ec22986630cba0d4417882930992002439c8741070515fe1df85b71b62333a1c0c2f703ca024c1e181e103de0e041d98f5b07c20fac0e18ba7164a333c6dc8009152d0e060f282f7012603cc1e183bf143a333a17bc1e501260f0c17b81b103860e041f7c3b30b6e179217bc1e501260f0c0f783ef07663d6c1f581c305ed0fbe1e281e503de024c07983c307de3b2450e8b2487df28745d3438187d60fcc17bcba71d922c92049c09305ee03cc31683c303ca06d4159838107660f843958e48870306c40e18345077e16dc59185e507e62842049c09303c20594135857f03ca07bc17b80f3068a0f0c1e283bf14222c8a17bc3c303ca0e040d881c307de0ecc75483e107e6181417b43ef83ca0e040d881c3068e024c1ae80f307860ee42db85e507c20fbc1f9860506da39241b9847b05ee163c50a867b042a27521c0c09303c2059413583810aff0ecc22fc3e107cf3c1c72443818cb203cc04981e503c205840b2816703de0f0c2ee85b1078a0e042fe817906e60db41f085e0870318b417b838b1e1e181478284470c5a113c0a9846308da0da433e82f7031e28b217bcbab1d922ca2049c0f30786079404982f7076a138c1c08a2903690e061d983f307c207840f58f5b174632f40e18b211b72002454942f78126079407983c3077e32f44fc81eb036216dc2f283e107de0bdc669899902ee307217bc3bf13ee27ec1ae8380812707941e18093036a0acc17b83b31d520f843028db719850bde0f28093036216dc2f1409383ca03cc31683c303c207ac0f78ba313e60bdc1d983b51eb60f8427181c3089e2c8423384631b86024c3a842f7878a09b67648b2081e70f0c0f280f305ee337c1f58f7904da334217bc3c301e615fc66081e508be33447bc83e106da0f9c1b982f719d9117e0f283c301e61c9c22f438186da0e041b9867b0b1d1c9e0f283c301e615fc66081e102c205940b3826b1e0e3c3c1b78ced06e605e22bfc1e503d60f0c079857f19a23de475483e107ce33b22bfc3c301e607940f5845f9ee23aa467643c383ca) (ReplayFast.packedGroup 6 0x1c7437886832016161c2c48659114e1b6c2ee8607098a04d409c8805026621d42bb85790a7614e408988ab1162022c1b48013075913162b683310cb21b6c2ee81350272201410f813310ea131444581b11d06070c455805f1d111316808805d141a07ca247c135116a1b7c2b983370d8e1b24319813310ea0bd409c88050f6a04a42bc833d0b0a3bec34186190efe22cc10f8739059a0b2c442888f1e86168215cc56d06621a74742904884e704cc09a887505ea04e440290590af20b4413988b5053a133415c84c50b0a123c35484cd053a1b7409a8139100a04cc43a856d02520cc439c83290efe1dcc37d86810cb21b6c2ee85ad20ba379c35388b30c5a17b42f788ab00fe017c4d187791d31131614e84cd0dba04d409c88050ada04a42bc833d06621874459821f084a1ce4194877f0df613143408de70cb2177436d44c58f1604d419e85790c3a22cc05e81330ae6161c45384c50d661adc31a8517115e36cc46544c5826a0cf42bc861d1166161c4538139100a1094266829d0dba04cc43a81290b66232c262856509d3043c06f44c5826a15e42b985131b6622ba15cc56d06621b5c36e81350272201409485790cb20ae42c286810efe1ce4247c2170422087c442888b116617bc11642b98cb202f451d86dd026a04e44028577026604a42bc8573067a187451c88b3043e161c2d98739114e232c3bf867f098a18cc457835308f218ac122866f1d3909ce35485770ada0cec19882730db61b5c34485ad0c421a9a139c2d10dba04cc09a887505ea04e44029059017a04a42bc833d026e196433586691126035c05c8291138e1b2c30c88b3043e1cb43928272817b15b4198868f0dae0ae43358669017a0b04099813701ae15cc19b868f0d8e04e409481350af20cf447888311286227c42d893d12621b7428d82db017e130429c829105f2270435589c50d0a187449f821f084a1cda05ec68f0ada0cc436b86590db215cc19b86c7026604a409b84e909ea13bc15f83131f321b7435680ed063202f447784c10eb61d5424746ad8dba04cc09b80d7027204a409a88691002224444e80b905220be4260848f13821d5c3a986af0dfa1cb4399808701c10afe09981350d590ae62b983370d1e1b1c099813505720afc356c0f101de1a4443d42bf8d1e15b419886d70cb21b6409c813520c20afc356831901da20042128419114217b444c46ad8626133414e8573066e1a3c3638f990dba13bc2748139025204d42bc833d1eee1d8c2c2877d0c3a19fc356873720ae03b4400821f1141415e09c8133101e087c47942bf8ae60cdc34786c71f320c4c2b683310db2177436b865920ae0afa830c133026a23d407688a29f3304cc09a8f98a0af04e409a831901da0bec4008889084a17bc4504319827204cc4078425083223cc2f688ea862704cc09a8137107603b442542bf862a0c4c18c84ef09d204cc09481350af20cf42668f770ec616143be87710c3a19fc355860711e603b445042b98d1e15b419886d90bba1b5c32c8573066e1b1c09c8133025215e419e813720ae187483282b911e220c44a1885b128224fc36e82db053a133410f842520c21bf439c810d01bd0ae609c813302520ae415f905901d62444489881b20c6243a832c139025204d409b889f116e22d4402884111660ae415f90638dba0a74266821f084a1ce4830c77f0ee619fc3558606a0af1a3c2b683310dae196436c8573066e1b1c2c282c120ad417e45a80eb122141762ee8139026a20147388419116617b4455505b81d6146c4895059826604d409b885101d621027bbc6df053a13347bb8680a0af177409c8133025204d409b88f11062250c44f885b12821b7428d829d099a1a043bd877d0eda39c449f85ed126e14ec20c8762a0ab15e419e85990c39414e04586e70dc9102e05c82910816046a7cccf9911ed41464be83c513c5413e142904d8c5609127b4c33d066e04d409c8f689fe3411c7f8504b825a04c409587fd004221aa262c4c50c6a19fa824c6d71df61b6a325c2ab0c961a32823c36f08523922822c10b0181410e176822103a941062d586210d761a9a7e2c1d1203a0f4c2eb8fc50bb140fe22980b29fab0bf40a78fd5029940f61638281048940ee1c585a2a07304e409a8054a06f09840a65035827204dc01450338c4a160a818c37302ce1692817c139026601ea816c6ab0b8140ae09981372053034c4d9470181be1bdc398431186220c4c3808e74a04f0b6c35a50258172257a811c6250481408635186d880eb10b403a501f854e0a7c0b1501d83a2053a80dc4f5088907761ca836c83b3076419a81dca0330a7c0a65017800208bc111807c9ce3087c212860889730a7426680e11ce2022a25ac4b90ad212d280ac341068615bc2b883a4a0271344257501180ba0bec08d500f86820d0c2b58569074940361a0852b0d760f52805c29d0cfd37c6318900d048a37c41808125093e402a806c631060e033c092900b8a861142804c4f50885401e2be900582ca058c120824505fe088c153825d067d400e26b84cf06dd400628285030a7e126c7244fff8ace15c420641cd839e072419f41c7838e073419f4ffd9f663922326c2e90c993fee72485f90b5a3ec27fccfe305ee186a718ce3105ee18727dfc2271f7e3f8c1b6435b86b6195a144c28902c93fde24484409feb)))) (q (q (q (ReplayFast.packedGroup 6 0x21e442f829d0036038a1efc133026e04d441a84cb099a21ac14d887883bf0444099827301e203bc09a81390ffa106416a886e822304e40998111101e077c212841911e60b5447541df87be09cc18981df20c213340998135022221a42878129062a159414e8139101e0054247c6fd01c50c56276827285f33a1436486a685ab15e419e85ed0c31077e1ef813302221efc13982d5062a077c29882f887bf04cc08887bf017a0cdc2b986dd12aa1abc47b4315826604443df82730626130417cc66911dd0a6e2bc833d05350b560998139101e15e419e8425084623cc473829b8b2e18720efc273026604d408888690a1e04e44078313025215e419e87630e6a15943c487171bd21bf40ef88f30c3a41542cb88bb11ce0a6429c41df84e604cc09a811110d2143c09c880f062602f42bb833b066e15e42b985fb043e0a6c31986c90d1a3e642c287670b6616d447488c105aa23b40ef88dd052a39cc29c80350e1e239a0efc133026a21a416d81df006a39da0efc3370af215cc19e81df07be051c1a985a285ab04cc09c880f026a21a419b833d0c721d8446e803503be04ec0a388bb00360a640c1429b826604e4407813510d20cdc2b9902711ee1b2432488dd052a1ab2088c111027204d413980ed10021ecc29a80bd0aee0cec09981290af20cf414d88a10c3213bc2f685e90c8e222444c807f05f23e64108805d083226a44d886dd0d963bec4d78689135a418433b86790d610a6e088813504e603b43d98313017a15dc2b6833b02660cc409b829b05aa0c5483086e90cd2224406b80b9138e1b2c24743158bba04e409a80ed1002222402e8425043e1b8429a83130252133418a87630e661c7c3b8870903e6182480885890172056218ac135066e15cc28688a509921b1a16ac27301da04d4088856d06620b5214dc11104e603b42b6813506620a6c16ac6db0db2196418a906105aa143445284c98d3a0be216ac2730626133414e8139026a03b44008425043e1b84088853502520cdc2b9833d1eee1cdc3b185890efa21f433f86330d923e6416c82d51e86223218ac56d06621b6c09c813501da2004212821f0dc21ecc29a8313067604cc09483370ae60cf409b86e90cd2224406b889d01720a444e084c1138617f44df86850d9227142648f98853704e409a80ed1002109437087b30a6a0c4c09485dd0bea17dc44c805f05f20a6c83086e90cd2224444e80b9098239b214dc4cd05350be609a87b3066e15cc2868509114a226c15cc6430d910a6e09c81351002109410f86e10aee04a42bc87630e6615943b887470de618241fc808b0b0a161c1ae8013075a2252088c139026a09cc07688010f660c4c18a8111021a0bec17c8889112213bc37488a120c2109400a84b884e704cc13988f1057224fc14d82fb09de24b214dc13504e6227c09988f10fb215e419e82b9127e18643238f8305b6146c09b885b05362504266829d09d215e419e8619027220c409988f1025213bc2f6892d126e084429d84190e6d191e19b85731f590ae609b827310b60a6c4a084e9026a227c09c8831026623c409483370ae604547c186c70d921f6415c4115843e133414e82db0c8e045408787008c8f0b6c28d8425043e133414e8737021a1bba14dc4e904e61f6409b885b05360a4439644e984e61f6409988f1017a04d419b85730dba25547c1869d1f550a6e13987530e4a0a6c09b885b026a227c09c8831026623c405e8577067604a419b8573067a0ca439787310de21bec38a87810e2624cc274891d00361e0c49d86470d921a347c185850b2e146c3b38183127e04ec21285b5011a248c01a81de89d309cc3a98725053604e441880bd20aa13a4212893e8ea71f6409988f105f21cb637489308e4b04d4139889f026623c419b857305a60b6c49787251f0513a609b885b026a227c09c8831026623c42bb812906521cbc37d87810e2a24cc70786471276145426384e90e6d1c5637d84cb0a71191e31986471f06146c35a429b827220c410d821f123a415449f42738266416413980eb0f960a6c26084cd121a2444334c5770ada0cec1988669091f4124344429b826609cc075813910361f2c16790590252123c45f801b04360a64396890f0dc2109426282f111c61ba448885891cb20a6410d801b026604d419b833d006a00e446080e303be1be409d87150535131614c84c48e5b04e4099881b025215e419e86190bda13bc480807f11ae106475982f3129e414a247c13304e603ac3e59059091e0a4414e88e30dd22442392c6490d911ba62bb856d066219ac824867c891f0aec24746b38c5e1a9a357c2b90d9113be2bc833d09dd123e13980eb027204cc40d8579067a123c108821f11ae243c277c5ef0c31123e094827301d613bc16787310dee416424780e28d5b005407146358af20cf42cd861c8a73007407144ef82661b8436f890f20aa2442247c273026603ac82c8139002a206a139c135066e15cc09b8273116e1b2424786490c8e02d2262c01b04361ba2247c573066e04d413988b70d9218cc099887505ea04e440290590af20cf445a829d099a123c30e88b3043e109426282cd0596221444784ef10fe006c2c486830ef6098437381df006a0232277c337067a3d0a262c13502722014212821f099a0a7436f86330ada04a419887390e5a0ca43bf87730e12) (ReplayFast.packedGroup 6 0x209c36584b283b703f405e89e302720cdc2bc8573067a25f40ed81c307b64144412411182720cdc2b986c713de1a4441540fd817a012407e83b9027204d48288059036e0154018899300ba06c207ec135017a278c024813901fa06dc0e1897d0222014a07ec0bd009215e42b980fd07b63e3417c899283bf067c0a540fd817a04d40248337067a077c0ed8883124a2484287853505ea0b3c7c6811901fa1c2a0efd039022300c47c689928093012413981df017a278c08886cb0b6e27b2088c69b0d3a15cc19b86c90bf6278c2b68139026a15e419889e70db617f44f086850b3e0a5408881b7038625f471b900d00b10a564f183bf1dba274a088c9e70af20b541798993006240bc395838b145901260248295059e077c05e89e30222279c14b82b90b660b544c982f305f300c4758902e85e704cc19b85790ae60cf41ed81db11890b561f983b2857315b409c8133066e15e419e8913103e233428781db006a3e2c02d83f3081a241a14bc2cf027204cc19e83310b6a06bc0e18913103e236c2878f8b00b60822088c11104e50a5613982950b5a1acc14a81330f7e191a14ac049026623c42878139101e1efc13981df017a278c2b685790ae60cc44f386db052a1a7447b82db0b6623a41d983db07e600d47c542958c4e0cdc2b982f884e715b419886d9026602f44f789e3052a1aac4f5856d066209cc15c87bf052e234215cc56d02660cc434887cb11ae0a5e36b85f51d0909ce09980bd13de278c14a86ab13d615b409c833105721a443e5881b04e61b5c14b8900857304cc05e89ef13c60a5435589eb0ada04e419887bf101e09cc47586d7052f17cc7424295826602f44f189ef0ae60cdc36381df0092254448988f70a1e0b3c14a82bd052d0a6e2788968852f04cc09c881f043e04a4194870701fe00e401d85c0852b04dc09988550f9e0a4414e88e50dd22462139c1e1027204cc1f0829683bf02f40998139066e15e42b9833d03be1b1c4f782730c320a5440f84ef0bda0bcc14b88da852b0cf42bc81330ae60cdc0ef86c7017a27bc139861913c615b419886ab13d60a6c3df8294853715b409983310d221f2c14ac6d70bd23a12139c8f3121e1a4448b41df826602f40ef827309de240c2fb829484e7077c099827311a60b5446c427383be012405e8133026a0cdc2b98137053616b415c82f30f9a245c13986c885e704cc2f687c50c8e241a15cc5ad0d9604cc4a88577067604e409481370d52146c16d86a70c421a2417985ed11d6213c40a82b912090bce16d851b027204cc094813710a623cc40e891505730bcc108829d1f1e0ca214dc1df017a0a562f089e683bf02f40ef83e1027204cc2bc833d052a1864277807f13260a6c40f806111b50a6e09c8133066e15cc364829b00c21e44323429b8f763bea14ac3e1027204cc40e89170d3a0a5446c829780fe0a5a14ac573066e04cc48b86c90f9a04dc09a81e10bc609cc4f341df87c202f409985790ae60cf40ef861913ce243c1d883f311fa264c1ed8031205d077e354811081fb37a407e4049817a04cc09a81390af20cf43fe804910ee186427785ed053501260998135017a278c2bc857303be279c14a887b0b6616d4436886107b601241d983e107e640bc4c94295826604d43d883370ae61abc36341df826a04cc0ef829510f50a6e431807f10de0a5e0308992852b15cc19b86c70b5a1b2409a81330f6204dc139c6450535077e099813510ea21a405e86a90d2227bc088c5ad0d6502f614a85dd062a04d4139811101e204e409980ef0ffa077c43b84250dc21ec409483370ae6132405e8e710ee21d8c286850910f621c436386c90d3a190a05ec273022203c407784c9052a0c5409a813902661ff40ef8877084a087c3708137106a02f42bb833b02520cdc2b9833d0b0a0ae432c86cb0d8e28ec43d850d05a216d439a875b0ec623043c087770d6a18cc3468879053a162414b832910be2194178814710ce0a140d242b98b0a04d409987b1026e20d42bb856d06760cdc2b983310dae1a2c2d68879053a0f7c274850d0a1221ec15c887089d3132409a813902661ff421286e1026e20d40948e9b0eb50f7e09a813902661ff409b801510690a561ef813504e60444078813301de0a544328573066e1b2443d82d10a1a0c5409c87fd03be21dc212821f0dc204dc41a80bd025215e419e84c90e6a1d743c086e70d6e16cc2da886d11820f6c0eb8035028e023400d885e852b0444099827301e203bc09a8573066e1b2443d82d10a1a0c5409c87fd03be21dc212821f0dc21ec409b88350ada04a419882950db61964264875b0e6e1ddc178829710ce1ba443c44c9826a04cc3d88137099220d21efc315026a09cc08880f1027204cc07787fd03be21dc21286e10f6204dc41a80bd025218cc1ef887b0a1a0b4435a87890ec6132626084cd10e619a443c43df826a09cc08880f1026603bc3d883370ae61b1c310869d0b050a6e32180b483bf09cc08880ef01e204cc09a8579067a18640ef85330bda21ba0efc273022203c407783df03be04cc09a87b10af20cf430c864710f60b4428686dd02721ff409b8835017a15dc19d81290ec615943c486fd0d6a18cc14d886b003a132443c90550d1200bc3658972899304cc09b8135106a0a74071429b87be04cc09a81390ffa04dc41a829b0c6a)) (q (ReplayFast.packedGroup 6 0x1b9439783290eda1bec38a88f90202131407c81150e6e416c28c85151196038c48585cb00260d4c18a83af0b0a13a208ac08701be03ac09988bf11f204e440d80490b6215e419e81150c0e0c542cd861b0bda17bc7598900822b016c099808701be03ac2b685790bba0fdc206890081f304a406f82cf0e5e040439c878b0dca1db437381390266021c075881b009216c42b68135066203e40448551007200ec46088cb0ba2173c14d83150d6e045c34785dd0db1040609c8133010e037c075881b059e01242d88135083e109446583150b96173c14d88c1007218da06fc0490fb20b6c06f40fb8b5240ca07cc6e50e6e1b9c07c808881bf04dc42d831b01fe1b7c09c8831026623c43ec8087009204a419b857301be24fc08a8943052a1b1206fc13311e21f64024856d0662037c17d892d0bde03de36c81110db5037e09b885b063603fc26686df01f6037c07b8139106201242d88129026a15e419e845d0b0a186c23c873902021e2c4918039131e01642e5829b0a361ae223cc139106208442f7892c88bb1b7c2d887750d06250c3bf85cd0e72085c491431b81f6037c07b8139106204dc42d80490b6215dc19d81290ea60c6c4a9868d0b0a13a449f88870b2e2474017801b12e10c6e3ec831180920b6e82082f281f704dc42d87d905220a7407d82d38dd203fa06fc13710b61f640248577066e15cc31982db12861b1406f8291053a03ec7de80fe81bf04e441882d31246085c07b813710b604a406f855d0aae133474980ff0e0e1d4c19440df80920cdc2b9863305b6250c36285ab027220c41698923026e216c3ec80870aee04cc09a8e231266037c28c8515119624ec1a9845d08f1037e09c8831026e216c16989231c4624cc01c82170c6603dc09988f1010e15dc0948e931cce1c0c383801b0dee247406f8e0f021a03fc36f832885b704e441882d3124600e410b813710b604cc47880870a360b6c07f84cd053a1e34086831085b718cc09c883105a6248c10b82db127e1b7407b813710b615dc19d81290d1a1d4c4438597123a24cc14c871506510b4e31980f7027220c409b885b026623c404380490aee0cec169829b0dba146c08083210436087c48e893f110e173c07f8935099a107c01d8e751c8a1c0c08786f701bd0406169829b027220c409988f1009215b42bc82db127e173c49a841f00760404373808900b6017402f892d126e17c42064101827220c402482d305360b6c49f85cf126a03dc382810085b71b7407b8139106204dc42d813311e21f6404380490b6215dc19d8129022a03fc34687530b0a39543b9873905af0a4437480fa85a703dc09c8831009217342e8893f126a00ec28c82d30e0a39d2169c1391062109410f80490b6215b42bc86e70eda3a24303805b07e61774206893681ef021c024831b063a0b5c07b82d305b6248c49789430b9a24fc27581391062109409b885b009216c42bb808d1cb21bc426384cd0ee224ec07f860b0b0a192a275c139106204dc00a885a89d3087c2128de489cb04d409c8805113e021c0248217043e22142e6831487bf10947298e5487b70eec0249041026a1ecc17943bb809241040438133026a03bc07887b105e50c560998135116603ac48742f98af20cf430f86851dfe186a179c56d06621b6436b85a91d0903fe04380ff12810a6e0438133026a3e6a07fc133026a417a07dc087026604d449888e101da2242043c049053625f407f85ab010e189c3538111027204d400080fa8223189c6ff4087810e03fc3168049026a16ac353844f08a61aa482089eb026e02b4123864081f7014c2e88054810f0cec2bb804901fe410434489ed066e0cf4198896905e60be44d9848b010e03ec79a89d281f704cc09a804901fe0a6c82089eb12a215dc2b98137068e044423c894510ba252c4848939129222b41dd84cd059e37f2043c331066e04cc09a833b067a25a417982f9136627b42458577009203fc8208689053625f44f58951027215cc09b83d3088a274c23c84e509d604444a58833121224e4456885d0cf219dc17a82cf1cf2391404380fa85f302dc81542f38aee15b42578135009203fc82089ed053625f44f58573026e0bcc23c80ae85e704e409a83d31f4601647438373071607444b189e113960ae633a817b0b290a6e07f85790ae600d414d83d7068218bc14b429b8266012407f904106760cdc19e8331026e0ae414d862d0c4e25a44f682f31e72110423d848b20510bce00689d2857327ac2bb857306820d144e98479078204443ee429b81fe0a5e02485ab0d4e0a562d58f1682230cec19b833d0662114c22d8db512d103fe07f8111052e15b419882950dad0a5e09c813300021f2c3ea879d00f20a5a14ac29503b60122088c29513de01242b683310dae18ac0888efe852f01744c942958ada0cc436c42738c52128422841db8c563bfa07fc56d067a0cc436b80ff209e080a07fc56d06621b5c2b683310db217dc07f85f51bb903fe09c813301fd045e10f860682230cec19b833d06620d1414d40ff800201ea07ec21f084a39ba05ec4cd1411012605e89e3009206fc6fb89ca8093012419b833d1bee075a024c1db006a03f405e8135009215dc2b68139026e01643f7882310521ffc1dc82f50a6a044428782cf01fe1a3c37f87090eb2046408b84f905aa02dc05d843b13ce) (ReplayFast.packedGroup 6 0xa7426686df009216c4094808300c2161404483df11e502262b683310c1a03da030c1330f7e04e44078577025215e419e808911e6186c01d85dd063217bc47587330aca23443a386fd091e01841fc853900260d741d688e6811316c42b68129066203f42ee80f68107021c276805c807715e419e85ed0c3500e602e8087009216c42bb833b027204cc09b808301da03bc407884b0f7e23d401c803b1c1e1a3444388e70b0a23cc72a877105ae1c5201dc05d010e020c076813301de1efc188403980ba021c04180ed026603bc3df804911760b6c043805d010603bc09b813301da212c09c880f0036086c47a87bf009216c42bb833b026a1a243468089017a023401c803b118223a42e4831a817b04cc09c880f067615dc34680890b0a04dc425801b04360a6437686f10dee1dc430588f30b2e03e44734089884a108c479859711cd020e02e8087009216c42bb833b027204d405e83db01121a3404180df0626200406e80ff084a108c4508597112903fe09c8135100221f400d821b01fe022a06ec139026a200443e801b053204cc434833b0aee1a342c285b100b6042c02f8899021e228472a87710df60372087c56d027215e409b85970c1a00bc207895f095a0dba07fc139026a200443e801b04360a6419d85770d1a161437686f10dee1dc430588a10b2e225407cc4cb01c5037e19d857700ba0f6c3468585010e012409c8133026a04dc07887fd106a217c14c821b0036037c43b85970c1a00bc435896f0996108c07c8717030203fc754808a81ff05440998135067a0cc402d81f10416218a07cc135027204cc3fe8423026e20d4265856d0af21bc439f808b0706016c1ae83f5081e21ba06fc133026e04d4043805d01e220d409c87fd003601242d88e550ee2132437d829901c5020e043805d017a0cec2bb83db0d1a161402485b10106383c07c8139026a0c4c40088a101be225207cc33b0aee01741ed868d0b0a021c02485b1027204cc09a813701e21ff441a887710d6037e10f84251caa132c00e87710de21cfc046800d070902f6099813520c203c443c408980ba15dc19d83db0d11020e02e8577067604d404188a307b6221a041c05d010e15dc19d8133026a03c443c83bb110d017604380490aee0cec09c813501be1ed444f880500ba086c10f887f062a020c07f88870b320be434540838092037c02e8087026a227c09c8805043e0c5404184e50536085c44285cf1152145c20f85c506420c9c0998875026e21043da85b10252133404480e10172043c44987630f121d9444782390b05022606f805d09ca0a6c09a8139100a085c4428049010e227c10f83150b9e22a428b841f063a0c9c09988750b6204a437a86f70f021d6c35b853b01f222aa042c10b022639ac0704083826a04e4402821b10fe08444458217110a04dc420833b0af20cf4009801d010a020c453859b035a06ac30d81d103fe25da02ec133026a037c43a8139100a022402d805d00be222c455833d066217dc1044089811204d406f87b500920cdc2b980bd0d1e045617986c4817b04dc09a80df108204e440280150112045409a80df113e04cc43a82f5027220140248577067604a404586f102360a4407f8689017a3a84820888f12aa0b2c1944291826a04e406f8805022a022c3788089113e04cc43a82f5026e210402485770ada04a436f829d09720ca405b80b901760b3416588931162221444784b30b8e08e46de411b826a04e406f8805022a022c378813310ea04dc420811b01fe12e405c80bb112619bc458411b811204d406f889f026621d417a87b5009204a405e811b06520b3444285c70635046e09a80df0f6a012414a8954817b04dc09a80df10821ed414886e91125022609a813301be21d409c88050f6a15b41988089115602f402e888b0bee3a0c36c8627052d02f606f8135011222ac14d80bd0a2622bc09980870a2e232c2a8889f05a21b7408a887505ea04dc4208139100a1ed4094840b11261ba407f829d0dca0ca4373870d0116046c009801d0176229c45883691c65022609a80df053602f428988af0266021c28b88cb0aa2227c16886dd022a21d417a8137108204e440287b50252017c20588930dd203fc14e86e50dce022c044801d006a38bc45340bd826a037c44f829b05a21b7408a813310ea0bd409b8841027220143da812905a603e4455805f0a76102c05e82ce81f31a3c2b68331026a021c06f86d70cb21b642ee87b501f217cc832831b8cca160a169c13501be227c16886dd026621d417a813710821ed402485b102521adc3c5873905220a74167c2d31125045609a80df113e04cc43a82f5026e210409c88050f6a021c02485b10aee04a42b08559083e109420c88cb062a22ac2e785c30b960a6c16c80f90d6e1e2c39c829905220a7443f889301fe166433340f98ada0cc4075c68f0bda1b6206fc08701be045407582bb01f103ae09c8133010e037c075881b009204d437086dd062a244c2e585cd11f6016401d894c822b04e4099808701be03ac40d80490ada04d419882170422087c46088d7062a17142e685ef0db21b6c080c6270d4d03e6099808701be03ac3e5905901f21304266890d0cd203fa07cc133010e037c07587cb20b203e4148829d05a6238a07cc1390266021c06f80eb10360b3c82c80490b6215dc09481350af2))) (q (q (ReplayFast.packedGroup 6 0x198a28ac5fb0bc90d4e1a9860d0999144e35d86548a1f042c76a450d87822ce2285cdcf18d9141e27885068a1305b40ac45079dea3b2a282c4f11b9d13e61608dd689df100c7768353099a166c1b644e99f9613a2276c45b042113ae0ee8395032a13ac0b085f10b4513ae1ca819502c2168c01584391b6113a67f089fb031227640b1814d04420c1480f833e89cf100c0ee42938526062c0a68ff50295139680f89dc899b100c0ff8ffb1fbd0aae32a864f05563ee2265c4f31ded13260068b26898f06fc0d8440188020ff42bd44a7894e100472444c587e635b2260c34f076912e61ff8e48892b0fcc2f240f181e2086a1a9c371080607fc7ef8eed091e0d4c7d9448f86e2100c0ff8fdf1dda3ecc011836c890b33ec2204483872a3bca1dec305040508462458440811b12541b7406b9ba60ecc27384ed077a39fc033806b0906084404686f30ac911e61dc841088bb122474c442d832a3bb210bc3bf076a3db421e821682e3116c0b844239eb236e220fc54d024510660138ea50059103e1608f86881712347a543f784d63f7a1efc2b301e90f6e0f781b486330f8418c43c9891211121a9c22f06a50eee04780268727023c029438587c20c521bcc4891ed90da67718c6c86a705840b282a103590ca62298442864f0ee4242432186f20d8a18ec16f02f62aa218dc225067d0c660f08db8862b12241b3431383fe36e2188c48906c90c3613a816485f314fc6e141d381ca398c6ac80d081e307740ca816102c603c40e942f582de05b453042f389aa1344057803f00510b6e09a813900a50b660ca816285af0bf4169427b84f63f6c0b142d385fe0592168c19102c50416235810501650b3e1fd860f1ff50b3609b81350159074e1b481d306d2169c21585f10c310afe248839306dd074e11385a68397074c0e5833e85770a1412042b183d605da14ec39106d90a6e0f58f3685330b046d0429789220dba14ac49308ca1132148c37707010a3e2718f9684370e541b74217877e0d447bc835f1ed9082e2448ee2838b1b7c72341a9883a07120d3c41d1c51051e165828e8073084c01c411b8542406208bc5ad1c05045623b8358822706a419c81a6821f16a47d0410d8b520c32080c6311bf100de181803681ff136432540fd861e047a07cc4dd1c1d03de1588fa681e3134c7dd40ef8a563eba076c631048903ae318824281c7196c2ca40e189c611ec22840df885a027a06ec60d0b4102f628385670a0902260fb8164810f03947318fa901a102162468364810718ac143824080c31894329405d8a421b12024c221040500f60e8814a8077084c30440398bbe182201bc6a50a821b6200ec56d026604d419880490b62021c02e801d01de03c401c80370aa2154c299886f007621ec16886b70f0e1db401e86d90db616ac080403d826a04e409987fd0bba17b408b8876807704cc09a808700ba007407880ef00921ec414a83370ae6045201cc133026a03bc07887b1066e15cc3478115057d00de043801d057604cc09a80870072017400e80ef026e03c441a84cd02721ff43d886df009216c42b6833100761dcc01e88c1059a085c01b85590a1a142c43d886d0b9621dc30385dd052a1b6201bc78b0b6204cc09481350aca1adc01b887a807b04d409c81330ffa04a401e8565083e109443685cf10ed00f6099813500c100ee01c808700ba00740778133026e04d40788835053a04e43fe86df009204a401e88c100760186286850b10f61744436403b810e04d4099805d003a03c409480390dbe03bc09c87fd026e20d414e803d118213343d880490b6215b4198803b10f6171c2e6887701fa177478b86d8807b0b3410b8738807700e4043805d003a03bc0998137026a03c441a829d099a04e43fe86df009216c409482d10d6e1ce43c4821f042e1d8c43b88c1083e173c4364037826a04e409987fd083e109443685cb10ed007601c808700ba0c4c14e84cd0dbe012409c8129026a018429a80ed10020074450821f084a00dc440803b010a14342858f990ba2225a01dc13500ba021c03080ed0272200400a8312806f0174043806101da0c4c01e808700ba018407681350272200400e88a1084a087c01c8313053a133401d810b01c21be43738037011900f609a8139002a200201dc139026a2004212821f0dc5007609c813500ba021c03080ed100214d401c8313053a133436f80490b6215b40948331017a020c43e803b0aca1d743b186f30dfa1d0c3c4801d1102085c01e88970b96022416c868f0e6e0bec36c85ef1111007605e8139026a2004189829d099a16c419d833d0b9a3e643b2888d028e038c009801d035a166c44a403d827204d440085770af2085c01e808d0792004c00e8347112a166c1d74089817a16c409a85cf0b960b6435b8f9880770174043806101da04d4041887d0272200420c8423113222542cd803a81070124043805d01da02f409c8135100214d401c8313053a133436f856d02520cc40448419113203ac07681350272200409483130a6a02f4044841f112e172c7cc85cf05b2006c10d85b101061adc08687850dee038205ec1350a1a142c7cc85cb112d022600d821b010b02142b286f30115020e09c8135100216c40948559083e225c2e785cb05b23e6439c878b0d6d018602e8133026a21a428787bf0272203c01c80870626) (ReplayFast.packedGroup 6 0x94411382e10291094611382e1066a069c0bf803f00220c1c097813106363904128431b82fe00fc20c40778f1e06a403b80028293069c0bf8149002109460d4824d813e15ac092422782fe00fc29442198446009a0a4c07300da04bc0a441a98fe21fbc0d787f4834f05fc01f8011060e04a417582fb0672046c0ea417f8022050e18380cb009b153c091403f80220c1c01f80cb009a023c08f404d802200fc06583070246004401f80cb05460c1c09481310a8615342a480a5014e040c08f844b067e36ac6dc8799202e1e6c3ce87970442053c21e8793034e1e5201fc12f026200fc04780310f1e000a01fc011060e050c01f804d024a150c2a68003025e1ea43d783b10f5505260a480030f4606bc3d241498f4e000a0a1c011060e04bc098878f024a000c2a1854d008e1fec3fc83b10fed04f617581d481830c1418d404b84560752008c0c1002204f409580a5035219a4175822b0096007c70b4011818204bc0958011014a12ea008c0c10022050c047866882870304008813d014e19a404b8021028606dc095801f004205241aa821902fe089c1a487c30005089e3e3800282ff1f04001413d818204ac09784ba818300440978129026204ac01880c1027a1fb404a806f108e06bc42582e10c9e196a09ec011027a01bc15180951c7e007c07280a5061205fa10cc985037a27da0bfce2102c20a3209ec0c1036e00440188131025605fc17082ef05ce203c40f81af1016039409e8e01037e070c0a4897e827b04ac098880f035e202c4068323063e03940538e01102e201c31c8e91027a1e14702825082ff157c2ad8323063e04c40958107014a029c296852f101a205c409881f0b7218e474887851c0a1d3c1288461027a0d244038025102103060088031025e04c409580c10fda202417585ee81830044018812f0256025403880c105d601440ea8e4d02fe213c42683b110a105fe00f80a5029903060088097006204bc0958845004203040a1c52d07ae029c1ac40c1825604bc4228011006209ac46280c101ca25e41e0835713710046095826b02fe0864008801f0042039405280a70292089c01f81431186231c1268355118a0d244c2800b13ed093621985f5066a027a0a1c12b049a050c09f88b8849b03044da4227843205fc008801f014a05240538021025606a400183410f8e1edc3e087bd027a0d344fb41a98f72000a008c011026204ac10c880902fe0a8c13580e5014a029c0d48e41101606bc40782e11c7e041c113852d102506a60958131101a20240978807029204f44e48995208a26d2008c13102561e44008871b1025069e09e8a02802304ac09881a7101e0b8411b817f054638fc10c80350026029c40b81a910160044113c1310256205c1dc8025031a20441aa8349133607a450b4011825604c4406880906460c7c403813d049a1c8c1a78010835304ac098880d10120c7c0948e41044e201c40e813d069e06a20d3c219006a04c4095880902fe0a8c09481af1016390440380a5014e040c4068817044e04f440e834f034d08660bf82eb043217bc0228669826204ac3c880028ccb28840f489a68bdf156c191831f026204ac7268107014a029c40d852f101a205c40f86390cca203c17e82c90d1e17ba332c6390ab60c8c18f86910bdf1c8435a417f825e04c409587ed02fe0866175804b0cca15c4083417f826204ac09787ed0ac60c94191812900262114334884b035e211c7208305044a082410188430bba054413a833f05de0b9c42a8849027a05fc389876b043217bc4294669825604bc09887ed0f4208dc32d803f000519960258eac8cb7386c05845f5809a17d2119c4390465065e0cb814a8bcb189413085e485f70bac19f82290456009a08cc2fb0231193e14f8e3c8c971894802464983ea3c32323d0410a821474280427984f20954120428983fa0a22294c0ad016214a408346458c4a090a1d0c51d0a8215ea04ec09d03420e8401746438c8613cc27b8d5c8c87324c2788c868c83190463884f118c9190627b8e188c6f096c11e46358c6a34c427b8c768c6b13c42798c82889f18c422740d79f6a129414380830152035a30ec2550c0d183e6128d01091a339220fc27704aa08f203ec079083e01f2303c631048117de29781068beb14b408345ed81ca034a119c233013d17a6091807e8bcb3f5412145df8c46113a113c305044e0cfa2e8c60d05db175c2e982ed1d451736311846d0899172e1e083b4871f13c434942a5853e0a9432842f7871e0bdc2cf45c9856609122e3c53b1dbd0bce26782f2882f18a415d4039882e00e2266c3ed06290b3e2668eed059e08c471845c5872a16922dac4350459134e0ee821b072a06542a285a509a612ca247c1dd072a065424745b387d60d8a28ac5150a61169e35d8e148b3318342cf4597890e3b8a298c3630a62055a2cac6a9036e1762289c6210a2516260df81b28ac305340a78187038d0a2e14581fb02c90306095812f018110c621885608b0f059c2d145658b4a158611886188abb062c0a6455989ea373a2abc19f0079154e2448da2898313cc26084428aa30fac619453987d63742247c16100ea00aa050c22f01410ebe2a386d4859f100c1b88fdf03fe123c1b684d1059e0eba29ac261203914ce30685a28a63059c594451b80122a8228cc02d005208bc0d245178916)) (q (ReplayFast.packedGroup 6 0xcdc19e8331026e0bec005800712b20c7c73d9035131a0b9c1c142fb85b60cec09c8337067a0cc409b8e0b000a259c73d838305b60c7c5028055206a0b9e1b9831085b715e42b9844b07ae0f5417d82db05cd11d63168dfe88c318c423882630ca9112e2308139026a0bec02c844b130d11860068461064704e409a832288c3003c230444b8016112a230cdf71301112e6fb89f8887b06f40d8432585f60cf419885ad064a082216dc00105b510862d5821c883317f4493405581a610644bd8055046604e409a82fb00b215e42b989b307723c844de831f07aa16ac11580010b0510660698df7001626da1fcc37306b10c5e2bb85731c0d005600a831703e225ba1dec16f02890e0e4c5800b13fd0d7e1f98c3281a7034c00e8133026e03441a6c23705990c5e09c8133062d034e2b6857301a61402192c03105b5089e13582b301d9015609c813505b6089c02a40d3826604d409b80d286470bec02c431f826a04dc23780ae863707a40ab401983de179a00ac139026e0064410801510ad006609c81370032005c3f9425187da094451a401b826604dc42c88d30036409218bc92b105a017c46742fb9bee0bea00dc139026e2164417801b12350bee113833d066e07540eb8139026a015400082e7846616ac115858284a30fac1f989a081a7034c22380ae846715b42b985030465093619d833d0bfd08ce00e833706620b22115c56d066e15cc198862f0c6213fc164801c844f06dc1dc81b305663d5400e421983e63c0c669857a83e711cc23a857a838318ac12041af855e06a611481aa834f0c0c16441838c4a07020c0c545096505fe26c8f1a80c311dc030414982560594185833e80eb01d4017414389ba19f2098c5411f2d04be7cb844f099e151425b412d850a04ae0b1822302c904a60c6812783ea0582090c1f702c208c47fd40df85c60b22067c6db1d56151c7cb40c7872200aa051c62b0575025e2688d9e80e308bc0514067899e149c2bd4065860e0354090403f858a3aba01dc0391ae613dc64a403989e613c464f4011807e050c01d8011025a04c409587fd0f6200e40378002807304b4008812b007e04c43fe801f10be00ec04b809520961ec402d85630abe0c9419185550026218c01c8877018e1d2403380710cb2037c0b08065019d037e3d8805b07061d0438c818103d60fe406740678546161409780670c3621cc43785dd06be0fe2038c12b025a004401d81310ffa1ec403880cf9e9221ba038c0c70e920044096812b10c600fc09887fd003e217c01d904b00b6158c2af8325064615540098161019e1dec340887900e21d0438c818103d60fe4335806480e30e0c038835f0cda21ca067c73d070601c41af866f10e5031e095812d0022004c01f803b209604c43fe801f10be158c2af83230eee1cec063886f02c201c432c866b10f2163434040c7825a04ac3d881311e921ff2033c7b10b0a1634033407180ca0e0c2c2858d10f21384716406585460d741af8873019a135425b84b5051a14f417e844f015203aa01cc12d0256218c3d881310ffa158c2af83250646162c01c818103d61824001807100ca21ba03bc3c11efd00e62c587170e261cfc3b58383007210841ae886f0bba28b201dc03f0022158c192812d026204ac009803b02521ff4825801f0466217c43b858b00ee21bc06f80750456218c43080c70e261dac210860b03de070c4ba40c7864a0c8c0c0818303d206f44ba40778b1604c4095812d0ffa158c2af832506460c2403280390842218c2ee82250411019618482a30ee21dcc39f8719070606041af815110e60334337828c807700fc032803b060e032c2a681268077019401f8011025a04c409587fd0f62412c00f809b0132217c01d85850b16163443b806790f2186c27085eb0ccd00ee0968011025600fc09887fd003e217c04c8021209601941f0801300ce05441de886303d207ac4d289ab0b461834332803b13363b1c72e403b825a04ac3d881310ffa0c94191803b0e26060c0df817e807726ac4d2812d02560f842b1876b007621dc3068f790cc9019e096812b10be158c2af83250646060438887170e261c7439f876b07060d74106812d0256217c1f08325062e04c42ee842110ee17c4431806703e5019601f8011025a04c40958149019e00841b6814900ca04b40958011007e01dc4378873019a031a097c5850b1a21e43368fb8818f04ac097826b07da031c4c8417f9cb62182032c03f00ee0192067c7fd019e200a0a4c47b1c9200fc008812d025604a4825886f06be01964cf803f02620044095812d0ffa007c03281e103d2058450d4129807e01de18380cb023d00fe008803f025a04bc0958835060e04c43f5879f000601dc41b822b0082093203bc12f025a00440958835007e04c43f58077086e04a404f8225107206bc41d854f1c9504a6096812f026200443f5879f025620d401f8003060e010c092883d0a86153442083b1107d01de097812d00221e7c0958835007e000c09887eb005a08bc7208839035e20ec725856b0a86153404f8841107e010c1d8883c807f0044096812f025620d409887eb00da1e7c001401180220c1c01f807705ce04a414f833f029202540928567020d05260bf801105ce04bc0988237060e04a414f833f04320bec0d4407782fe00440978131034e089c170825100ee) (ReplayFast.packedGroup 6 0x5342428c31020a36ac5c083bf1e56287c6178c371c4a011405980ad200600941b7836d09360fea242c00f1836053c0068b010cee36ac5c083bf1e5630bc7128485008a40fa33bc34518620d0461684c1180d19be018808f00f9034e0cf839f01a519ae2788dd28aef0d143148efe813f0e747d280e7013e0634016441b883614442bb44c38a22130c3ae87430edd19a631882830ca6090207fc4d901fe38b412046678c0e194e25580ec8bbf11b42ef41af84d2376c81b81af0ca512ae16e82d7025612aa332c25b007d119e24d8467027112ae80f8136888f188c350844689331264255813883030dbc0c0836c8c9718c422a464981ca0342322ce6301ca17cc2a1901306b118761ff83fa8ad30b2411e45258a4a04e22b0c26301050c26131902283fb097c31581fd04be388215dc2631d761912051c0a3057637ec12f8567029e0b4c0c2827d050607346db84da8577028c145cdfb04be0cdc13e82d284cf040c26d42118c6207920fec3250481028e007800914fa07f410880a3001e15540188009152e29641f6826714f90846108800f0012028c2aa8a7d006229641458e4907c2099e7bc82668517128c6f98561153e0fcc0f783ef04cf3adc54e844b1545084600780090146155453e803114b20d1c54d8211152e099c23d84a314da042c064826b02c604ac30e81ac84cf3fc42b7856908ca37aa108c00f0012028c2aa80310c962962105c10b0e89028e004800f014629f4001834503fb130454c40a3801207f4184845b1c4a099c10580a304222b3a105c30904ce082c0fe40a384be028a133c665061238940fe845b057600245398009052629dc1bb8f571eba29ec52a828b0c92099a332c0030b0237ba133cdfb04cd0c2600483091bb2196e53a864f9bf6097c14182d28c730d146d543099bb20c222aec53d0a050c267128009158a097c051855d15b6102c56941fd8c9e09a415d8ddb03a206dc19b86391c4a00240fe830902fa275457243099592287c56541fd83fa0c240b2464f801218e4149800315c20d0c566864b87da3bf231ccdd90576002400a8a6515b20a4c7888ae1159a19246fd837707022bac1458267866e099c09b461f87da287215dc00d00123894523829314960ddc0018581068a29241c08a5104be0aea0ccc137038e06640a5460b851a061409b4609865e09f40d545ff87da3b1c734406f832a01ba2f9c62b04f2028c142812d048a15b40b2451d89420c0e22882cb889a3924823853f0a3a400c09c42c39c92152c18185f32041051e16581470e520b0a267c53f084e04e2258c4dd0d1110ce10d84bf1d0e077426785250a8a12c409c4225871612841b7406f82c20d041cf8e5d005610cc001806f0086089219ac1f502bd0cae1e98e5c84070cac19a82028bef400c1ac45f58c4a195432285cf8b9e02ca11cc23704721afa2f8c36d1c920e2425481388bdf0ab40d543a581ca00b40138437074917ae23d86608bcb389c05745d7878a40b2026c30f0099173e17185f68b7308c4150813681d30084074420986560cd41044225844a027a2cdc5d32086175a2c6cdcb20760abc7b78f0e8b170bf418b408b9ce23a2c0454015802a060a2bdc62308e211322bcc2310b363f8a2bbc4c306923872217c39b06b1087e10f8b0d038631a2212c525085e04e2045c425011515ce2b98ce303862c922b9c1bf037a2d5a07cc59d01f21a2c30f86548adb0b7417f8136867f0a0c19f42d3829e053411e82d3062d159e0b08163029a052c19ec3050679158e80f828304b6052406845618a6e0afc09c849b0971157e0e18ed30ab71a440d94555801200345204447888e1952257c549095d153e6178c39090e30c22a1c54901a212d21fdc3fb027114be1e98e6880cb019409245278452175227fc1bd1671087e0de81bf1631022e10f808a89cb14fc72444e181ca02b402282eb0a5113560008dec859b394425182cd05f112ee2a185491f2d06460c68191026d12c6213839706ad0be622682f908a10dfe311846d06fd11d658f80311741112e1a2847488030e5401543a186660a9c2944383899e12ba1a8c643076d0d361bb8350802b00542f2433f802a192a19ec01509c9030600a80c083e700540f94067802a019a10cc01504310cee00a83a0829300540a44337802a1582149c01505250cc600a8400839700540e541c7802a071a0e6c01503990c9600a8fd486470054803431f802a3a9a18bc0151fa10bee00a89dc85b700544e642cd802a2662128c0151305093600a8f2e84670054727422b802a1d7a09cc0150af504de00a833e826b13c41da4133850e4132069c14b06ae173c2d14055839208c40a5401d8682045a00dc3eb1d6d005600d801d069a0bec6fb82db02720c8c119822b002a0d0409b8e39063e3f24131831700520934192858280370b6c2b68573063e140200ac2db063e15b42b9813502720bec19e83231bee140400e833100aa016c10180d3067615e409b82cd015e098c11b83170052068c19b840d026607a400a801b06da094219bc2db1e6208ca02acdf705f60b6c09c832307a6015406985770ada0cdc2b9833d026e0e0c4cb89a9000e0c7c4ae89a31cf62684258848903ae06fc4c9850109e624a21c1cdf705f60b6c19183d300623da2099c0550266273c51283f3021607bc46942fb9bee0b6c02a833b0272))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc12282b3036a0e040f58373073a3232377cc6118c60da639f848706d21bbc289473d8eb61cf23aec3731e8d1d6e00787548eb3024c651475788f63e5a3aacc650ea7112c39f474f8e5e2e4a3a6ca7d180a11ec7314749812631ea3a3cdab162d1d163a183430e8a18bc6ff87348e8b1cec007873e8e8731bc3a0c00f19211cfe0498c688e7b321c22587348e770d0c7824739812632d239bc1bf1b911cd60498c8a81a303446ac80d486b702842d48fc480a301440a7428584d2376c23b835a847f122418883731ebd04b6142862b0682058c0968d8b1bba06b4199901f052e08fa382c4870e091b8e70986e28e4706541ca853288bf05840b181e104d6117c2f341438a66050c06e46ef88a63d5a351c2691bb604540128050895b40b435583b914010976256825c8787039423b82630161014623b80511cd1011e1a082631d0211dc05982e11cd2011c00140998132068401341a5878606947a2463384be18ca329c3c31e8a194c0d2c22f05420692329ce251cc61924254806c8c17039414644cf8666136a01bcf971f8e03b42a080370d96370a06bcf971f8e194c06b86cb0e4511261b2903102b1027624987030d6e039404e42978d46069a10ac449042a0a5c2678e488a6f128424d849108da0aac38a813884b3096409b433186620db2234c6310597128c1658f80864b1bbc29b846884c3181c19280ea8307098431281830ca21824141860b05c6090a37ac60701d60bf414682a1054600b2338c6290a3918ce270814e87f30e741f58c6a873b1664339865c81ef03dc7658ee3088231c4630845307f20e7207bc47b0912301439a80f71cc629f207bc4890e6a301423d86330b0a0df41b185b307c20fb46358b8f1fbe035462f80f70dea15f43384735850e3012399c48714450e761ce8c61068216cc1c08c6b022e31ba1cec45b08860d361a683b11df90a7609c861d05390e661ce83988e630ee423f472f9b562c42296c4ab0481149621385248233018c08c40478a5a011c083418f826e063c146417f865a1cbc17e81c1204605fa397c32d1c423a040bf472d80162d62198c49106611cae2a586d48e530fb45cf41799986387c0bc4725872204e2391c4bb1b851c860e886c88e3f06b41968da48e172aa4569816f153108ce214823289af18c4181446789ae13447e3436b8afa17e217cc46702a60be41b546c781de1c2c363471d97d61aac5f3444988da188c22442f185e22d8c0de8cee85e3070c178471b84523b9238cc10900fd1c5e19889f502710aae31182ab0a56085238ac38706b11c4e3138edc87330e6409c471187163b3a27dc62d09f61af2387c2551edd1c360f08fd68e170ba40a743cb87960e641ab47098c463bfa383cf3d1e411c162208f2507011c0e3168139049a127c22846fd85821bf2380c62908a914661c68d770152146237fc00f001229b237ec4f50d3119e6315867904891bee12282dd0481132600784c88deb3e2476286f48df31be4005800515291be6591800714891bde0078cf88deb05d42c946f3838606fc5914185830a061c09b46f1868236ac2fa40f38ea203cc51146ef8c4a0c8c519827504fa04dc12b824305c61952376cd1709e2342a065c0cb00f11ba60df814489b313647e346e58dca00b21ebc42707ad0c6e0b7831a824b00444ab406d81ca0f0c016822f00da069419681248dcf07a47c446e581ce0602234c46902711b8e12b803e8beb098c2fa4335890e406a0c6c18d06691b861f68dd08dbf122406443a5852a0e9236ec3cd06a918f6123863d04711b6e1a18e428db32fec1f68d8082bb0a840ae458b85fe0b7c2c5822b1c751ac619786b08d9316a47ce43e583220582029c3e500a51afe33a865e807f00fc71c8275026d1ae61f58ebe8d6f199409b825504ee38e235ac2c107b51ace1608f74852f0e2414b46b1845e01f2046c38901191abe1568ff283e707cc09c83d106a91ab60038a7087f7070c1fd46a9860201e205ac3b91e41014602880b488631694218859e8acb15942cf46918d521a445db46a983d207bc68845eb9c920dcc2f546518ca2195426c8e2c892b07c424a40e386fa05d407146a78a8a3f320d1caf5037a2ea20aec22302ba068a323c6470a25027e2ba809e8c170a8430545f7871217da2e8c5a90ba117662ec814e8c130cb430445f588ee17d22aac00f0aa91a961348324812f10a404b406184c601822c5c2a10b1515e6201836c899f147c267442589ae1092050cfa307a6074401e901d0af238342ec4023886e008c05046a19f7e05822ecc14b1cd20d5c32685db0bb216a42bc469d8506035234dc3e909851a4e0f08f848d2307ac5e6468d86ee1a2e0b787508d0b2fbc5d78bbf171628dc5ff42f1837e2c9a0a3c2f1028d153e2a786851a46122469746858916123468c417f82fe1a220a9c24d02a51a0e17f82fa8d03147c280856b07ad144e131851280330fd400c467f89420daa329c0370265105e20b82850ca519e636581a6858714f425b856f0a0509761a1862b02660b0c2c1425784ae097409b417783e205da242c3f30e9a3f4a1fdc3c51985010e33b8dab170201146168d8b185e0fec7ae837306ae010c1ac43fb8cee000a021ce570086053c056c0a9005101160068b01001e306c0228daf186901160078c1b04be003c60d800d160200245378677029e) (q (ReplayFast.packedGroup 6 0x2453e8f9303b90446088859881af129406b411181c60b2c088834513e6003c644829b19190446630811118d20efc28e8c63068a27cc23f8c6a8a3b189c28e4111868a0442165c2cb0b3114560f583eb0a290b2e07185df068a27cc38a844b05951c5600780fa8c7705b451445df98c2112c63483bf068a27cc63585df08fe318a2efc4a104360af22ccc755190d1526651873719490b2e0078c8a81f71cdc64640e381f6038c1658c770a92320c64085990dde31d22cccc5f0b863b9a2a4c0e301f6320478487488763362c53f417387161d92071c17301c632ec63780fb06820ec465882c31952001c54785c3193a37141358673182e14ce2448eca8763192c65480070a122a3a1d6ce69077204d2071c17301c60ec407d8341075a011c29980070a92177c31d8a0d087605641358673181e30542cc8c0a8ce7000c3248e6300da1344257463b82de1bbc64b45df95062a345438599890e2aba2a4c3411522327c6598381146e0dcc60c81a5800601b60d2806c8a670ec41d680fb02e6038c29985490b32170e1c687648b33002c3ab4549952232cc1c68653146e3062299c007076110fe09a8f3b1fcd0eb607183b102e603ec7b88007075a13c4284843f150514263b684be89270d642cc853308e628ba1d6c705193d038e1d880fb02e61424071834105863284653816f0ea228341b98c0d1d8632540ac837d04d62a14001806d8c92398c2a4806c85870aac318846f1bc23f1c1618493093e140c2b88f9f0a460d5476d83ac855718c46e0846f1bc23e7c7e3849b0a05038e07d8173076214242e182ab194232540b7815901c609c454283c31819170e10a8d8b0b77001c54245098e2a14243258ca70b86328c3558007150a0e7c25f8e5d08a60ee431d85bb0b9b19cc2fd859e8b87001c542832b0b0f002c58a45099ee21c541a08625206617340038a85073e39741dc85091946156e2ad83b48a1314242e185868a133bfc28445cd8c4a11b42ef85cd097e14f423d85031f3e0d541b9800706ca2a0a38ac64b19550ec60b980fb18e20ec4278850718c610fe24383811e4a10fa300c3411dfd0aae23685cd0bbe0aac2ae43b198ca0b2e32580fa82e703ec1a082cb0e2a05cc658800b163a36ac18d8b9e82e71c5416580fb076205cc29b875f02de1d4450683730c02024c608831b001603945cd8f9116310ec678480fa82e70d040b98e970c02362c1d84771800e2a1a38ac2cb01f61c547b88c9d09022e7c005876f9d922c7238ac0fb1e123dc41a084df0763024c1d84601800e024c5444537812632da284ca2919490ec664c81c519690e7638a8250859703ec6378f090e7d085629b821482ab0d046ff40fb873a03ec6488c9318c231cc165850919120ec4278816f06861d941b987510b26323c3128155191a3bfc645831b0edd055631289d10bfa1a6430082b3048a09ac0aa4509992632440038a810e9a0ec63778c84859703ec6488c73073a318464382cb190a31cc6438c61068a324c318850919161dc42718f9708f60d9c1d8855b837e156c2e047719ba61dbe5c983b50e8b0f1439745099dfe071464642cb8a1232240b78a0d18120b2c251836f0c460dcc3a88c8e8a1311a460482710a12138c7838f968a1311a460482710a122a046ea81dc81f703ec3a2476d88a63f9a3b3c1e102b503ee00780fa8ecb06ec1b74757950e28fc788831b14ad1d3610d81bb88f63b2a07dc39d037610ec638864101f6318c377c4871d9503ee1a18dcf18da36ec63485cb161a3c445c78fd301f631aa0ddc1bb0e891a3622782c31f8d191e6e28a86857b002453e41bb873a06ec3b2800f057a09ac63283451e522e3c6d5800d16190af6323800f18ca31c463483451b76157c58682bd18c627543ab42bd857a3c447948b8e8c8f003c6328c670d1a318c1bb8f4b01c602143a641bb873a191c0dd87648cbf0d143b341bb83761d541358345001e31c46348f291b76178e2af8757161906ee135876d1dd61bbc652415583d6372432f85e3036a06ec0aa476d801e0d141358eeb0ed71d9c63546478c8e1d923b3c6311dfd1d960078c5e8c8f191c3aa834501da18c41598f530366087c00787568ec736ac5cd47579b562e3a323c6470eab003c6324647801e191a377c15901bb059c06e86730cbd191e31883450c8d1a3631883430c8f3bfc32342bd84e211a460241c583d60fac2f341bb83760af40e2464798d607ac6d380ec87f3138c3ab439d873a0fe43238c7318c21944644464787f20e74346864707f20e74007826b18ce1bbc1a1809318d23a5c35f8c6c8c8f0fe41ce86470d1b31bc6588c810ca309ac6e2464787f20e743aa86470eaa09ac34686510e911a362d5868d1b8e31da346c5ab0d1a373239ecb951b562c4a346c343068a328464a868d194d191e323874904d619460498dc51959191e31086bb1d2e19441a282370c8d0fe61ce873d07f2324439a8c73192209ac2d5862f1eca32142438a3108910fe63a2800f012631a439d8c63090e0e041b3837307f11cf639e874286630cc41b7439d873a1d0a3a2c00f18dd0e763a2839d0ec3317c0078c728ebf024c656439d8e7a0e74377862f001e32246428487048a0acc0da831b0016001c0f08b9316222a044fe8db88ddf3184633829118c50e7639e86ef073a1bbc3adc00f0e690e760078c85090e) (ReplayFast.packedGroup 6 0x141c64943018e761cd2173c4f11fa50b2e31b8136857f06dc77442bd817e31846318c6f057a31a41df85b7026a31c215ec343087600dc78286410a1618947b2833f0646301414bc26b0a2d02fe2cc80bf082e00da05fc0bf0b31087e31782830a5a3a5205fc0bf0e8503ee334868c81e307bc071c3f30bcd02fe07180bf006e087c07d8c611926322c0788c85068a19a4604848d1cfe2e4c3a2855a81e300dc64484d70cce11ec1358a2301e2323a10fc0bf006e03ec64480df190a087c3348c08843f0d1424686b91cfe32345c987091fbe323c1358a2281f700dc05f800f01f505fe12d8103020a0a7426d40fb98c2319c3348c0501be102c63140e38e86112c3ad873e817f02fc071817f017e00dc07d8c85043e322c26381e11fae247a10fcc91068a18c43348eff18121ae4646417f817e05fc07141c1848e08f20bfc0bf02fe1d020d3c1950b8905fe06f803681f7003c05f40f19d1e1184290900081c7003c64340bf806e318463280bf01c603c463180fb18d6197c63483bf00123cac53e842d171d03ee1f585e7064207847eb8a7c81e300dc63080fb01e2028a07dc3450ed600dc6308c6f08be065415e40e398ca0d1401b86230b06038c63180fb18d20efc0048f2b14fa2e3c21685ae81f731bc1a2870918d619a435c8c0481c70d14311858318de00dc0718c6b08be065405140e38c460c0c24d82bf0649037e26b866708f6399205fc75318dd00de01b80e3017e03ec06f4147865239a207dc43f190503de1f58fd881c700dc0718627017e055463d80df18be06fc07b8c75000e131c0d98a7f03c20acc0998c0709120c540058e7f07c22c3c6dc8b9081ef00dc62f80bf000e0ec206fc03701c602fc3808c76817f1d8401bc1c101f600dc07180bf0a92037c315814701ee05bc315815904d6091437d81a681ef318c07b8c6c828f0d0464b8cb309e20b2c1db83b50c020fb46568b99078a1d1a06fc62b02aa0d0408b8147043e05bc0ab800b03d60cec24a406188ee01841318e8102fe037c32a427388ee14bc2fa41b988ee098c0dc8e80843f318c6348c6b03d605d61f583ee828f319c6568737195d02fe01b8d8b01c618ac0e080fb006e044c05f81750ee2051c0038a910c8e13c42e4417598ce318c07b804718d902fe21d81750ee2087c05e825d02de001c5488a6b0c8e13c422280bf009a22fa10fc771028f18ac0aa868f000e25944b08147151105d6315843b18ce29f40ba821f0c8231c42e48158843f055c0f58f1f18d5070607d803701c618ac1a781c104e60a5c6508ca702de0b9c655821f02b2328c13586ab048a0acc34a42e793be276c315868f02aa051c651429781f6038c315803706820a5c173816f05360c042bf862b0df619e2180c00b06362852173cc9708de3784226847b093a0d9428183731f3e0d5214bc0e30c5603ec01b834102aa0b9c14b83010d960cee34789e513d2051a180c6cb195d0b9e31581550e6e0a6c6564297822e32d2139c62b06fe087c6518f4f0de22e5a0e0c0e3006e03ec1a7862b04e632840b7815904d609e400381c10a322a12139c4a104e63f1c271846306760e1c6ea867e82e7174473440fb81f600dc07182970a9205cc1a0862b1ee20b9c0ed83010682001c7a9834d0a1229ac2998a82869b002c28e4301810604cc14382dd05660b2400383010c922a345488a8909e23ae2173c1731ee218ac1a6808302660a1c16e82b305920c0432480071b422a2a0b9c43b18e21904636817318c60d0428a8c6b03b631a475c83b505660ee40998c0505ce0d5a2a4c047006d0a5e2a48f710c560d0408b8297069b0d041a68f53001608fc39e42978cca0d046ee82970265152631581550682045c6358c6903d60fbc28a83e10c0a318a07dc0e3006e0d3c07d862b1ee21c04655821f0a92328a10fc601043d147628e8ba08a93156c00383b91cba2a121a7c70118c903ee1a08627022e055407d87010a910d366058515182503ee1a0811718ca31ac112851518c500de1a780fb006e10ec071834d18c2190c6498c890c5637142e4c26b0b921a621a7c0fb006e038c1a68c6119260d3c64280071502178c2998c088bc718ac041813301ca0b742efc3ab05910d3e003874d15010d3601b80fb001e31c4088c135069e3f9a01bc11101c603ec630834d0bbe3214644816f190e0d140ac826b006e11ec73f8b9300161cba2efc671190d0d366438c61069a0d146308c93191606fc2ad8f4d078a1d3a1a6c3450c523bfc64681eb0a2a3214250821b1e022a02088c75501f60444071800f18e219c41a6451d9b562c7a252c3ed1cfe0fe61fc83b6892b2c647a98762869b0d146318c691ef236ec1f685e2859732bc0e28c968223038c0078110843f32940e28c94822331943388c63038a15dc63540fb81c6044416580fa83c71944184414782de06fc0ab815903c60ef40a381b281f70d34645821f0d9603ea22dc1e10cdd0d3610f834d191205bc0ab81eb0d9632321a6c5ab0c4e3d9464286cb0a2a3232165c0e30222003c10fcc610596319c1a68c69077e087c631847f0a39087e6348343022e31ac2fe81eb092a06c45c78f11043d0d36165845b18ce110c252834d18c512962d586271ec90b2e16584a518c5126624c8e6288b7114c22d851318d914763658c6a894b1b2c28a8c6a8597189c1a18dff18d2))) (q (q (ReplayFast.packedGroup 6 0x3c1425a83250fca012c34086c887332afc17c83c918850c062c285b10c1a0c942a386da83db003c01b806503da3dc478884830df107b6003800b060210040f643018cca001c005800f0c5e2d0c55b8dab011e0be41808323073235242db8d4f073b09e41a6839d0cdd0e662c2805b0b6218343658398873b07e409b43998876353c25a848b064b1e6c77887e68647003c6a5831f864628a2180cab718760be631780e507561adc0d082bf812a009a152c10f057e1b2214ac3091d0209ac17e87670cdd0a36152828c844b07a4180420781262d22032c065006d078e1388f28828f0fb430681e90a61037e1f583b6817735a46a98d8b15a502762438e9880cb001c007809d00ca051c3168455170608941928df106ba05442ee83eb01be07ac58d820d040e0c7c0548da30176216204ec14709f618b414a8703044a01946f882db01ae003c005809d03c6299c53282f514c2296c51e846f0dba0b361b98750813b18b422a809d14b508960038065028e003c005822514ba296c1288a3c844b003c0328147068a054411282f900060e641668bc90d223cda17cc00f0c5a0be2112c00f0c5a054417c82250436112c5e5849b092213ec14e81bf0d2206c217cc45517890b6e747857b1d02098c223406580ca051c00780070c5a11542258f4f1579094623782db079a0942112c44b0c5a3b74112838b0b5a0e7423684630b1a0be430b8a130c090e6631684d486c30d1408b406580ca0d840a3431f841a081c34888d283c70d140a885ed03c6069424f839883c70d7432483a504d63b02032c1e3028e0194166c46f0739019678f8065059a003c0a886910636357c61f82f787e63af2166c62d02a20b341ca821b0922128424d84fb0dea04e4131870f05ed078e00781470c5a078c18f83ee83c737c43168151013a115461d81e902163b8410682071a960fcc46940658c5a3e0425180e5030213f40324181894617b204ec4fb0c5a03941d5809d0bd9051e0038387028e297c0058af5001e2f1c0c08bd503c62f840b7862f06820df40ac8be504d6102c08b8b8704e22fa20f1c3411cba0ee426f847f17c906060a8838d086638943298be105362f9400e8180828f0e1c003800f028e3d0452d4147870e002c00781471e82078a179c3b5076e110c20983e90a22106c1b2847d1c39078e578899d09e618bc1798bc902de078c5e783b5076e110c0ab815908b2115c135845d0b8e0f7c12241e383c62f22179c4f301320f245c14147870e003c27982f307fe3be40058af317ae051c5ec809305362f743658bda87ff132c5e242f38802120c5e241f384de0ffc17981f286030c040ab440b8b5a0d040018e630c9200cc1798713095d100605a8e5c87df0c6c6a3418184de0bcc0c040ff8c5e03fa1d8c1dd043610042a2809b0819026631780e50756026435b414787a6051a0b6c15102da1c2a1d6c00b16a50e8e66d800d165d0df60f5837c870f18bc7a9437d9dd63d440da436986aa2ae4239842e86ab0e8c0738f90869f003c356434d8c5e40f219fc62d063d0cee79b8b46864b3b845e64323827e3722189c00b15e9021e143808702650c0609f8f4c85c7003c0058b46859719941318e81061214a416382a30c1500be809802e857b36ac5a940ff8d76144c07f8dac81f703ec5cb421d86fa16ca096c4611d1e3a0409682e31fdd04b62308e8f0af61b0c2ae40fb9b562c5206fca0f1f8d03461b681810a8a15d420640bf87a61042030cf71025900de15e821d017e018406f803718de327465d8fd900161dbc394403985060a240b2812b1fbe078406881b50d5e0acc1654037817e00dc07d8301068200e424386e11d960d3201cc0391ee6302a180c28302ca07841a08df5060206d400582b30dc208f423a856301520eb2180c28302ca00e41808c9b1fbe0344072800715050c067e9800b0e790ae61418f3281f710ec63186411d69037e030821d017e00dc07d80df195103ee030821d017e00dc07d80df192a0ae4606848d1cfe2e5c764858685730a0c0b2848103c22e5c21e8ec9162903ee030821d017e00dc63280df88de03ea030c21d017e018465d82ab1952170c6378007151d018601b80bf01be01847b8821d0572362c761837306021dc40038a8d14d6122c33043018506058c09581ad065a0ccc164841e80c3087403042b98572018605f862500c10ae601b80bf18e231b47b88c671fb20f842f58ec2842b122c76540df843a02fc6c58215006e037c180864b1ee23b0c5428ca106e60ae2180c2ab194d085605f82ab18c9037e6c580df0b761c4410a40df81be319210cc219095212e210ec301017e0d0401b821f043a0c4c6378c9d182e002c58e8dab0e520c52189c0bf006e087c10e862f02aa024c1928c98843b02fc01b8301087608741898c6f043e19947098007151e0e340c886e4862718bc0aa821f0646122c31781551ee20c4c1358f32843b02fc0dcc62f03720872180c0bf0c5e055425e8300864b0d0426f862f02aa1ce435c832381263042189c75f144614da180c759195102fe05f82bd8be600da05fc0bf08760af4180800f1922121c189864308890c4e01b80bf057a0c04007821f18120c541f083eb07da002c0038c8d17262c441898a80864307d44f84301857a02fc6308c6f06d21bbc63842bd857a0c040078c84860302fc0078c910602) (ReplayFast.packedGroup 6 0x13dc3594413956a00145a0440d94fe0014587440b9a2a003459f43ff8a36336a1fec00b169d06a60a681a9029d0fbe132814c85d30ba461243e98b5e160a0f8c6311ea5038e07181f11885037613880dd14190ba61f981f10bcd08e613a827d007e04dc174823887bf06fc0be42599e2609621eace2502fe00ca1e6c13703ee0f92121c2430c7a09121e4c36f06da124430e40f382ca0584135816701e50f0e39383b2851f2ecc0498bac844f089c23d828f1fa5060e0c5818285a737ec169416d827605b20c7c2a1031d0eae08a84928743088c35842ad855a0e821d4c52b0d8d00fe709803e86f714f427243778d4640da08cc53b02310d562aa86f8855f10a435342798c5609e2025c13b009503e615780f8863f0a0c32240e381c6310a113c663044e0f6a171c4f705821a62033c2bf1f3e019c2ed42bf9f6e072c0ea822107c9019e2908067089d009e39184ea803b012c0138cf1003a2ea40f88037090a368200ec62f0096009c678801d0b0a05447888b2709922c6c0028cd105c62a620d2ca99000a2c9a013cf1f003b012c66f801d19a20ddc01385b319e1009e0258cdf003a33441bb84c90dee012c0138f5d1751009e025802718420c940428cf4803b012c66f801d0e9633c200ec04b003a33d466f83551842012c66f8151063e33d41a085851d922c9c0028a990cca06e40d2867301ca33cc1b9827704fe1d4409b8167057d0d56138848d0096288c0dc8cf2863f12045d440d79e8200da036c3fd13e901966d58a488097035c036800f0016012c25e806d068a01946d58345146e0a6c5a781171695012e1a280650c5e012c18f406d80ca01b4025800f0016001c1918355146e2b6c14d86cb15ad0d560328355006237d4036800f0016012c19180b7146e356c192829b1aad0d56032806d001e002c0258323168a0d0451b8b69022e0a6c5b2432396c23b246a942e384aa146206bc2e30c5a019406b800b08aa003c1a28dab1605035e171862d00161154191800f02de035c1a2804b00ca054416d8dab169a2d3c3a8800706e6069452243238c5a0d140258065001e002c18fcdab08aa2d1a171c06d00ca0b8c0058b070062003c6fa8c3c85c701b4025806502a20b8c18f816f00160c8c007800706aa3b240138ab886ab2d145248341034a1bc408b837316ce1d445b4432396ca3b2424b431f80ca01b4025800b16c2009c0038ad285c70a6c036804b00ca002c5b08ec908290b2e5238ec9156d0af66d58b548117002c5aa406d811601b40f6834100ca36ac15e816f052a002c1a0831f02b22d64138811716b90af6025806503da0d046d5800700162d54525838d0af20c7c5b7408b80da022c0f6c48902273a6401b408b80ca003c00381ed016e00dc0458f1101320c8c1928d4e8117002c00784cb168501b6036808b02260d04032829b057a36ac005870516121b2c58542bd806e0a6c279800700160d040328ec90e0a0af45288117149d0af601b816f00960af409982870566192408480f4857b0d041ae843b02a215fc3394113806e002c02580650aa213cc1a08ec916de045c75a8b70811701b4032800b0116001c089800f14e226e458189bb006e13cc2a88c43064a31141c0837b0595044e036800b011601941b4800f000e05bc1ae804b02a200dc15e811307521be44b5896d1b561f442a8837b157e0d54165c487012611046e8869b07690af601b806d0016022c0328369001e05bc2a882bd004f023c6d580310c5e03941d580270d6e08a480b8f2700ad0af64c48985169619940728529048e0ed41db844308260fa436586e909860e045a7408b8c5e10ec025806500b6003c00382e3187e2aec1b48dab01ca023c01b8f910756009c2a8900f202a1adc11885010f3a022c3f4406d852a0af41a080070016012c03282cb1d922d54523816f14522d641e1811700d90b2e6d58b0480db05447648df516ba2d545238b5b00da05bc16642bd8016003c03282bd059609747888b028597003c15e866518760a1c33c8322857b0194007800b000e07b40258151057a3c441718b0305962d3c0b78653059a2d321d2c44306d313cc01b42bd809601946a38c3b1a9e2adc0b7809301ca002c6a48b4301fe3e441668d4c852b132c01b409989163a62025c04b00ca02643168455001e002c032804b01320d146d58007052a18b40708ee116950a561a281ed1b562d0c1ca84fb06610266003800b01320d047b882bd0682137c14a874b15ad0a561a08e5d1b560ee423f8b648133001c005800f168a2ae41b48dab0b023c446a280990cca0a5413c834d064a04dc3378d57044211e423f4295987a3c446a28dab1ab612d4138848d0fae0a5433e8448873b36ac52740e187d6368c07083b68733059c3ae430181262b6a0f6c6f91e222ada025c03700ca002c00381ed00960d0426f855108023b24527404b83da001c005800f006e019427985510732012c180407d83f201f21aac6cb15810c06365809d1581012e01b855109e60d74332843b0b0a016c17c804b06aa36ac0478301064a12d41ce84890fca1e6c04587e70c2a184c0eb84110a3e0f521cecc410b6e3112192c6650c5e0e72180c6cb060208d624384891889012e01b84f30cca18bc21d805b1606122402581d9169216dc5a78279069a04dc0d0809503f2185411a404b86ba16142d886cb0c1a)) (q (ReplayFast.packedGroup 6 0xeb41f3803707d217cc00d81ff1fbe0a0c776830d04fa099c1d882c1096a02f402d84f700162da4583848d001e24f45a2823b05920b7c30081811251006e1ff80bd003636ac2c082b91e6609d413e8dab058213dc16b87d9046e0b2417084da80370b0400d81d716a5006e16081d700362d921ffc3b11d92003c6ae43f980362b5a1f4c3e7006e02f466f8cf707aa19040ff8fdf1dda0c3416085f3050609f467a84b51842099c2468b270fca24f46d4823b1dfe33ba1f3c29507ce0fa47ef8283001e0fe2133c0310cde0e8409b825b04cd0fe601b86fd19d60de461543e987ce003c15f8c630dfa33aa1f3c2950be60f9c01b83e903fe0fe437e8d511ace37441f0800b085a36e45a843f98be63b2437e83f900162d7a1fcc09d00162df21f4cf4105c635442a88d6487cf17cc32083e705c600da1f3cd071d6a33aa1f2c55316950f762768b5a87ab0afc66f43c9857e33921d8c00b16d50d2e5ae8ec91a9d0b5e6d58031011e1f6402982d706950ebe07b8ae8872b316c62b821d14e9030606085a28723024c67a43838c5e3cca1bdcc290b6e308a1a9c283014e3b5a118c6a104623fe213bc32d067209dc12b43038c823dca174c31518510afe1a982bf0c620ba45d7837b0be60c0a1bdc353057e0ba45d7863106060d4c1748baf057e0fb41ae86690c1e0d9a174c2bf06a60ba41a28a0719ad0da66d5835486a70b6c15f434b85c20b2215fc2bf19e20ba466b84c118d50afe17482bf19a20fac23f834b06c50cf62608036866303942ef425784ae408a18fc2b31d010c0e7a98cc685d3192c3a58cf11e8231aa16dc3eb07f2368a16cc2830be6039418f8e630a860e0a167c46f0e6239a215fc3eb05630da41db42af8d5616f2155c25b09b50a766d58b2484b3341c1608c6e84a311ec6ef424d8a0e132c548421b8b8e03d20f1c021001e2d120c0c1bf05e23b245f140278302009a0eec1bd02f9075e0de81b2834f002c5a8418184360b6433681a682ef18d46e740cd8c82111200ec01d009633b203ac4e10005009e010821b072a077401384d305b206547eb80cd076201d2010c4690041019e393850c804319c4325821100ce05dc0108f11001e0e8a0bbc06719b6008478883fc8263070c2eb40678422019a093c2c11b51019e03380211e220d52082cf3304ea063c093813680cf00847888067020a139c0ee83e102ee06040988f7d15fd04c67be81308303335c1588c1c82ef00842738f11001e002c58182b1169504c61588b2c820b0414006810500ce00840058c1d056204c466b410580ce00847888105001e2bfc1588131165904165818b47146e2c8a033c0211e22019c273821b03ba0e5423d83e1020a05dc7be818082ef2cec32e85cd0bc104160108f11091d019e0bb8067020a00340c0c00b197904a673e8d16820b00840bb80671e222c840078b3280cf18c401084d70cce0d4c0948ff9020a126c13a827d0ae2019a0bbc0211e2205dc0bfc43d001a003c59041778c6200847b282cf020a13ec2d74153875e1cac7244131880609c41f3412d877e330a090c59b1f821752082c3030936124401087250661040627b869881e707bc0da82b30201038e6fd825881b733740068b30818b0ebc09886d48187275c07940c189621682053c12b0e3e058a010c4410042094415540218ce2084405380c108d200847b5841b018a003c06186fe818b008405380c1083603147b5842d018f07a47c28036818b3dac234804b1da2030e061800903c62a82061c1e319b5030601084691be618c426b8f330792124424d827d04ea0abc0bf8121026d029e10880a70042106c7b586310ce203042518f811f8e138c1bd8dc31fa6012c22f40c19ed60304007800701c62b040bb8abe81833b4422f817707fd02be16d812c814f008431884d71e66079405182b908f609ac20d8037085e011608580c88043362c010402985823ae2010c211018237c40c08631006e00a401083030922126c14e86bd08d6148c05780db014e01140618b7f001e2e0a061c0c3001e13e461540c389f2311a053c631060611ec33880a7083e02b413880c4815b2ecc0078bd0814f18c4181847b014d00860148df1030219c431883030922126c010844f0d7a02b409c40218c620c0c24d847b0052030401b8df1030219c46e185031f3e148c7ff80af03ba0db406d802100b206dc06180a7008a038c00782e88187107c6e48684814f042c06140299be2060431884d71e66124424d827d04ea00a41ea83cc805318c4799827504fa135c24d849101820d0c063844f0d7a04e41c8809b06da0fa40148525057e029c02c40c78c623ccc13e84d7093640046e18f9f0a4604147ff80af04b60db401083e5067a0162060cdf1030219c433284fb0182054c248849b02720e4437a825f1be20604338866509f603040a9849b092204e41c886f5013600a405480c7089d054e3388fc708ca054c056c391013602b437a40c789fa199427d80c11dc237c40c086710c620c0c248824d0722026c37a836d005200ac05283dd00b208a422581d6818318c426b8f331c26124424d827507ca064409c80c1018d117e66b8009153d11261f9844783de3af2220c0331c4910f665e800b166510be3568ed0885b33740038ac2883f2e8c0078bb68837106c52c800f14b5106e0038009174901160228c2c882b) (ReplayFast.packedGroup 6 0x19ac57640c38186001c37083af15d9030e1a08f050186001c10f8a7b012629e2061c489000e1c146d18ae8813f123473f404185060412013cf57180640245cf4003804e000c0968d450be6353c02080ad1aa208547658c3b08f6039434e4041978a352c1af8c848007001c001806f158a01bc020834109be027a030c48b203501060378acb0be601bc52e834100820b9c56840419e0a0102001c5f3000e000c5ea8ac505b232546248061015a35cc01d86b280c32f546b68113088d000e001800700c200ec79f409f887e2b42030c62f02aa02b4020c1e3159d000e1a0800b00c2000c0208bdf05c61cf2020c2d9006e0ac407f400380c20d04005800317ba0b6439e84f31ee62e12001c09f00c208341a082d90006199470984b5006e047c0c880ff02160a5c45e88ff027e050446488df0082095417d881911a9027e030820d00162bcc5ac8b5d034e17d404f82d903020fcc34384b5160a19d4245894680c3001c5678a5d158e2b2c0ec823103720774159862f159a16ac121402780c2009c5e3809989962e4a013c061004e026414a8c87015a357432182c1076e06d403180f4815b18bc7098f3304ea057a04cc0071572132c540402780c2001c04c8027052a2ae204cc5f3029201840618bc717262e0c04c80ac81870a546ab8c3d03de0bdc01b4061800e362c030829514bd01860308d8b1ee2001c0688f1f03aa2b6c5698add150a011c16080c315b1058e76b828303ee058c0d686af203e09ec34e8fa904790756003824c81a33dc40308007052a052406880a714ea2b5c13581ef0a1e00da064c48b0192042c01b40d1871a0344137413d827a075419982aa82930d4c76b828305a208240a4864885633a6414bc35f0916360a133cfd91a0d093e1f682b082e70f4c0b9423b8c1a16a436485d51f863f0417784ce847311bc297423180763f4a0d3c00b034e01bc5aa41ff8c3a17c20f1c09315910416082816283bb2b2c1ef8ac883b30f6c56541a7801e06360058b42830307745ad40a7814e0592096c00f000e2ada089c4c517a9041609582ad035903fe1af8c4e80e7003c036c00b1605019600781a6805b003c1fe401b803600b439d85f300ca00b41a1806d00e6002c6d581e280e701b4032801b005a13bc6778cd119e218bc10f8383077e3c44332827d03b20bc41ec810504621064676406d852a00b2032c02d00c200b40328d8b00da01cc06ac00715a901ce00d802d1b16001c180406d80ca006c0168cef00c20e42032c01b005a18bc79982751c26362c764806d006e199409b81f502c201c47fe83e1186500fe007823a805f002c0038a46805b00b408980730036035431786010d963f7c1358eed05c209f40ff802f043e0c34127402f99ea33b435f8cf2805b01cc1ea801b022616ac3178e130be603fc11c802d1ad235c46b7800b05962d4c76482431a8a0acc00481b508b62b12016c5f300e60f54016802f025a003c35c8d56805f00b400d811300e60f5401f802f030100fe00d85ab0472087c1ca402d80e60f5400d85f31d920634032802d06e602140058b68805b384c1ac8665032200b401580a9012a00fa0c7c00b000e29220c6cec900e60f5400d8065005e002c583402f9c2618bc74a8f2d058a00ba032c3410016001c0324113822601cc00d8eed1fbe09f410f81ff061a06340c7824f801e002c1338b44831f3cc400d418d8d960e44677411380e6044c6b58073003617cc0498d70822717cc03983d50226365c6c883eb049e2da4764812d801e356a089c07307aa006c0c68113025a12340498d551e963622096cec900360fc40058b62822701cc1ea8113025a06060078c3c825b087c00d411380b63b240c0811318b2316c58383eb049d044e00d8f151d2901ce03982d70036044c0968eed05c2035431786010be6063c0078d4e831f3f7c135821f0a2e314435f8c4a825b006c03985f302260b5c096800f00160d2a096c5f3043e063c14b8fde822701cc16b812d003603fc2f982cb05ca044c6c2800b02a60d2a089c48b02250b96628800b160a3b240a98c3a8597002c165412d80e617cc16b801b031a00dc00582cb031e3a64245812d06950b2e709862f1d2a3cb4162800f000e00bc165418f98a6024c626418d87ce006a039c01b07fe087c0ff8e1305ae18bc1d8860100e617cc007800b000e0e12039cfdf04d601ca0afc6650799035610f85ad1dda3f7c2f98e13064218340c7803f0d820b942ea4073890e198a017c2830be606340c8813702be0aa413d80d5023a01cc01743ff803617cc1f4821f006e11742a88c5c876317cc16b801b07d2003c00583b107e306fc2c482b303623abc0f082471dde1ba21f4c48702250f9e709862f06423ccc13a8665026d0ec65ba8ec91ac108e62f9862f064208e47994385958219bc5a742d780360b5c2f98ce90126338c07f8ce70c5e087c0aa83f11dc6333a07fc5f30dc60c8407f42d7857e006c3178fdf04fa087c0ff830d0d963bb416b815505c20e141d88cdb0cca00241e68aa0876312247324385985230742cb8c2685c316b437186bb0c22149a16bc2bf1fbe09f410f86cb1dda07fc1bd82bf0b5a19942dc83850bf10ae60df85c08477001c55c415382e200da096cd7f1b0635ec0df812c8037006c27785f302a5006e1f3803707d2006c0ff8fdf05063bb4186827d04ce)))) (q (q (q (ReplayFast.packedGroup 6 0x103c1da40f9899633da06dcd8b01b501466ed903700a208a42f740db84be05340d482a1065a0ccc2b440cd88ee045481b8e6104d216741d486568193053c0db8f4c80cf0d1c03340c78312060a062c18f0349019603280da8187000c20f40b3804204ba028c26900a1029e00d8cc0811306741f7401b8036000a01cc4dd01f1005e053801700722ea41a280890c5a00845d38eff057d029e00b808900722ea40108ba7057e0d145d68093022e2eca044c017176a00e45d48021174e0afc32f8017175a02245d283bf1efe2e3a044c01700722ea43188021174e11bc2268de108f6138c1b28327076900e600b8039174a13045c7404989e21a62022c10f021a080c02481208073005c7a08b8e802f00e4022801719be000c66080890e7633bc0538cd1077e0b5467880930d9633d2053c01d0c5e0dd46ca8f9519e1022601c801719ee005c01c800301123302034cf21006d005e00b8003008a0a5465f401785760e1c00b80c71a0a054c66e4017814e02cc6c58aa303d2055c373801719fa01a41c583e104a23d7a059c507014d02b61e78602814f011421f8cea813f15cc6e440458072000c022809f0576330204fc3ed014e000c04f8dd11995027e04f86cb057d027e05380030cd63332022c2bf0072000c022809f015a330466883ed003a3de40a38cee815b027c00180a7197a33240b88c5e814f0e1c022409f808a01861a084df057d011601c8003008a01846608cf7011307a404440618c560fb47ec8f531999011624080030072018402286e1013d011637082bf198233441f681471dfa011204fccd113aa33ba030ccf50cd6341a022c6e119d900e62528021000600e2020c70119d100fe23285e4807307c465f4003800600e42f980408073192c001c003008a00e45d48021174e0afc01f8ee1176900fe00180390be601145d48021174e2e3c5d9866916fe12345d282c11e962eac00481b50e1a296201cc045000600e404f8061014e337c01f8ed71e3e07840448cf6814f000c0228039013e19a4030409f8006011404f8cd1007e02cc6328cf70c821aca04fc0390006008404f8ce503de008417b8c62813f0084667809f016633aa04fc021082a318a01cc5f3008a000c01c8cd10cd2307404f8cda8073000c15f8045014e129401c8c20814f000c2f980a7057e00dc08580a30cce09ac7f680ad1a0e096410540a7800617cc022809f19e901866108021183d01162f98003008a2e945c7806116fe029c1bc8003087600fc78f8ba6814f000c0228bb3174a2e3c0308b7f0916406c5da40618006087c1418bb51e6615643128bb0808b10ec01f8003008a029c03084cd1851029e6748343006e018461484df014d02ce05680a2814f13cc08940618512087c141812b04ae029a022c24f08760114001803700c202cc05180c30996307a059ccdd183a0ad47c2406180060c0c022c03f0082000c05685ad1e3a0412020c00300822ea45d98061176a011407f8ba6808b000c020804480c3000c3178155051d0106001804100c2120466f4089836a0b046324061800601040308ce907da099c10f82e880c301041a0803f0006031426f80610c82032414182890112064c6fa81370066096c081832901650316020803f00c23cc4066800305b20312066c003007e0104030816301931b8460f40c5983e301419a8c2a80c3010400180c5099a318c0308cea818b0d0426f803e808300fc7b88d8b018a3c7c0018cf7006e10540208c20818b03146c5803f1ee2000c0648c290083033402040c98006031401b84f30192044e12c8f7481933c7c01f40c5807e000c6fa8033018a03240668507185503363b48218819318bc0aa821f06f5031624580cd0c5e3ccc13580c8808b01145d4403f800600fc5d482bf174e011600184cb171d00fe00182bf008a00fc00180c519e2319406184491841031600180c51e15030e14180c2820b028c667403f807e000c08280a319a10416001803f08be03161af8036814f336c6838c6f0ab2340a01fc003014e362c01f40a7857e011666f8c6306be339201fc003006e3dc40a480a704d600fc724836f1ffe0e24119403f88f60114612835f1841000e062803f006e000c00782e317a5000e062803f000602b420d4003800600fc08980c50c620412089c003004200fc062800f1789041600780e1179903163258002807f00fc2528002807f000c20b80c5000619a4010803f001e30ea01fc003007e19a401080c518a618c43008c4d037e024c62a80cf9cfa00da062c00f000600fc77086310042033c0628415006d033e00181bf0b120acc26380eb03c2091c7778144818b35443008d80807f000c06780c5006e008401f85f31b0500fe35a8021007d031600180cf0cb20312067c0031c2617cc0674003801e000a061c1d31dad00fe2f98d868007000c0618105178e044c1f6803f015a0d42089c003018604145e380191aad04160618003020a044c2f98bd0822714e45e6841b015a03fc5e94105849e000a07fc335006d030e001835d018601bc07f810517c217cc16c8037008e2fa45c38be7091a368c5118be504d602b40b2869317d50416240800281ff030c12785f301fe02b41ae82d90e0a300c2998b8c81ff00dc382855117fd030e00380c30902297a068c48d14e9030e00380c30e0a17cc53340c38be6030c0038f310dc2) (ReplayFast.packedGroup 6 0x9c01d8045068201d402d800b01f62dac14c8b64808b0114139808702de002c046829b01122de41668b7a811b002c05683410c56001c04680bb047e0df46e2839d01fe2c2205dc0bb16b20a6401b408d894e023438b40bb94a6362c5af408780162dcc5b7863b01ee04d45258aab16a90116022800b063610fc57e4045844a002c57b403b804e00bc01480b7068205440ed803b008a0d74043800b1b8a2da41358271000e2c1c3398a48810f363c5b081bd1cfa3282022c34103b601d4056800b008a2d4a03ac0ef037a068c18d8b60807700a4013802f016e00ec1a081db02a201d41ae823f010e002c6e2826b01120dcc1c08b0b0ce6001c528408986820d5c1dc813500b63c8428e4087810e0dcc1c0800b16e1021e1ab83b9026a3c84659407584e60d040ed80ad00ea05bc005804516be2d745ad81351c3e1d4203ac08b0682076c056804586e215e408284d10a8e12ca01dc34103b602b4112803b010e01141dc835706e60e040058afa808b002c09a8afc807704146c582f50016056457d827115dd009e01780b7004e3b2401d804517ca2fac14c8b96808b0c6c6eb8d8f0582328201dc0450051009e014852f08a63e8c1b9802f04e602dc1a081db1b5600ec013848117c22f9c3458be8804f1204013403b805e00a405b83411f4614bc13983d30b520bb46d585fb068e011401d8013071a02ec18d8bd480770dcc0b68593006e363c27c8be0805f01d401480b7005e00ec04480c91cba0ee401b847f02550326064800b03d63c0452440c9800e2b5a044c089018b100401b4089800e022400580f714a502260058a4e80eb00a405b802f007601141958037000e0fe456e40458a5e114c1d2403b84e605440b980c500ea0dcc7ac860d0b520112017c0b7005200bc01d832b08660eb201dc0b71ee2001c562402f805e12fc2298433007501d61a081db075500be01480b700ea022401740c581b2043a044cd95077204d400380c480eb14bc2298fa3071600ee01d8442805301d409d80290191021e0058af280eb01d404480b7068203540438d8900160c6c5b18dab17c5021e05b808900ea033c06a834102a2044c005831b1b8a09ac0438dab16ee041c58c408786822fec07c80870ce5044e1a08d9b1aea3f641f68bed1b56002c5b640d5808e03540df8047068e3d3c089816f1b1e36345f085d7064503560df83411e9e044c0b7816902d6035426385891b92079c0df8341023a39f47ec82b7026a0f8c1e2874717e226946f382ae823b0d045f98dab00162dca06acd791afa2f5c2eb82bc819f01d404480b7019e03540b6811382b2162413586e905660702067c047019e044c1a0811d1fb20fb40038a63001636ac526411d800e2b9a089c0071591033e0df80070b120acc0678ae115c61aac1c740cf9b8a0ef413581c080eb011c0678e5d00ea0ee405b80370802044c7bf8d928227162400582c116d5033e03a80b70226001c5268ae7037a033a089c007037e033c062c00b14a501d604480b7068201d46d58e5d0772031408e8f4f0e3a0ae2062ce5d0772031409a86d9076503167a78135022501d603a8ec9018a04765f184811ad501d67648075018a08945ec8bf501ee2fea062cf4f018a001c0f5817514b901d62ee80c500ea18ac01b811d020f13d438340c58b0a06fc7a7800714ca29a44ad82af205a12b4263841d0426092c1248e8c8113022405b829505e203141c680ef0af237240058b6481df3d3418940899e223dc405b829501122f8c18d8d8881130a5478880b701de389404481bf1e9e37245f240ef9e9e001c52f4089871a1da40f9836c80eb3d4c0038a62804b02b401c825f029e073c36281c903ca15f4044807506b6009407783cb0336073408f81070c3638ac2e98453077204843a58ca502573dfc6cc41219fee1d2c7908c12823f14a407386d3027103be12f808906b603ba012c25f029a053c0e7808906b6047c294803b004a36fc1ab408980ea034c044835b015a097c0a784db039e041a07fc26b015a0f2c24c407581fe0d6c1a0825f029e047c12f8074823f097c077c151023d00e623b8ddb022a40dc7308269050a03bc01c40ff8112097c0a781b7039a09fc07f40f997c604845ec40c98192097c0a68167029e0d046d5871b01f104766c98d9d1b02027465c40c984be032408e41218a662e2208ec0db03fa2f8c5ec8bf9090e3a645cd41058ed217dc0ff40b7816e0414014811d024210fc1ea8cdf184219041a083b507720d5c1b9808503b633d2090c105002e190428383b51e220ee474380c4823b33bc61185330a0e338a05bc105002e00a41a08dab0c8217d401b80b7023a02b40908f3f07aa16a41608f7f077239f42ca86968243005c01b81210a0e0a64678412188061da42f8411d941633bc67f82c11fce3dfc7ec81b508b2115c10d410f815a0d040b981db07560e5c1cf839b047604f409c81f9080a043a06cc0ad0682076c77f860d07560e5c1cf839b0272151c202811d06d603640ae814280530434014411f829a0ab40d441139e822e82086c25f029e06dc71a81670afe03fe78a823c81f315fc11e40db82a23dc406d4029802e1bc407c80ff005233dc67587051a0d041667b86411e7d03fe07c80ff005300dc3208707005233ca07fc01719ee33ac11f8c2b02663b241598da9166103e601b864101f2)) (q (ReplayFast.packedGroup 6 0x345204cc305060e01e204ac4e9003501162ba86891f9d00f604c8bb7008a2eec04a803d014214145e140a18132163c0614095812a02660228bbb1e822e4204ac015018502267b784d90d11020e00e804500fb0844001403d807a2fc4044807c807b020c04c8095010602645f380a3021a2f042b380a10106008c5fb810d1782059c12f814f066e06dc367817917f9008e80e803d1f460f4c0e880230a5d0286050807d021a13a45e040a3887e3002050caf9000a299204cc63103ca01f204ac01b004a2f02048c00f002d022608682931781020e5e7807d021a2f0427480a280fb000c00e8bc080f7084400b4045972201145e184f70c6200845dc8455176e36ec06f8bbd0cbe2efa022c0450b1e000a022c04500422ee43168ee101c22efa039c6690035014e5a0800d1a2d01461bb80508093003c039401d8092003c024801d00a601ec0128225013101ee00e8f11009201ec0058025044a2bc203dc01d0092014c005807b004a012c5a8807d169607ac3a6833a80fb06ec1b8407b804a001c0058a4480a7007402480531e22043401b804b004200946ae84f9178d014e010800b004a2d12024c01d0092043414a4049803a0084086802519a2005c78884c8803b0124007810d0092007403d8cdf021a014c03e8ce701060244044856104ee33a40498ce30396169c1dc8f628123043403e8ce700a618bc0a8830904c63a0401b82fd1e462c6c67183c90d761b2c1464083821a0034592407d821a3d846e74053821a33ac2828ce719d613c42e58b25002e00c400483091d022a5c17e82b3011e014c08182c880f70434024801d068a01ce00b800d05390076024800f003901b6740826308c211c42e7401d809201b4039807b021a0cf40868017057e1b2c00e8cf500fa037417c8c2080f701cc086807a80fb043437b407b806e13041718cf680e7043432f82be80db0124036810d00e60cf46774073821a0afc00b821700122a640398ed9003a0be45938325072101ce3208dba80db012408682bf068a005c006806d1b562caa036c347001a0d1400b83bf006e3dfc0398dab00d901ce00b8dab166101b61a28093022e0e8a024c049004a043400b8225021a005c0258bd305c62e4a024c0ad004a01f4024804b1aa201b46a58299190901b60248d4500da012c6a884f1076e04d41f083b900e635241528d471e6e07846dc812c80e7012c6a88075190901b60c68049812a01240a8806d00e6024404180310142023c6b18dd107c236e403d80e50616081411183ba8123012c04180311b56023c2c080d301920912041c04b021a002c5a7848701a901ce04a8049021a012c003842d0dde2b02036c095009212d411a804b00da01cc6d580bd0fca13c46b380cf188d01ce025810d00ca002c0398215169d01b611a804b021a3b2c21640498c560254025804900da0244041813305ba177c07281330566368476640918c560244122826b016e02ba048c04b0566024405780a11aca04d47ec831107720f841b984111b72162c7a340af800e0d3c2a98abe80db18ac025810d00da020c09982dd0bbe03941aa40919b42310a036c00b07ca01ca024c095009604340368049010604cc16e82b3015e00c405d40498c560124710824504d60a0405b824504d60a7c025810d069e10b412d8fd9026e1b7c1f0809103f21c62024c0d90566012c06d8049188d036e15981b506320c5206cc2b300960434057c049085901b6315804b00da020c09982dd0bbe0394057406d80960434036848901ab3b2c03240d384d602da064c6fb0191033e13880b68177023c06440b782b2059c0ad8f4703c20dcc2114095809635741718c8680fb0094056807d021a334466783e919b501f601280ad00fa043405d8ccf016e0252064c2c904021aa205bc10d01761b2c09982b301060b74018810d017618ac2ef82a9014a014c04886d1026d02560868cd1183a043429986cb19b901f60868025017618ac66780ad19a202bc05b807d010604cc16e86cb066101f6000810d183a14cc66e834d0cca09e409b809500f902de0868cd1017602dc09982b30092045c66e40b7821a334466781ed183902be0868354815b18c40568345021a00940578dab019202fc77f80370096002c05b40c9838a0632057c631068a043466d80bb015e024c77f8cd4815f04340578036815b0434056804b004a333c086804b068a045c15f40ad815a00941a2810d017636ac05f803700160a645a840bf80162d2a05dc2bf199d02b631c8629068a3bfc05640af821a0b8c66e40ad815e00940868037015a02de0868b4916a21bcc73e40ad821a0194005810d19b204c466a40a187d607ac05040ab83a202fc01740a186c60e640ab408d80620e4a044c2c704fe3842043c3c50abe0ed202ac1b70bb100be1ad802f00a901d616084f71f0e3dfa030c26104a6066202dc137038e065a015c0d3033e077c1cf8fdd1d3e00aa01fc0e70ade00fa02cc265055a0532012c025097a016c02c802501ae007202dc0250096016402d8f7101ae337a02ac3d303a200f47f28e0d00aa06aa017c02f0141016e012804b00c201662c780248077188401d847706ee06ba022c04b0b1e005a011c0ab0046016201dc477022a40dc1348a10805f0f4c39040258c960092014c547096d009e70f902c804b009c01480db0049009e0178029016e) (ReplayFast.packedGroup 6 0x12200cc02d00ba0064041402d816e00b403284170585019625e802d8c62079401680bd068a0afc032801f06d101960148065037e002c73e8b1080cb002c5a4402d816e02f410882bf0176007c03280bb003e00a420b800b040e00b205dc34506d102de02e80bd0052007405b864b1a1a343c23f821d01761c9a05bc01d017a017401e83f500520d8c1b9861f041e343a052c2bf007a07bc01484c70186343a039c0011a1d017632580bd00ba084415f8003000e2afc00f80be80bb0074688403f814a2aca014c63108aa033c014801d082e0174318857701c23442014c0b701b6035427480030896008401f80d300e63f7c0148f970a823fa2069c0db01aa02dc274805d057e192c067800b01a62d2a05bc0d5019e192c00e8b330016084405b40db8c960354108835481b33b2400140d581aa18e404140d5894a0172069c2db00b9033e31883451dfe017405ec211001e0afa02ec01d0422033c02e863900050176318805d01d60acc108803708aa0084225810119d6003c6a8405d84b6033c036805d1c120844069405d8422000c225805d0c6219a4799901f01a609f405e85b9026e02c422a85db045e01fc7cf83d681a7000c0b0901f0179033e010844b1a4a0b8c63a40cd803a2cd2065c43b004a017a064c2c103ad030e23785fe817b07d40fd81368123014404840bb803e2a9205cc021003a342205bc01d197902d603f80b18976048a057c27d05a5015621a8618808b01540c580c10b6a0114116405580aa3fac2da8fce815b343c1f583c280a33dac00f817e807300e4028406b82160fb403540ab82e231d2052c01f167d01560c3805481432cd41e38d1c80a710342798aa9000a2cda01dc09b00a602840548ccd0136345c01d80211a4a029401e83ed1dfa3de469a85571a7902a604d800f1a2d026e050803b00423494240803d003e2d0404d800b1999028601d80211a4a2ad40048d17090200f4764841280770284666809b0075028601d80a11a4a120401e8ec900162d02050c0a10077345c698800f00763332052c01f00122ad201dc03b01470054017403b887605da01cc039007501b674083090d4a006c1a2806d1b56000a04dcc830422026a050cc830042026e7a08d308133006c65f4039884200e2025c10d00960afa04bcc7309960236684808d0aa23442046c2e31a2e02743658d148003023400a8000811b0004639808d1a1600bc2c78d17011f0b0427a8eb8800332f40008c72811b08440bf8f6b003e00f401084a51a1100060df813b02fe3dac094801f007a0004347808d022e05f4688408d9a2a024c68b4077836e39f202dc07718ea13cc046805b1a1101de03b8535197d01de03b8c74811b08e468c80799e8231d2011c0ab004501de00780759e823422031c01f000e2a9a02ec64d00ba113a02fc0a7004232fa02dcdcf005d01567f585a0809f0ee402a404d88fe2cea017c04f1a5a00bc68984c118fd00be63f802f1a720d040268d3f09be01d46a1402f8682013469f84df005e34b4027c04f04223322017cd43005e34841a0804d1a7e076c6a0833518fd00be6c58ab1009e332401780051679013e007800b1a262cf41a0804f1a4212046d5803c809f001c6c58ab0809b0134664804f000e2ac2027c05b1a42013c6c58d12809f015c696805b1a4231fc2798fd3009e00f202dc0571a5a31fc2608c7f00ae34b45158a2709e60bca02cc4810079015e0268cc900ae003c689405780420b3c690404d8b1e015c69680211a420b3c689804d007a350c0048ab1003e31fc03b8b3c80af013401e805704be07f40a7814d1a8208a429c8d211b163dc478880590355015e6a184f1009a00f468981fd1a8214e4690804f9e22172c59e404d9a86013469680211a420fd475b8c7e809b0b9c6a14043837e13fa01dc03b0199007e6d58001811a066c04b804d01fa02340868345012a013401e8343012e02842a784b500b6010c1a087c9021600043f0806300be1f4c3cd83050fae02e43d680e9003e1f6c0a6814b0152013c3f187df069231ca000c345012a023408680970086013401e8343014212d42a787c902160d04000854b0812026c213805703a231ec63989d518e90136047805b0132013417f8078809b025c02640a183fa023202dc05b0119025e046805b061e09fc32440798b02091202dc1c71e32016a026c001011e013403c408d803a00dc050808d002e0d1404a803d012e02bc1598341068613cc0078d0907da374407a8d1502120a1c3244097807a0d141a080ad06860d0433b84cd01450236050803701760cbc052808d046e025c1dd80bd044202d4208409786720cbc04780010742088c18b901701ca01e4208854d1f221094058408d814202ec19783410b02000412080b704560e8480b81a1011a398c04b8f90816f0ce419783bb011a1a0c072866e814b0d1405b408d814a023205ec08f0002032c33740bb8b0202ec12080bd05460a841dd40bd85fa38fc09b82df011902ee047800105ba02ec2b686a9026d02ee15482a7077502861a280a1016f029c057c345012a0d04056c00f1a1502861a2809506820d0c05680a101450266000809881430d1404a80a103da19da056c345012a00dc1a080ac814300dc1a2809506820284056c4c1197902861a2809506820d0c05080a3801e3422050c133068a02541a084c1013a))) (q (q (ReplayFast.packedGroup 6 0x4ec04840118006025c68540018002007c008800d02760a5200fc003002200340038d8b1551004600881bf003e3b2401e81b3056604cc09d83ed006e000c0df813b1cfa02a40498c331a5d007e008800306ba06fc0d982b3000e002c0998b3700322cfc370803c8023000c0df8de3098e06cc1598047005e004400f8245000e002c1358125166e2c0436f83151fee117408c853b07c6115c22c86ea803f000c26381e106ba06fc2be862b0c5e153c0548da306ce021c1578e5f1675004600181bf008e00bc1ae80110c5618bc2a780a9004e0d92008c003037e06cc1598de302760914003803700222aa422e8a6e8023000c01a801f002200f41f6806b186630c2010c13b068e0242006c003001a0074016801b0042002c0664021803a000c006801b005a00fc0108029063e00ba01fc00d006e000c006801b1e823462006c003001a010401f8b430b1e2d7c21f8b52807f000c0068041021a2cd42f98b5d16a6193c03683dd160900360068003021a00fc02184e9000a2ada021c58f09d200140018ad1087e2b12018c10d006101061458003021a00fe68c8c7500ea000c0868d1902e2028a018c58f007500b600180988033000c00e8019003600b45538cbf003e002c59a402d8006006400d801d005a0fa4665800b007d00ae023802e803300ac016801d003200c4024804100862a92024c01f0092102c7a08c808093121c1488e9918e637d411f8633180d00c600e8019005a2a9c00f80790095006601680310032193c5678a7309163a645414031805a00640188a8f1e8213045604031805a121c74c802d005600640188015151a2a2c1fb87328063154c3278a6a805700c400c80310092007c016801d009a00ac7a08c78809b00740248031003e00b4025840b002a00bc2cb867b1a19012e59a800d1a1101260018031003e00b400e801b00922cd468d80c51a120f040344049806200740168049006e13cc75a8003003610046994049803a00b401b800300360116260808c8063000c016801d0062006c022833d15490116001801b00873d0453f4031805a00740188ab3154e121c74c8a7e80832acc2cb80a2806300b40188293158d00c6018829315be3bb47ef86090506038c53b853315c500c62a880310506286454340318aa2154c535402d800600740168aa9158a006c018829315a500c60018adb008200c456b40418006006c56d8eed1fbe031c135828315b2034451140318006006c35c865a805b000c00f802d00322cdc0068d0a805b000c016862f003234bc2db81551a5100b6001801f005a006459b8c770076049c7bf8e7d009e34a2016c0030036029c01b8b37019200ea014c0031a32016c2c48d1c8043000c68480ab1a3100660018094801f000c00d800989d237ec327825f029a053c26d82eb015e0612001c003010600641128009005200643258021001e343a010c0090082006603d8003803a18e400480290422000c59c800b1989000e0048021042218e4001802d0076024c00c8cca805b0024590837f026200ba001c029001218e40218211006e000c73e803a8007000c0048211012618e400c8ed9167d0086004821100a100661b080028013199c13e84170c6200247d886d70a821142004cee10007000c07686070956192c108800900320114025803080130064022804b000603b416386310df6002401080611ed5008600c8045009600b40104045805216bc3188dbc8083192c000c00f0001000e001801d0c96010400c82111ece0afa020c01d0006192c00c8211006300c46888021003e0292018c0bd0031008600c8021005202b2016c0190052019c006804c804334440068b3a800701b4020841704ea0224004802d00060c8413e86690052008403780308083105c13a8089001200b4001832104fa19a40148041032a011200cc0490cce0062024c019082e002400c802904ea00b400183210092065403680890081012600c806d0012006413a802d00060c8413e8669005200840448049006301040ae8055016200c4059853f080d01560048029072e10c41ab4049803209d413e8009005a000c1908669008900c603f8081006201c2022c089001200a4020815d008a15942cf842b087202d2022c02108ce0e9c21484370ad617a2020c0c100aa1692016c0090052062c00a8045029500660108019003a347a00cc01d003200b40108d23044e00f40318211197d00b601680290042347459a81c3078a3d6c0d8402d821a00a4010809e8033007401080291a3a18a421d81fd00be003c22a8000801318c40f2801d00420064004802d1a36338406c808a805b0074004801900420104024802d003a008400c800906fe17f402e8057019606fc0bd82af154e0cfc04d405d8052008400c800901b215cc69b802c80930074014802100320124004402d803a00a40108019001200b4024cd1d19c603640058b56805b00740108019001200b4020cd1f07920364396402d803a0dfc010802d005e339c06c800b16b500b62fe859100422e7402081bf1ef61ba2004c02d00fa18e400c80210012352c0068b588013006401480210012351c6a483fb168500260168019001a00840078b2509d20024523402d803a006401480210172346c68f8d1d0bfa00b459a80a1038616fa016c021003a00b400f8009154d00b6010801d1a3e020c0798021068a) (ReplayFast.packedGroup 4 0x13444fa803307a21b3409c400b8006003c08683b51b16002a008cd2f155e349a004c003021a003c6c583b5001200f4005cf1100a50026001800f076604341f98d2b099631f2002c00700120014009810d06ba003c00c80588013001c0128003006e003c053809d19950016003800f003a002400b8a93000a09b2004c003003a003c004825f0b1e31dc0a7807700750026382801d001e00540178ab3000a2cfc011858f1a763204047803a800f002c00480068017001c0058011003604342c78d17000604341598d0b04be07f40a7823d1a2a07240e7811b042a04dc13f8c2c8037000c086858f1a2e1bb434c40118016001c08680728017001c01880070006044408682e318ed001e001801b003a024465e4001827600840008007008a00da003c0210276035a000c01f068e008409d83a50016114c0088001000e362c521852f1559008600180011a5200846858341005a3e8c1b980271a5e076c69580290b660032014cf1101e200f2013c0030042342c0138c31005a000469483d31f4600ac0018373010a00346ca80291a4d00b6001802c804f000c013800d0042342c0058b371d920162013c00304ba34bc0108d0b004e00bc7b88003000234a469380291f4600b60058b368053000c1b9838d063a1d42013c0030042011c685401f8022)) (q (ReplayFast.packedGroup 2 0xa540534009800e003c01c8007001e0014006810d005e00241ab8e691b2a0dcc22980110b1e002a008c003021a003c6978d270c7e1a7c3a8400b801e043401d876d1cd100260038df507723ac40038005001a0ee400480031c9211ec7b883b9021a003c01783b5001600ec278801080170ee41b6800b1c92) (ReplayFast.packedGroup 1 0x740078001000607f40024003800e0094001800701ae029a002c007004a000c0048005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28081 : (runProg 6 (evenMask 217) (s28081,get4 s28081 0) p28081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h85 h89 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s28081 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,Z6367,Z1194,Z1194⟩,⟨Z2021,Z7171,Z2021,Z2021⟩,Z2846⟩,⟨⟨(R Z352 u67 67),Z5091,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1399 89),(R Z6783 u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2197,(R Z7421 u77 77),Z2197,Z2197⟩,Z3077⟩,⟨⟨(R Z697 u10 10),Z5287,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1601 96),Z6919,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7562,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3452⟩,⟨⟨Z1014,Z6046,Z1014,Z1014⟩,⟨Z1840,Z7055,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z7790,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3874⟩⟩,⟨⟨⟨Z185,Z4787,Z185,Z185⟩,⟨(R u96 Z1229 96),Z6429,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z7313,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2924 113)⟩,⟨⟨Z404,Z5144,Z404,Z404⟩,⟨(R u96 Z1444 96),Z6804,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z7468 u77 77),Z2229,Z2229⟩,Z3141⟩,⟨⟨(R Z772 u77 77),Z5455,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1636 32),Z6946,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z7602,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3566⟩,⟨⟨Z1034,Z6134,Z1034,Z1034⟩,⟨Z1863,(R Z7081 u77 77),Z1863,Z1863⟩,(R (R Z2676 u114 114) u115 115),Z4056⟩⟩,⟨⟨⟨Z276,Z4916,Z276,Z276⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6717,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7357,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5211,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1486 21),Z6846,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2249 48),Z7494,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3193⟩,⟨⟨(R u2 Z897 2),Z5744,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6970,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7630,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3660⟩,⟨⟨(R u21 Z1104 21),Z6274,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1931 37),Z7104,(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4216⟩⟩,⟨⟨⟨Z310,Z5058,Z310,Z310⟩,⟨(R u89 Z1342 89),Z6742,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2162 u10 10),(R Z7401 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z590,Z5247,Z590,Z590⟩,⟨(R u96 Z1548 96),Z6871,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z7533,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z5969 u77 77),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7016,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2468 48),Z7761,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3761⟩,⟨⟨Z1148,(R Z6326 u77 77),Z1148,Z1148⟩,⟨Z1977,Z7152,Z1977,Z1977⟩,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4769,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1198 u85 85),Z6377,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2025 u101 101),(R Z7297 u77 77),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2865⟩,⟨⟨Z377,Z5104,Z377,Z377⟩,⟨Z1403,(R Z6788 u77 77),Z1403,Z1403⟩,⟨Z2204,(R Z7447 u77 77),Z2204,Z2204⟩,(R Z3101 u128 128)⟩,⟨⟨Z724,Z5292,Z724,Z724⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6928,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2349 48),Z7588,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460⟩,⟨⟨Z1018,Z6063,Z1018,Z1018⟩,⟨Z1846,Z7063,Z1846,Z1846⟩,⟨Z2646,Z7818,Z2646,Z2646⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4808,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z6438,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z7318,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u74 Z501 74),Z5160,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1451 96),Z6811,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,(R Z7472 u77 77),Z2233,Z2233⟩,Z3158⟩,⟨⟨Z777,Z5494,Z777,Z777⟩,⟨(R u32 Z1642 32),Z6953,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z7613,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3591⟩,⟨⟨Z1039,Z6150,Z1039,Z1039⟩,⟨Z1867,Z7088,Z1867,Z1867⟩,(R u113 Z2708 113),Z4088⟩⟩,⟨⟨⟨Z283,Z4924,Z283,Z283⟩,⟨Z1322,Z6724,Z1322,Z1322⟩,⟨Z2130,Z7363,Z2130,Z2130⟩,Z2985⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5216,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1516 u77 77) u85 85),Z6851,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2259 48),Z7498,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5838,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1723,Z6996,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z7736,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3683⟩,⟨⟨Z1134,(R Z6293 u77 77),Z1134,Z1134⟩,⟨Z1950,Z7131,Z1950,Z1950⟩,Z2770,Z4232⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5062,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u74 Z1353 74),Z6747,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2168,(R Z7406 u77 77),Z2168,Z2168⟩,(R u127 Z3031 127)⟩,⟨⟨Z616,Z5259,Z616,Z616⟩,⟨(R u96 Z1558 96),Z6879,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,Z7537,Z2305,Z2305⟩,Z3337⟩,⟨⟨Z990,Z5978,Z990,Z990⟩,⟨Z1796,Z7020,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z7776,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3826⟩,⟨⟨(R u21 Z1160 21),(R Z6335 u77 77),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1988 37),Z7156,(R u37 Z1988 37),(R u37 Z1988 37)⟩,(R u127 Z2815 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z4774,(R (R u2 Z61 2) u10 10),(R (R u2 Z61 2) u10 10)⟩,⟨(R u32 Z1209 32),Z6387,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2029 u101 101),(R Z7302 u77 77),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z2870⟩,⟨⟨Z382,Z5127,Z382,Z382⟩,⟨(R u32 Z1419 32),(R Z6792 u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R Z7451 u77 77),Z2217,Z2217⟩,Z3115⟩,⟨⟨Z738,Z5304,Z738,Z738⟩,⟨(R u32 Z1627 32),(R Z6936 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z7593,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3508⟩,⟨⟨Z1023,Z6105,Z1023,Z1023⟩,⟨Z1851,(R Z7069 u77 77),Z1851,Z1851⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7825,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z6542,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z7325,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5178,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z6815,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,(R Z7477 u77 77),Z2237,Z2237⟩,Z3176⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5658,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z6958,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z7617,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3616⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6166,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u37 Z1873 37),Z7092,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2734,Z4124⟩⟩,⟨⟨⟨Z293,Z4932,Z293,Z293⟩,⟨(R Z1333 u10 10),Z6729,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2135 u73 73),Z7367,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z2994 u114 114)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5224,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z6855,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z7524,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u127 Z3255 127)⟩,⟨⟨Z936,(R Z5895 u77 77),Z936,Z936⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7000,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2456 48),Z7740,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3715⟩,⟨⟨Z1140,(R Z6309 u77 77),Z1140,Z1140⟩,⟨Z1968,Z7135,Z1968,Z1968⟩,Z2780,Z4276⟩⟩,⟨⟨⟨Z330,Z5066,Z330,Z330⟩,⟨Z1380,Z6769,Z1380,Z1380⟩,⟨(R u74 Z2172 74),(R Z7410 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3049 u115 115)⟩,⟨⟨Z634,Z5263,Z634,Z634⟩,⟨(R u32 Z1573 32),Z6891,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2312 37),Z7548,(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3397⟩,⟨⟨Z995,Z6018,Z995,Z995⟩,⟨(R (R Z1817 u67 67) u115 115),Z7025,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z7780,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3831⟩,⟨⟨Z1167,Z6349,Z1167,Z1167⟩,⟨(R u37 Z1992 37),Z7160,(R u37 Z1992 37),(R u37 Z1992 37)⟩,Z2823,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4778,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u32 Z1216 32),Z6410,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),(R Z7306 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2890 u128 128)⟩,⟨⟨Z391,Z5140,Z391,Z391⟩,⟨(R u32 Z1430 32),Z6799,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,(R Z7456 u77 77),Z2225,Z2225⟩,(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨Z748,Z5310,Z748,Z748⟩,⟨(R u32 Z1631 32),(R Z6941 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2363 48),Z7598,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3515⟩,⟨⟨Z1028,Z6115,Z1028,Z1028⟩,⟨Z1857,(R Z7076 u77 77),Z1857,Z1857⟩,⟨Z2672,Z7829,Z2672,Z2672⟩,Z4024⟩⟩,⟨⟨⟨Z261,Z4907,Z261,Z261⟩,⟨(R u89 Z1284 89),Z6670,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2076 112),Z7330,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2965⟩,⟨⟨Z518,Z5195,Z518,Z518⟩,⟨Z1476,Z6841,Z1476,Z1476⟩,⟨Z2241,(R Z7482 u77 77),Z2241,Z2241⟩,Z3184⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5732,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z6966,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z7624,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3620⟩,⟨⟨(R u21 Z1099 21),Z6253,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1924,Z7098,Z1924,Z1924⟩,Z2754,Z4196⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4971,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1338 89),Z6734,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2142,Z7378,Z2142,Z2142⟩,Z2999⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5231,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z6866,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z7528,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5954,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7005,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2462 48),Z7751,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3733⟩,⟨⟨(R Z1144 u85 85),(R Z6315 u77 77),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1973 u101 101),Z7140,(R Z1973 u101 101),(R Z1973 u101 101)⟩,(R Z2785 u114 114),Z4536⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5070,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1390 89),Z6774,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2183,(R Z7417 u77 77),Z2183,Z2183⟩,Z3056⟩,⟨⟨Z680,Z5272,Z680,Z680⟩,⟨(R u32 Z1578 32),Z6898,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2318,Z7553,Z2318,Z2318⟩,Z3436⟩,⟨⟨Z1004,Z6037,Z1004,Z1004⟩,⟨Z1822,Z7031,Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z7784,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3861⟩,⟨⟨Z1184,Z6362,Z1184,Z1184⟩,⟨Z2002,Z7165,Z2002,Z2002⟩,(R Z2836 u115 115),Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4762,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1195 u85 85),Z6373,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2022,Z7172,Z2022,Z2022⟩,Z2852⟩,⟨⟨Z359,Z5093,Z359,Z359⟩,⟨(R u89 Z1400 89),(R Z6784 u77 77),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2198,(R Z7422 u77 77),Z2198,Z2198⟩,Z3078⟩,⟨⟨(R u74 Z714 74),Z5288,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6922,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7564,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3454⟩,⟨⟨Z1015,Z6047,Z1015,Z1015⟩,⟨Z1843,Z7058,Z1843,Z1843⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z7792,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3875⟩⟩,⟨⟨⟨Z186,Z4802,Z186,Z186⟩,⟨(R u96 Z1232 96),Z6431,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z7315,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2927 113)⟩,⟨⟨Z405,Z5145,Z405,Z405⟩,⟨(R u96 Z1445 96),Z6805,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R Z7469 u77 77),Z2230,Z2230⟩,(R u127 Z3146 127)⟩,⟨⟨(R Z773 u77 77),Z5459,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1637 32),Z6949,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2378 112),Z7603,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3568⟩,⟨⟨Z1036,Z6142,Z1036,Z1036⟩,⟨Z1864,Z7082,Z1864,Z1864⟩,(R (R Z2677 u114 114) u115 115),Z4064⟩⟩,⟨⟨⟨Z277,Z4921,Z277,Z277⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6718,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7358,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z2978⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5212,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R Z1489 u25 25),Z6847,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2253 48),Z7495,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3201⟩,⟨⟨(R u2 Z900 2),Z5745,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),Z7631,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3675⟩,⟨⟨(R u21 Z1105 21),Z6278,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1932 37),Z7106,(R u37 Z1932 37),(R u37 Z1932 37)⟩,Z2763,Z4220⟩⟩,⟨⟨⟨Z320,Z5059,Z320,Z320⟩,⟨(R u89 (R u74 Z1343 74) 89),Z6743,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2164,(R Z7402 u77 77),Z2164,Z2164⟩,(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩,⟨⟨(R Z591 u10 10),Z5253,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1549 96),Z6873,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z7534,Z2295,Z2295⟩,Z3333⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z5970 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7017,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2469 48),Z7764,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3762⟩,⟨⟨(R u21 Z1149 21),(R Z6330 u77 77),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1978 37),Z7153,(R u37 Z1978 37),(R u37 Z1978 37)⟩,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4770,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1199,Z6383,Z1199,Z1199⟩,⟨(R Z2026 u101 101),(R Z7298 u77 77),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2866⟩,⟨⟨Z378,Z5110,Z378,Z378⟩,⟨Z1404,(R Z6789 u77 77),Z1404,Z1404⟩,⟨Z2205,(R Z7448 u77 77),Z2205,Z2205⟩,(R Z3103 u128 128)⟩,⟨⟨Z735,Z5293,Z735,Z735⟩,⟨(R u96 Z1606 96),Z6930,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z7590,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3462⟩,⟨⟨Z1019,Z6066,Z1019,Z1019⟩,⟨Z1847,Z7064,Z1847,Z1847⟩,⟨Z2647,Z7819,Z2647,Z2647⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4811,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z6439,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z7319,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R u74 Z504 74),Z5167,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1452 96),Z6812,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2234,(R Z7473 u77 77),Z2234,Z2234⟩,Z3163⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5524,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z6954,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z7614,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3593⟩,⟨⟨Z1040,Z6153,Z1040,Z1040⟩,⟨Z1868,Z7089,Z1868,Z1868⟩,(R u113 Z2712 113),Z4092⟩⟩,⟨⟨⟨Z287,Z4926,Z287,Z287⟩,⟨Z1325,Z6725,Z1325,Z1325⟩,⟨(R Z2131 u73 73),Z7364,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2988⟩,⟨⟨Z544,Z5217,Z544,Z544⟩,⟨(R u32 Z1520 32),Z6852,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z7499,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5840,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u2 Z1725 2),Z6997,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7737,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3688⟩,⟨⟨Z1137,(R Z6294 u77 77),Z1137,Z1137⟩,⟨Z1962,Z7132,Z1962,Z1962⟩,Z2774,Z4236⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5063,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1360,(R Z6764 u77 77),Z1360,Z1360⟩,⟨(R u74 Z2169 74),(R Z7407 u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u127 Z3032 127)⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨(R u96 Z1559 96),Z6881,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2306 37),Z7538,(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3339⟩,⟨⟨Z991,Z5989,Z991,Z991⟩,⟨(R Z1812 u115 115),Z7021,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2474 112),Z7777,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3828⟩,⟨⟨(R u21 Z1161 21),(R Z6338 u77 77),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1989 37),Z7157,(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z2816,Z4733⟩⟩⟩,⟨⟨⟨⟨Z141,Z4775,Z141,Z141⟩,⟨(R u32 Z1210 32),Z6389,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),(R Z7303 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2872⟩,⟨⟨Z383,Z5133,Z383,Z383⟩,⟨(R u32 Z1420 32),Z6793,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,(R Z7452 u77 77),Z2219,Z2219⟩,(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨Z739,Z5305,Z739,Z739⟩,⟨(R u32 Z1628 32),(R Z6937 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z7594,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3510⟩,⟨⟨Z1024,(R Z6110 u77 77),Z1024,Z1024⟩,⟨Z1852,(R Z7072 u77 77),Z1852,Z1852⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7826,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3988⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4883,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u96 Z1247 96),Z6553,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z7326,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2946⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5183,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1466,Z6816,Z1466,Z1466⟩,⟨Z2238,(R Z7478 u77 77),Z2238,Z2238⟩,Z3180⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5712,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z6961,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z7621,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3617⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z6234 u77 77),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z7093,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2748,Z4148⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4933,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1335 89),Z6730,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2136,Z7368,Z2136,Z2136⟩,(R Z2996 u114 114)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5227,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z6863,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z7525,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 Z3257 127)⟩,⟨⟨Z941,Z5943,Z941,Z941⟩,⟨Z1749,Z7002,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z7748,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3716⟩,⟨⟨Z1141,(R Z6310 u77 77),Z1141,Z1141⟩,⟨Z1969,Z7136,Z1969,Z1969⟩,(R Z2781 u114 114),Z4400⟩⟩,⟨⟨⟨Z334,Z5067,Z334,Z334⟩,⟨(R Z1383 u25 25),Z6770,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u74 Z2177 74),(R Z7413 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3052⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5264,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),Z6892,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u37 Z2313 37),Z7549,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3399⟩,⟨⟨Z997,Z6026,Z997,Z997⟩,⟨Z1818,Z7026,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z7781,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3832⟩,⟨⟨Z1173,Z6350,Z1173,Z1173⟩,⟨(R u37 Z1993 37),Z7162,(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R u127 Z2827 127),Z4739⟩⟩⟩,⟨⟨⟨⟨Z158,Z4779,Z158,Z158⟩,⟨(R u32 Z1218 32),Z6413,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z7307,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2891 u128 128)⟩,⟨⟨Z392,Z5141,Z392,Z392⟩,⟨(R u32 Z1431 32),Z6800,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z7457 u77 77),Z2226,Z2226⟩,(R u127 Z3132 127)⟩,⟨⟨Z749,Z5332,Z749,Z749⟩,⟨(R u32 Z1632 32),(R Z6942 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),Z7599,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3533⟩,⟨⟨Z1029,Z6129,Z1029,Z1029⟩,⟨Z1858,(R Z7077 u77 77),Z1858,Z1858⟩,⟨Z2673,Z7836,Z2673,Z2673⟩,Z4028⟩⟩,⟨⟨⟨Z262,Z4910,Z262,Z262⟩,⟨(R u89 Z1293 89),Z6686,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2083,Z7353,Z2083,Z2083⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨(R u21 Z1480 21),Z6842,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2243 48),(R Z7488 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3189⟩,⟨⟨Z883,Z5733,Z883,Z883⟩,⟨(R u96 Z1653 96),Z6967,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z7625,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3654⟩,⟨⟨(R u21 Z1100 21),Z6255,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1925 37),Z7100,(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4200⟩⟩,⟨⟨⟨Z300,Z5007,Z300,Z300⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6738,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2144,Z7379,Z2144,Z2144⟩,Z3009⟩,⟨⟨Z565,Z5233,Z565,Z565⟩,⟨(R u32 Z1535 32),Z6867,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z7529,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5957,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7006,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2464 48),Z7752,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3758⟩,⟨⟨(R Z1145 u85 85),(R Z6321 u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1974 u101 101),Z7141,(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R Z2786 u114 114),Z4568⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5071,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1394,Z6777,Z1394,Z1394⟩,⟨Z2189,(R Z7418 u77 77),Z2189,Z2189⟩,Z3060⟩,⟨⟨(R Z692 u10 10),Z5280,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1580 32),Z6899,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z7554,Z2327,Z2327⟩,Z3437⟩,⟨⟨Z1005,Z6038,Z1005,Z1005⟩,⟨Z1824,Z7032,Z1824,Z1824⟩,⟨(R (R u112 Z2487 112) u128 128),Z7785,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3862⟩,⟨⟨Z1191,Z6363,Z1191,Z1191⟩,⟨Z2009,Z7166,Z2009,Z2009⟩,Z2840,Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4763,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1196 u85 85),Z6374,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2023,(R Z7293 u77 77),Z2023,Z2023⟩,Z2853⟩,⟨⟨Z365,Z5097,Z365,Z365⟩,⟨(R u89 Z1401 89),(R Z6786 u77 77),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2201,(R Z7444 u77 77),Z2201,Z2201⟩,Z3080⟩,⟨⟨(R u74 Z715 74),Z5289,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),Z6923,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7565,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3455⟩,⟨⟨Z1016,Z6061,Z1016,Z1016⟩,⟨Z1844,Z7059,Z1844,Z1844⟩,⟨Z2628,Z7794,Z2628,Z2628⟩,Z3876⟩⟩,⟨⟨⟨Z187,Z4804,Z187,Z187⟩,⟨(R u96 Z1235 96),Z6434,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z7316,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u74 Z497 74),Z5146,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1446 96),Z6808,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,(R Z7470 u77 77),Z2231,Z2231⟩,(R u127 Z3147 127)⟩,⟨⟨(R Z774 u77 77),Z5476,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1639 32),Z6950,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),Z7604,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3572⟩,⟨⟨Z1037,Z6145,Z1037,Z1037⟩,⟨Z1865,Z7085,Z1865,Z1865⟩,(R (R Z2678 u114 114) u115 115),Z4068⟩⟩,⟨⟨⟨Z281,Z4922,Z281,Z281⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6721,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7360,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z2979⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5213,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1499 89),Z6849,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2254 48),Z7496,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5796,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2432 112),Z7734,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3677⟩,⟨⟨Z1121,Z6282,Z1121,Z1121⟩,⟨(R u37 Z1934 37),Z7128,(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z2764,Z4224⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5060,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u74 Z1347 74),Z6745,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),(R Z7404 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u127 Z3026 127)⟩,⟨⟨(R u74 Z593 74),Z5256,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1556 96),Z6874,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2300 37),Z7535,(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3334⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z5971 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7018,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),Z7765,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R u21 Z1152 21),(R Z6333 u77 77),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1980 37),Z7154,(R u37 Z1980 37),(R u37 Z1980 37)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4771,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1200 u85 85),Z6385,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2027 u101 101),(R Z7300 u77 77),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z2867⟩,⟨⟨Z379,Z5116,Z379,Z379⟩,⟨Z1411,(R Z6790 u77 77),Z1411,Z1411⟩,⟨Z2209,(R Z7449 u77 77),Z2209,Z2209⟩,(R Z3104 u128 128)⟩,⟨⟨Z736,Z5298,Z736,Z736⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6932 u77 77),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2351 48),Z7591,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3465⟩,⟨⟨Z1021,Z6074,Z1021,Z1021⟩,⟨Z1848,Z7066,Z1848,Z1848⟩,⟨Z2648,Z7820,Z2648,Z2648⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4814,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z6533,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z7322,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2936 113)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5172,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1456 96),Z6813,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2235,(R Z7474 u77 77),Z2235,Z2235⟩,Z3165⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5537,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z6955,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z7615,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3614⟩,⟨⟨Z1041,Z6158,Z1041,Z1041⟩,⟨Z1869,Z7090,Z1869,Z1869⟩,(R u113 Z2718 113),Z4100⟩⟩,⟨⟨⟨Z288,Z4928,Z288,Z288⟩,⟨(R (R Z1328 u10 10) u25 25),Z6726,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2133 u73 73),Z7365,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2991⟩,⟨⟨Z548,Z5220,Z548,Z548⟩,⟨(R u32 Z1521 32),Z6853,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z7500,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5879,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u2 Z1727 2),Z6998,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2436 112),Z7738,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3708⟩,⟨⟨Z1138,(R Z6295 u77 77),Z1138,Z1138⟩,⟨Z1963,Z7133,Z1963,Z1963⟩,Z2775,Z4240⟩⟩,⟨⟨⟨Z328,Z5064,Z328,Z328⟩,⟨Z1369,Z6765,Z1369,Z1369⟩,⟨Z2170,(R Z7408 u77 77),Z2170,Z2170⟩,Z3035⟩,⟨⟨Z622,Z5261,Z622,Z622⟩,⟨(R u96 Z1560 96),Z6883,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2310 37),Z7546,(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3394⟩,⟨⟨Z992,Z5991,Z992,Z992⟩,⟨(R (R Z1814 u67 67) u115 115),Z7022,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),Z7778,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3829⟩,⟨⟨(R u21 Z1163 21),(R Z6342 u77 77),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1990 37),Z7158,(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R u127 Z2821 127),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4776,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1212 32),Z6391,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),(R Z7304 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2873⟩,⟨⟨Z385,Z5138,Z385,Z385⟩,⟨(R u32 Z1425 32),Z6796,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,(R Z7454 u77 77),Z2223,Z2223⟩,(R (R (R (R Z3127 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨Z740,Z5307,Z740,Z740⟩,⟨(R u32 Z1629 32),(R Z6939 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z7595,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3512⟩,⟨⟨Z1025,Z6113,Z1025,Z1025⟩,⟨Z1854,(R Z7073 u77 77),Z1854,Z1854⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7827,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3992⟩⟩,⟨⟨⟨Z247,Z4904,Z247,Z247⟩,⟨Z1250,Z6586,Z1250,Z1250⟩,⟨(R u112 Z2073 112),Z7327,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2958⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5184,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1474 21),Z6817,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2239,(R Z7479 u77 77),Z2239,Z2239⟩,Z3181⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5720,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z6962,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z7622,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3618⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6237,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z7094,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2749,Z4172⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4935,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6732,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2138,Z7369,Z2138,Z2138⟩,(R Z2997 u114 114)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5229,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z6864,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z7526,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5951,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1759 u114 114),Z7003,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2460 48),Z7749,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3719⟩,⟨⟨(R Z1142 u85 85),(R Z6313 u77 77),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1971 u101 101),Z7138,(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R Z2782 u114 114),Z4404⟩⟩,⟨⟨⟨Z336,Z5068,Z336,Z336⟩,⟨(R u89 Z1388 89),Z6772,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2180 74),(R Z7414 u77 77),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3054⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5265,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1575 32),Z6894,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,Z7550,Z2314,Z2314⟩,Z3433⟩,⟨⟨Z999,Z6029,Z999,Z999⟩,⟨Z1820,Z7029,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z7782,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3859⟩,⟨⟨Z1180,Z6351,Z1180,Z1180⟩,⟨Z1996,Z7163,Z1996,Z1996⟩,(R u127 Z2828 127),Z4740⟩⟩⟩,⟨⟨⟨⟨Z159,Z4780,Z159,Z159⟩,⟨(R u32 Z1219 32),Z6414,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z7310,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2892 u128 128)⟩,⟨⟨Z398,Z5142,Z398,Z398⟩,⟨(R u32 Z1432 32),Z6801,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R Z7459 u77 77),Z2227,Z2227⟩,(R u127 Z3133 127)⟩,⟨⟨Z768,Z5368,Z768,Z768⟩,⟨(R u32 Z1633 32),(R Z6944 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),Z7600,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3536⟩,⟨⟨Z1030,Z6131,Z1030,Z1030⟩,⟨Z1859,(R Z7078 u77 77),Z1859,Z1859⟩,⟨Z2674,Z7848,Z2674,Z2674⟩,Z4032⟩⟩,⟨⟨⟨Z263,Z4912,Z263,Z263⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6713,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2084,Z7355,Z2084,Z2084⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z522,Z5202,Z522,Z522⟩,⟨(R u21 Z1481 21),Z6843,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2247 48),Z7491,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3190⟩,⟨⟨Z894,Z5738,Z894,Z894⟩,⟨(R u96 Z1655 96),Z6968,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z7626,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3656⟩,⟨⟨(R u21 Z1101 21),Z6266,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1927 37),Z7102,(R u37 Z1927 37),(R u37 Z1927 37)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4204⟩⟩,⟨⟨⟨Z308,Z5036,Z308,Z308⟩,⟨(R u89 Z1340 89),Z6739,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2158 u10 10),Z7393,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187)⟩,⟨⟨(R Z586 u10 10),Z5236,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1546 96),Z6868,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z7530,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z967,Z5958,Z967,Z967⟩,⟨Z1765,Z7007,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z7753,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3759⟩,⟨⟨(R Z1146 u85 85),(R Z6322 u77 77),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1975 u101 101),Z7143,(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z2787,Z4596⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5077,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1397 89),(R Z6779 u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2191,(R Z7419 u77 77),Z2191,Z2191⟩,Z3061⟩,⟨⟨(R Z694 u10 10),Z5281,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z6900,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z7556,Z2333,Z2333⟩,Z3439⟩,⟨⟨Z1009,(R Z6042 u77 77),Z1009,Z1009⟩,⟨Z1828,Z7036,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z7786,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3863⟩,⟨⟨Z1192,Z6365,Z1192,Z1192⟩,⟨Z2010,Z7167,Z2010,Z2010⟩,Z2841,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4768,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1197 u85 85),Z6375,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2024 u101 101),(R Z7294 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2864⟩,⟨⟨Z372,Z5100,Z372,Z372⟩,⟨(R u89 Z1402 89),(R Z6787 u77 77),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2203,(R Z7446 u77 77),Z2203,Z2203⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z721 u77 77),Z5290,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1604 96),Z6925,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7566,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3456⟩,⟨⟨Z1017,Z6062,Z1017,Z1017⟩,⟨Z1845,Z7061,Z1845,Z1845⟩,⟨Z2645,Z7796,Z2645,Z2645⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4807,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z6437,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z7317,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u74 Z498 74),Z5152,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1450 96),Z6809,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R Z7471 u77 77),Z2232,Z2232⟩,Z3156⟩,⟨⟨Z775,Z5477,Z775,Z775⟩,⟨(R u32 Z1640 32),Z6952,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),Z7612,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3589⟩,⟨⟨Z1038,Z6149,Z1038,Z1038⟩,⟨Z1866,Z7086,Z1866,Z1866⟩,(R Z2679 u115 115),Z4080⟩⟩,⟨⟨⟨Z282,Z4923,Z282,Z282⟩,⟨Z1307,Z6722,Z1307,Z1307⟩,⟨Z2110,Z7361,Z2110,Z2110⟩,Z2984⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z5215,(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨(R u89 Z1505 89),Z6850,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),Z7497,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3208 u128 128)⟩,⟨⟨Z920,Z5825,Z920,Z920⟩,⟨Z1712,Z6995,Z1712,Z1712⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7735,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3680⟩,⟨⟨Z1133,Z6290,Z1133,Z1133⟩,⟨Z1943,Z7130,Z1943,Z1943⟩,Z2769,Z4228⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5061,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u74 Z1350 74),Z6746,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,(R Z7405 u77 77),Z2167,Z2167⟩,Z3029⟩,⟨⟨(R u74 Z606 74),Z5258,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1557 96),Z6877,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2304 37),Z7536,(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3335⟩,⟨⟨Z989,Z5974,Z989,Z989⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7019,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),Z7768,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3764⟩,⟨⟨(R u21 Z1159 21),(R Z6334 u77 77),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u37 Z1981 37),Z7155,(R u37 Z1981 37),(R u37 Z1981 37)⟩,(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4773,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1206 32),Z6386,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2028,(R Z7301 u77 77),Z2028,Z2028⟩,Z2869⟩,⟨⟨Z380,Z5122,Z380,Z380⟩,⟨(R u32 Z1414 32),(R Z6791 u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R Z7450 u77 77),Z2212,Z2212⟩,Z3105⟩,⟨⟨Z737,Z5303,Z737,Z737⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6933 u77 77),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2352 48),Z7592,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3467⟩,⟨⟨Z1022,Z6090,Z1022,Z1022⟩,⟨Z1850,(R Z7068 u77 77),Z1850,Z1850⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7822,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3976⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4818,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z6541,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z7323,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5173,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),Z6814,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2236,(R Z7475 u77 77),Z2236,Z2236⟩,Z3167⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5603,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z6957,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z7616,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615⟩,⟨⟨(R u21 Z1044 21),Z6162,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1870,Z7091,Z1870,Z1870⟩,(R (R Z2731 u85 85) u101 101),Z4104⟩⟩,⟨⟨⟨Z289,Z4929,Z289,Z289⟩,⟨(R (R Z1330 u10 10) u25 25),Z6727,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2134 u73 73),Z7366,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z2993 u114 114)⟩,⟨⟨Z557,Z5223,Z557,Z557⟩,⟨(R u32 Z1522 32),Z6854,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z7522,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5883,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u2 Z1730 2),Z6999,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7739,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3710⟩,⟨⟨Z1139,(R Z6298 u77 77),Z1139,Z1139⟩,⟨Z1967,Z7134,Z1967,Z1967⟩,Z2776,Z4248⟩⟩,⟨⟨⟨Z329,Z5065,Z329,Z329⟩,⟨Z1378,Z6766,Z1378,Z1378⟩,⟨(R u74 Z2171 74),(R Z7409 u77 77),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u127 Z3044 127)⟩,⟨⟨Z628,Z5262,Z628,Z628⟩,⟨(R u96 Z1561 96),Z6885,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,Z7547,Z2311,Z2311⟩,Z3395⟩,⟨⟨Z993,Z6014,Z993,Z993⟩,⟨(R (R Z1815 u67 67) u115 115),Z7023,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),Z7779,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3830⟩,⟨⟨(R u21 Z1164 21),(R Z6346 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1991 37),Z7159,(R u37 Z1991 37),(R u37 Z1991 37)⟩,(R u127 Z2822 127),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4777,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1215 32),Z6409,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z7305 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2885⟩,⟨⟨Z386,Z5139,Z386,Z386⟩,⟨(R u32 Z1426 32),Z6797,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,(R Z7455 u77 77),Z2224,Z2224⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z747,Z5308,Z747,Z747⟩,⟨(R u32 Z1630 32),(R Z6940 u77 77),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2362 48),Z7596,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3514⟩,⟨⟨Z1027,Z6114,Z1027,Z1027⟩,⟨Z1856,(R Z7075 u77 77),Z1856,Z1856⟩,⟨Z2671,Z7828,Z2671,Z2671⟩,Z4000⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4906,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u89 Z1281 89),Z6637,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2074 112),Z7328,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2959⟩,⟨⟨Z512,Z5185,Z512,Z512⟩,⟨(R u21 Z1475 21),Z6839,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2240,(R Z7480 u77 77),Z2240,Z2240⟩,Z3182⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5727,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z6964,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z7623,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3619⟩,⟨⟨Z1095,Z6238,Z1095,Z1095⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z7097,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2750,Z4192⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4940,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1337 89),(R Z6733 u77 77),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2139,Z7377,Z2139,Z2139⟩,(R Z2998 u114 114)⟩,⟨⟨(R Z563 u67 67),Z5230,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1533 32),Z6865,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z7527,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5953,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7004,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2461 48),Z7750,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3724⟩,⟨⟨(R Z1143 u85 85),(R Z6314 u77 77),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1972 u101 101),Z7139,(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R Z2783 u114 114),Z4492⟩⟩,⟨⟨⟨Z340,Z5069,Z340,Z340⟩,⟨(R u89 Z1389 89),Z6773,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u74 Z2182 74),(R Z7416 u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3055⟩,⟨⟨Z679,Z5266,Z679,Z679⟩,⟨(R u32 Z1577 32),Z6895,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u37 Z2315 37),Z7551,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3434⟩,⟨⟨Z1002,Z6030,Z1002,Z1002⟩,⟨Z1821,Z7030,Z1821,Z1821⟩,⟨(R u112 Z2483 112),Z7783,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3860⟩,⟨⟨Z1181,Z6361,Z1181,Z1181⟩,⟨Z1997,Z7164,Z1997,Z1997⟩,(R u127 Z2833 127),Z4742⟩⟩⟩,⟨⟨⟨⟨Z184,Z4782,Z184,Z184⟩,⟨(R u32 Z1221 32),Z6421,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z7311,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 Z2921 113)⟩,⟨⟨Z403,Z5143,Z403,Z403⟩,⟨(R u96 Z1440 96),Z6802,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R Z7460 u77 77),Z2228,Z2228⟩,Z3140⟩,⟨⟨(R Z771 u77 77),Z5391,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1634 32),(R Z6945 u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2376 112),Z7601,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3542⟩,⟨⟨Z1031,Z6133,Z1031,Z1031⟩,⟨Z1860,(R Z7080 u77 77),Z1860,Z1860⟩,(R (R Z2675 u114 114) u115 115),Z4052⟩⟩,⟨⟨⟨Z275,Z4913,Z275,Z275⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z6716 u77 77),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7356,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z531,Z5203,Z531,Z531⟩,⟨Z1482,Z6844,Z1482,Z1482⟩,⟨(R u48 Z2248 48),Z7492,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3191⟩,⟨⟨(R u2 Z895 2),Z5743,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6969,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2429 112),Z7627,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3658⟩,⟨⟨(R u21 Z1102 21),Z6270,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1930 37),Z7103,(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4212⟩⟩,⟨⟨⟨Z309,Z5057,Z309,Z309⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6741,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2159 u10 10),(R Z7398 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩,⟨⟨(R Z588 u10 10),Z5241,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1547 96),Z6870,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z7532,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5966,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1770,Z7008,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z7755,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3760⟩,⟨⟨Z1147,(R Z6323 u77 77),Z1147,Z1147⟩,⟨Z1976,Z7144,Z1976,Z1976⟩,Z2797,Z4600⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5083,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1398 89),(R Z6780 u77 77),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2192,(R Z7420 u77 77),Z2192,Z2192⟩,Z3075⟩,⟨⟨Z695,Z5286,Z695,Z695⟩,⟨(R u96 Z1600 96),Z6918,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2342 u101 101),Z7558,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3451⟩,⟨⟨Z1010,Z6045,Z1010,Z1010⟩,⟨Z1830,Z7054,Z1830,Z1830⟩,⟨(R u113 Z2516 113),Z7789,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3864⟩,⟨⟨Z1193,Z6366,Z1193,Z1193⟩,⟨Z2020,Z7168,Z2020,Z2020⟩,Z2843,Z4753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28081 ok28081)
