import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s42649 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 114852675792889672121417788) (lf 9224479997138087886856) (lf 548875)) (node (lf 8191210140627843104918) (lf 878296495538143256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 8043600157037493141532) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 141300800765985) (lf 8389369885) (lf 8389369885))) (node (node (lf 15944059559947) (lf 3375377) (lf 91268994875406) (lf 15944059559947)) (node (lf 128105521160357) (lf 1135001672419401772) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 9371783745845017919518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 10805690382) (lf 1990887) (lf 1990887))) (node (node (lf 82209907429036952849072140) (lf 3375425) (lf 9224119719063502241818) (lf 82209907429036952849072140)) (node (lf 7583703057) (lf 9371648630159615164432) (lf 7583703057) (lf 7583703057)) (node (lf 121509793800333) (lf 9372080991117006307372) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 1157560355171254308) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 32437539397643) (lf 3309933) (lf 8560199085085080240196) (lf 32437539397643)) (node (lf 67624059232283) (lf 7527055291976643887128) (lf 67624059232283) (lf 67624059232283)) (node (lf 12618104422856315822150) (lf 8043744288718243676218) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1684412239320891446) (lf 1157562556744679498) (lf 1684412239320891446) (lf 1684412239320891446)))) (node (node (node (lf 9597689991) (lf 17114816735) (lf 84671790792716) (lf 9597689991)) (node (lf 160532187676709) (lf 878288799225069596) (lf 160532187676709) (lf 160532187676709)) (node (lf 565315) (lf 8043699236229295472668) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 891801246032773128) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552868493) (lf 3490073) (lf 8707773007988211138574) (lf 112711552868493)) (node (lf 1417261) (lf 927843783054745658) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8043564134837543878696) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 882794047717539862) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704491033) (lf 3342663) (lf 9224480007033692536858) (lf 5704491033)) (node (lf 434213) (lf 6715398548333900709904) (lf 434213) (lf 434213)) (node (lf 114912858300615) (lf 9372062977818008420398) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174932143) (lf 1107976778603741222) (lf 16174932143) (lf 16174932143))) (node (node (lf 120409073885339) (lf 3408249) (lf 9076707920249398837318) (lf 120409073885339)) (node (lf 4094074925) (lf 8043681219631762702360) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 8855401035659521736776) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 1126029660020228204) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1188989885655154697) (lf 3162371) (lf 9076680866765797359628) (lf 1188989885655154697)) (node (lf 100617059377319) (lf 963877533110681628) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 6862945487022662680606) (lf 125907571875973) (lf 125907571875973)) (node (lf 778333) (lf 1157509776025010188) (lf 778333) (lf 778333))) (node (node (lf 25840603750411) (lf 3309861) (lf 90170020102166) (lf 25840603750411)) (node (lf 15906349229) (lf 1135020364117164099) (lf 15906349229) (lf 15906349229)) (node (lf 99739700883462732043010058) (lf 7527172394363048755240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608430249) (lf 747686059164614682) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615582834835) (lf 3244369) (lf 9224281854147646013476) (lf 100615582834835)) (node (lf 135802102669463) (lf 6420169582758764707864) (lf 135802102669463) (lf 135802102669463)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 1062957271447273505) (lf 16175177961) (lf 16175177961))) (node (node (lf 6241361933) (lf 3359103) (lf 9224480033421971603530) (lf 6241361933)) (node (lf 4228341815) (lf 6420178592157042720796) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 9298276018015710412876) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 6125057697579801018376) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 9076842996352382992396) (lf 110511187435657)) (node (lf 57727649128457) (lf 819747495654899752) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023060679) (lf 8043591150937750011934) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 1157554856002420748) (lf 1826977) (lf 1826977))) (node (node (lf 113811198828687) (lf 3359023) (lf 9076707893861119770646) (lf 113811198828687)) (node (lf 1433767) (lf 6198790635077291409424) (lf 1433767) (lf 1433767)) (node (lf 100344237589254090412032012) (lf 9298239969427482083368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1630370142566047818) (lf 1157560354500165658) (lf 1630370142566047818) (lf 1630370142566047818))) (node (node (lf 1253401) (lf 3514795) (lf 8560181054193896308774) (lf 1253401)) (node (lf 3825541145) (lf 6862900447727854010392) (lf 3825541145) (lf 3825541145)) (node (lf 14027432137) (lf 9298276005921082507318) (lf 14027432137) (lf 14027432137)) (node (lf 16711852213) (lf 1157554859894734918) (lf 16711852213) (lf 16711852213))) (node (node (lf 52231030431771) (lf 819734301515366416) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325175) (lf 8043537106642709839900) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 9372081014206750490710) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067032763) (lf 7453376393276635529224) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 1597573) (lf 16980598973) (lf 7453124193896525578252) (lf 1597573)) (node (lf 270367) (lf 918841536568459288) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 7527109337371195686940) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 725156514947497992) (lf 14832853149) (lf 14832853149))) (node (node (lf 24740957921293) (lf 3490065) (lf 7453367389375915655182) (lf 24740957921293)) (node (lf 6789194545579406164104) (lf 1135002771931029550) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 9371864810638310735902) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 1157552657113350158) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015053) (lf 3506497) (lf 108861986488346) (lf 97316511015053)) (node (lf 16174686383) (lf 6862900443329807499280) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 9150404811357684154414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 882796797234806822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50029859659787) (lf 3441009) (lf 127556503011396) (lf 50029859659787)) (node (lf 12685107355) (lf 7379508360984463310872) (lf 12685107355) (lf 12685107355)) (node (lf 119311441649815) (lf 9150566947541339553850) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538359) (lf 15839010924) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10134610055) (lf 17114783935) (lf 90169349013516) (lf 10134610055)) (node (lf 99517145063557) (lf 819740898585133084) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 8043744272225569259548) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 17248092168) (lf 6375989279) (lf 6375989279))) (node (node (lf 774704907479523460) (lf 3277083) (lf 129751902421006) (lf 774704907479523460)) (node (lf 11068316686594672459788) (lf 981894683016511560) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7969930299079227113608) (lf 7379508369780556333096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892519) (lf 1157536164975558678) (lf 1892519) (lf 1892519))) (node (node (lf 151738242203672) (lf 3195211) (lf 8707610890496253411364) (lf 151738242203672)) (node (lf 103366442524836) (lf 7896026197850478526480) (lf 103366442524836) (lf 103366442524836)) (node (lf 114912858267791) (lf 9371864822732938641460) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114456239) (lf 1157562554328760358) (lf 17114456239) (lf 17114456239))) (node (node (lf 120409073868947) (lf 3506553) (lf 135253218738246) (lf 120409073868947)) (node (lf 8389107757) (lf 8043708241229526974488) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 9150566955237920948296) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070710259286072) (lf 76974940848136) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 92918464454791) (lf 3227907) (lf 8707754992490189996044) (lf 92918464454791)) (node (lf 819750800968704134) (lf 1116978477548462108) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7822338331541218279556) (lf 9297915704756752678942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 1157516373094875148) (lf 761945) (lf 761945))) (node (node (lf 9961448981879765196810) (lf 3227943) (lf 9224119716864478986262) (lf 9961448981879765196810)) (node (lf 130303739076749) (lf 1144030862041055299) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 9298059825442386935848) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 891801247240732698) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118207768879239) (lf 3408215) (lf 137449960325156) (lf 118207768879239)) (node (lf 855785096552431766) (lf 7379400274593406222360) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5436465169) (lf 7896134305132256542774) (lf 5436465169) (lf 5436465169)) (node (lf 16175145137) (lf 909835981346619425) (lf 16175145137) (lf 16175145137))) (node (node (lf 121508719730843) (lf 3473791) (lf 135255768875116) (lf 121508719730843)) (node (lf 4228309039) (lf 7379409283991684235292) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 9372081009808703979598) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979451) (lf 7231871349203642138632) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7305586271203111387150) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 963862685005930536) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486173319) (lf 8043600158137004769310) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810593) (lf 1157507577135939598) (lf 1810593) (lf 1810593))) (node (node (lf 927837191354318991) (lf 3195187) (lf 135249997512726) (lf 927837191354318991)) (node (lf 105015105872015) (lf 7379382255796850196496) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 9372080988917983051816) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 882795697723179044) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 119307280507017) (lf 3228003) (lf 8560199068592405823526) (lf 119307280507017)) (node (lf 12416639145) (lf 8043492068447412797464) (lf 12416639145) (lf 12416639145)) (node (lf 14027399313) (lf 8855337977568157040698) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461781422292) (lf 1126008769299300422) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 86440483642843358226989070) (lf 954842291477438480) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9371806279240076607646) (lf 8043555121041219354652) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029609626) (lf 9298276025712291807322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 138005018534075) (lf 8560199052099731406856) (lf 138005018534075) (lf 138005018534075))))) (node (node (node (node (lf 106662426886276) (lf 69827243728991) (lf 9076437672385918910476) (lf 106662426886276)) (node (lf 1319071) (lf 963877532842246168) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 8043618171436002656284) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 725162012505718792) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887652997286160605194) (lf 3293461) (lf 9224254820455253835790) (lf 9887652997286160605194)) (node (lf 8560118009301034123400) (lf 918841538581725238) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 8855419026968287068190) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941733) (lf 1157560353694859278) (lf 1941733) (lf 1941733))) (node (node (lf 6493974569610265067656) (lf 3195205) (lf 111061009776666) (lf 6493974569610265067656)) (node (lf 11879653521) (lf 7822131135164449013776) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 8855337970971087274030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994217999302828) (lf 909818394999078950) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10404368998033204142090) (lf 3539313) (lf 8707908145663846449220) (lf 10404368998033204142090)) (node (lf 16845889723) (lf 8043600154838469885976) (lf 16845889723) (lf 16845889723)) (node (lf 135804116066455) (lf 9298239979323086733370) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 16778535034) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 13355901063) (lf 1056895) (lf 7305658327697637818380) (lf 13355901063)) (node (lf 1026915284316102788) (lf 900827138327379996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11953868503918762827842) (lf 9298140883638609985564) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587355) (lf 1157554855733985288) (lf 17114587355) (lf 17114587355))) (node (node (lf 918828892453707908) (lf 3359007) (lf 9224416950041839468558) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 1080976068271767619) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262142083443753096) (lf 9150404808059149271080) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1157552657650221078) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3375437) (lf 8707745998485074772004) (lf 47830836387863)) (node (lf 3691307031) (lf 9371864802941729341456) (lf 3691307031) (lf 3691307031)) (node (lf 113813078204559) (lf 9372080995515052818484) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654084542638) (lf 909834881834975265) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 981886983818403986) (lf 3244411) (lf 127556905664586) (lf 981886983818403986)) (node (lf 12685107357) (lf 9150566928849641881624) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 9372026963314640552008) (lf 8120901657) (lf 8120901657)) (node (lf 16712130777) (lf 78074452492296) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 110512261111943) (lf 3293443) (lf 8560199054298754662412) (lf 110512261111943)) (node (lf 1035927981531652230) (lf 837756396606275614) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 6715398556030482104350) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 891801246301208588) (lf 729121) (lf 729121))) (node (node (lf 96216999387271) (lf 3424553) (lf 9076680872263355498518) (lf 96216999387271)) (node (lf 1360121175547961358) (lf 1117024657037197379) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 119860593516738) (lf 9298086847040151207976) (lf 119860593516738) (lf 119860593516738)) (node (lf 9150666052579048063144) (lf 1157536165243994138) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118209782145171) (lf 3391835) (lf 7453367402570055188518) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 8043483061248158040088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7583965257) (lf 8855401025763917086774) (lf 7583965257) (lf 7583965257)) (node (lf 2023667) (lf 13288874054) (lf 2023667) (lf 2023667))) (node (node (lf 8117414157133615939724) (lf 878285499884830736) (lf 9224480049914646020200) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 7895918118056491204636) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844770185290) (lf 9372081013107238862932) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827243630683) (lf 8560036922513145774088) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 7379454317793767399556) (lf 3195149) (lf 9224047654872394416142) (lf 7379454317793767399556)) (node (lf 97318121824393) (lf 1134999473396146216) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 7527109338470707314718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105553) (lf 747686058359308302) (lf 2105553) (lf 2105553))) (node (node (lf 26939175854093) (lf 3326259) (lf 9224434968838395494422) (lf 26939175854093)) (node (lf 3288719405) (lf 8855121781696298680336) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 7527172396562072010796) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 11006148641) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972865490711134344) (lf 3178857) (lf 129753513033766) (lf 972865490711134344)) (node (lf 12416622745) (lf 9371657641756916432920) (lf 12416622745) (lf 12416622745)) (node (lf 1531274456747122756) (lf 8043699252721969889338) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 1135040162306883764) (lf 1157552661139882058) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 86441664369572614550765582) (lf 1116971880478695440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516129) (lf 7379481341585722294300) (lf 516129) (lf 516129)) (node (lf 6241869901) (lf 9372063014101892137072) (lf 6241869901) (lf 6241869901)) (node (lf 1135045111048782010) (lf 129751499767816) (lf 1135045111048782010) (lf 1135045111048782010))))) (node (node (node (node (lf 11074117765) (lf 14093889002893577273406) (lf 7453160222693544607756) (lf 11074117765)) (node (lf 1351717) (lf 1134990677303123992) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 9371783744745506291740) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 747686057956655112) (lf 6376087639) (lf 6376087639))) (node (node (lf 86321394720901) (lf 3326231) (lf 9076689875064563744782) (lf 86321394720901)) (node (lf 12483674284) (lf 1135007169977540662) (lf 12483674284) (lf 12483674284)) (node (lf 128106595147913) (lf 9298239963929923944478) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876133) (lf 738678859641421846) (lf 1876133) (lf 1876133))) (node (node (lf 7674638256168252833928) (lf 3162439) (lf 135250265948186) (lf 7674638256168252833928)) (node (lf 20535754804) (lf 6862945479326081286160) (lf 20535754804) (lf 20535754804)) (node (lf 12322848423588720623686) (lf 9150548926545760272430) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175128783) (lf 1044926383820439590) (lf 16175128783) (lf 16175128783))) (node (node (lf 102815008792731) (lf 3277175) (lf 9224480030123436720196) (lf 102815008792731)) (node (lf 4094124085) (lf 8043618169236979400728) (lf 4094124085) (lf 4094124085)) (node (lf 1108004270018969750) (lf 8855355999663247949896) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 135805189939383) (lf 1157562558757945448) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 40133852274697) (lf 2105599) (lf 9224119711366920847372) (lf 40133852274697)) (node (lf 1324087980348211239) (lf 927848736091652124) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9372062967922403770396) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 725157614727577612) (lf 14967038111) (lf 14967038111))) (node (node (lf 25839664226315) (lf 3178789) (lf 84672461881366) (lf 25839664226315)) (node (lf 12684992677) (lf 954876376337989699) (lf 12684992677) (lf 12684992677)) (node (lf 43435877294091) (lf 8043618178033072422952) (lf 43435877294091) (lf 43435877294091)) (node (lf 66527500509225) (lf 1157560354231730198) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1252047977422454807) (lf 3539277) (lf 111061680865316) (lf 1252047977422454807)) (node (lf 65424633159703) (lf 9372080975723843518480) (lf 65424633159703) (lf 65424633159703)) (node (lf 14966972615) (lf 9297996782744185028662) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132188991536) (lf 13154656324) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 4093878299) (lf 3441021) (lf 8707908148962381332554) (lf 4093878299)) (node (lf 16980091061) (lf 9372062965723380514840) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 8855419052257054507084) (lf 14564384921) (lf 14564384921)) (node (lf 136905775325369) (lf 7305586267904576503816) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 127552744914956) (lf 92919001325701)) (node (lf 57727112241189) (lf 981871586225709086) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468220762355195970) (lf 6715425577628246376478) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827037) (lf 1044923633632083980) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 3440941) (lf 8707754997987748134934) (lf 113811198713999)) (node (lf 1450159) (lf 1135043458626453624) (lf 1450159) (lf 1450159)) (node (lf 59928551710733) (lf 8855419032465845207080) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 1157552657918656538) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7896026205551489900690) (lf 3408225) (lf 9076680881059448520742) (lf 7896026205551489900690)) (node (lf 8120639543) (lf 6198817661073102192664) (lf 8120639543) (lf 8120639543)) (node (lf 14027448525) (lf 9371927874227233570870) (lf 14027448525) (lf 14027448525)) (node (lf 16980533429) (lf 1044943976006484038) (lf 16980533429) (lf 16980533429))) (node (node (lf 34636696870935) (lf 756683906732064784) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325087) (lf 9297870667660967264284) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139035) (lf 9150666042126304673878) (lf 138003542139035) (lf 138003542139035)) (node (lf 13946306040904549089338) (lf 107761266884616) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 1812062219) (lf 3326221) (lf 90169483231246) (lf 1812062219)) (node (lf 128104447402121) (lf 927836086473351212) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 8043618172535514284062) (lf 40136939708425) (lf 40136939708425)) (node (lf 23757406274) (lf 891801246435426318) (lf 23757406274) (lf 23757406274))) (node (node (lf 44531361882121) (lf 3391803) (lf 7305658335394219212826) (lf 44531361882121)) (node (lf 3288702993) (lf 5829873768000938803216) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 8855419034664868462636) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749316948012) (lf 1157552658589745188) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1269787) (lf 3359083) (lf 9224434977634488516646) (lf 1269787)) (node (lf 16711622809) (lf 7895963151853741735960) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 9150512904345811009594) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 1107996569813041226) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014031999119) (lf 878287699444989976) (lf 105014031999119) (lf 105014031999119)) (node (lf 466977) (lf 8043591149838238384156) (lf 466977) (lf 466977)) (node (lf 8389369941) (lf 88520082333708) (lf 8389369941) (lf 8389369941)) (node (lf 68727732019261) (lf 9076842994153359736840) (lf 68727732019261) (lf 68727732019261)))))) (node (node (node (node (node (lf 17314627594) (lf 14020102025498287898684) (lf 5682236762817187397644) (lf 17314627594)) (node (lf 8191210140627843104910) (lf 783709902542848024) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 9150404801462079504412) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 141303082745889) (lf 14832853205) (lf 14832853205))) (node (node (lf 42332338626571) (lf 3408145) (lf 8560036925811680657422) (lf 42332338626571)) (node (lf 128104447385737) (lf 918829986596020270) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 7896107270340352737310) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892547) (lf 9530515470) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849072136) (lf 3408193) (lf 7453367395972985421850) (lf 82209907429036952849072136)) (node (lf 11879702701) (lf 6198817656675055681552) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 7379508373079091216430) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 1125990074983677985) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50029725442059) (lf 3342701) (lf 8707773037675025088580) (lf 50029725442059)) (node (lf 67624193450011) (lf 7895990173451506008088) (lf 67624193450011) (lf 67624193450011)) (node (lf 12617996333166656798742) (lf 9298122885732774887482) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1684415537855774774) (lf 15570108449) (lf 1684415537855774774) (lf 1684415537855774774)))) (node (node (node (lf 10134560903) (lf 17114816703) (lf 9076491715581447454732) (lf 10134560903)) (node (lf 99517413531813) (lf 756690503801831452) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9371864809538799108124) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 1157533965012746248) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3522841) (lf 9076707889463073259534) (lf 95118293049477)) (node (lf 26941055082509) (lf 981891933633462330) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8855220874082240544808) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1157532866440626198) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704687641) (lf 3457353) (lf 7231871364596804927524) (lf 5704687641)) (node (lf 3825639461) (lf 7379508356586416799760) (lf 3825639461) (lf 3825639461)) (node (lf 14027448523) (lf 9372080992216517935150) (lf 14027448523) (lf 14027448523)) (node (lf 17114652879) (lf 1157560355305472038) (lf 17114652879) (lf 17114652879))) (node (node (lf 102815008776339) (lf 3424633) (lf 9224281872839343685702) (lf 102815008776339)) (node (lf 4094074909) (lf 7896125281440327368728) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 9150548940839411433544) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 1157562559026380908) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1188989886728896521) (lf 3187075) (lf 9224254819355742208012) (lf 1188989886728896521)) (node (lf 96218610196615) (lf 981870486714081308) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 7379454321087469649950) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 738678858970333196) (lf 778329) (lf 778329))) (node (node (lf 43432789794827) (lf 3326245) (lf 7305658333195195957270) (lf 43432789794827)) (node (lf 15906218125) (lf 1144027563506122819) (lf 15906218125) (lf 15906218125)) (node (lf 99740291179273090748661770) (lf 7822320299542938452008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 1157516374034399258) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118207768879251) (lf 3391829) (lf 127554355527716) (lf 118207768879251)) (node (lf 105015642742935) (lf 6641530511643681980440) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436465229) (lf 7896125297933001785398) (lf 5436465229) (lf 5436465229)) (node (lf 16175177937) (lf 1157554859760517188) (lf 16175177937) (lf 16175177937))) (node (node (lf 85837127663781805736280076) (lf 3383707) (lf 129757942218856) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 6641539521041959993372) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 9372062994310682837068) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 7231862342004387381256) (lf 2056315) (lf 2056315)))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 9224434963340837355532) (lf 110512261177481)) (node (lf 89462576903014139050622984) (lf 900812289283219496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118210990497927) (lf 6863008537417445982238) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 1107974028415385612) (lf 1810649) (lf 1810649))) (node (node (lf 783713206245908614) (lf 3457327) (lf 9224281846451064619030) (lf 783713206245908614)) (node (lf 12819226767) (lf 6346364587667236257808) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 9372026945722454507560) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1157562553523453978) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 3539297) (lf 8707755006783841157158) (lf 1677910025)) (node (lf 8120639529) (lf 7379409281792660979736) (lf 8120639529) (lf 8120639529)) (node (lf 16174948557) (lf 9372062982216054931510) (lf 16174948557) (lf 16174948557)) (node (lf 16980418773) (lf 1107994370789785670) (lf 16980418773) (lf 16980418773))) (node (node (lf 34636696838159) (lf 837748700024881168) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9371702679952213475356) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967399051466) (lf 9150666044325327929434) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578857179) (lf 108860778528776) (lf 140204578857179) (lf 140204578857179))))) (node (node (node (node (lf 1204359) (lf 16980484317) (lf 78074720927756) (lf 1204359)) (node (lf 270365) (lf 927848735823216664) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 7600896313666168111132) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 1157502079175065608) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3522833) (lf 107761669537806) (lf 42333143965709)) (node (lf 8560118009301034123428) (lf 900818886352986164) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 8043708244528061857822) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908965) (lf 1062938032275816462) (lf 1908965) (lf 1908965))) (node (node (lf 97316511015049) (lf 3522881) (lf 8560181047596826542106) (lf 97316511015049)) (node (lf 11879686313) (lf 7379409277394614468624) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 8043618181331607306286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1157532867514368038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 50031738740763) (lf 3457393) (lf 129755526299716) (lf 50031738740763)) (node (lf 16845873339) (lf 7896017195049270280216) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415255) (lf 9298140900131284402234) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672231) (lf 17248911468) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 11208351879) (lf 140204310257855) (lf 8707601870102859120652) (lf 11208351879)) (node (lf 99517413499013) (lf 837755297094647836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 9371909845535072895004) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 1044923633363648520) (lf 8523603999) (lf 8523603999))) (node (node (lf 918820095555379332) (lf 3293467) (lf 135249460641806) (lf 918820095555379332)) (node (lf 11068532865974057410596) (lf 1080973869248479299) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8560226109437932765320) (lf 7379517376979811090472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 10805755926) (lf 16577781959) (lf 16577781959))) (node (node (lf 151738242203676) (lf 3244363) (lf 7453367401470543560740) (lf 151738242203676)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 14027448463) (lf 8043744285419708792884) (lf 14027448463) (lf 14027448463)) (node (lf 139654084739278) (lf 891820483057057825) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 837756402579759250) (lf 3539321) (lf 137452242026566) (lf 837756402579759250)) (node (lf 8389107741) (lf 8043744270026546003992) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 9298140907827865796680) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 9076428662987640897544) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 9076689873965052117004) (lf 110510650499207)) (node (lf 1035927981531660455) (lf 1134992876326379548) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8412634141899923931268) (lf 9371702681051725103134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761937) (lf 882794047046451212) (lf 761937) (lf 761937))) (node (node (lf 9961593097067841052682) (lf 3260711) (lf 7453367393773962166294) (lf 9961593097067841052682)) (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 981897982156300482) (lf 9371846801737359360040) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132506789159081) (lf 1157533966220705818) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782161559) (lf 3424599) (lf 9224416962136467374116) (lf 118209782161559)) (node (lf 1107989974287311014) (lf 7526974227183351070744) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5436448841) (lf 7896161326730020814902) (lf 5436448841) (lf 5436448841)) (node (lf 16174948529) (lf 909835987185123398) (lf 16174948529) (lf 16174948529))) (node (node (lf 846764701413228684) (lf 3506559) (lf 137454792163436) (lf 846764701413228684)) (node (lf 4228309023) (lf 7526983236581629083676) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 9371909876321398472788) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732002907) (lf 7305658325498614562824) (lf 68727732002907) (lf 68727732002907)))) (node (node (node (lf 7379454313395251101828) (lf 3293449) (lf 7453160223793056235534) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 981891932425502760) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466157489772093634) (lf 9150404802561591132190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777873) (lf 725164211931660302) (lf 1777873) (lf 1777873))) (node (node (lf 927837191354310790) (lf 3227955) (lf 137449020801046) (lf 927837191354310790)) (node (lf 12819226791) (lf 7526956208386795044880) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 7896026213243641315372) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564993069) (lf 891802896977936420) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119309428007063) (lf 3260771) (lf 8707773021182350671910) (lf 119309428007063)) (node (lf 12416639129) (lf 8855148807692109463576) (lf 12416639129) (lf 12416639129)) (node (lf 16174948497) (lf 9150485882748046737466) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461781422260) (lf 1157562556476244038) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 86441664234464075638292494) (lf 963849490866397200) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 9297933718055750565916) (lf 516157) (lf 516157)) (node (lf 1126020867820175514) (lf 9372063002007264231514) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1144052860663513306) (lf 8707773004689676255240) (lf 1144052860663513306) (lf 1144052860663513306))))) (node (node (node (node (lf 9463472261) (lf 69827243728959) (lf 9224011624975863758860) (lf 9463472261)) (node (lf 1319069) (lf 981868287690825752) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 8855274910680699322396) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 1157507576733286408) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797112474236461066) (lf 3211543) (lf 7453376396575170412558) (lf 9887797112474236461066)) (node (lf 8560118009301034107016) (lf 963877534855512118) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614601) (lf 9150566932148176764958) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 1125977980355747854) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674566190327676371080) (lf 3227973) (lf 8560199061995336056858) (lf 7674566190327676371080)) (node (lf 16174686377) (lf 7895918111459421437968) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9150485876150976970798) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 1157536166049300518) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10404369013426366930954) (lf 3211639) (lf 9076843027138708570180) (lf 10404369013426366930954)) (node (lf 138001528610971) (lf 8855256894083166552088) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108007568621101254) (lf 9372026955618059157562) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204310421687) (lf 17249026170) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13356032135) (lf 1056893) (lf 7453232280287582666764) (lf 13356032135)) (node (lf 1026919682362613892) (lf 918820090991370268) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459208065542299714) (lf 9371927859933582409756) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967070879) (lf 1107974028146950152) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980976582788) (lf 3408159) (lf 9076861011850404134926) (lf 7527046286980976582788)) (node (lf 11879686309) (lf 1135019264605519939) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 9371765736944066543656) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1062938032812687382) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47832447000599) (lf 3391821) (lf 9224254832549881741348) (lf 47832447000599)) (node (lf 7986405415) (lf 9371909838938003128336) (lf 7986405415) (lf 7986405415)) (node (lf 14966972619) (lf 7896044233139708969014) (lf 14966972619) (lf 14966972619)) (node (lf 139653413453998) (lf 909834887673495620) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 981886983952621714) (lf 3375485) (lf 129755928952906) (lf 981886983952621714)) (node (lf 16980091067) (lf 9371927857734559154200) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 9372062992111659581512) (lf 14564384981) (lf 14564384981)) (node (lf 16712130745) (lf 9076437670186895654920) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 8707773006888699510796) (lf 84122371432581)) (node (lf 1384489) (lf 878304192522305566) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 6862972508620426952734) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056849) (lf 909815644810723340) (lf 1056849) (lf 1056849))) (node (node (lf 113809185431687) (lf 3457321) (lf 7453376400973216923670) (lf 113809185431687)) (node (lf 11142112670088899641358) (lf 1135039055815114819) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679437) (lf 8855401018067335692328) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 10805788698) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782210711) (lf 3440987) (lf 107763280150566) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 9150287705672744402968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5436416017) (lf 9150548930943806783542) (lf 5436416017) (lf 5436416017)) (node (lf 2056435) (lf 13288611910) (lf 2056435) (lf 2056435))) (node (node (lf 990895282853224588) (lf 702640711203520528) (lf 9224480052113669275756) (lf 990895282853224588)) (node (lf 8523341855) (lf 8043492070646436053020) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955624935450) (lf 8855419057754612645974) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 69827243630651) (lf 8707610875103090622472) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 1006739467) (lf 3244301) (lf 84671925010446) (lf 1006739467)) (node (lf 128104984289447) (lf 783720897659125804) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 7600896314765679738910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1712289) (lf 1157516373229092878) (lf 1712289) (lf 1712289))) (node (node (lf 44531361898509) (lf 3359031) (lf 9224480004834669281302) (lf 44531361898509)) (node (lf 3288719377) (lf 9150269686876188377104) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629963) (lf 8043699245025388494892) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 11007172644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878685320454294) (lf 3211625) (lf 135251071254566) (lf 972878685320454294)) (node (lf 16711622837) (lf 6641584554839210524696) (lf 16711622837) (lf 16711622837)) (node (lf 14564368581) (lf 9298077849736501100602) (lf 14564368581) (lf 14564368581)) (node (lf 1135043460841767092) (lf 1062960569982205985) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 87421577519247) (lf 1134986279256612880) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 8043564128240474112028) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 9372081028500401651824) (lf 8389369947) (lf 8389369947)) (node (lf 1144052310303523002) (lf 135249057988616) (lf 1144052310303523002) (lf 1144052310303523002))))) (node (node (node (node (lf 13221601413) (lf 14093889002893308837950) (lf 82472767504396) (lf 13221601413)) (node (lf 29140078370853) (lf 1135014318682636312) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 8043681221830785957916) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 1157516372826439688) (lf 6376087631) (lf 6376087631))) (node (node (lf 95117487743109) (lf 3408153) (lf 9224263827654508593166) (lf 95117487743109)) (node (lf 1425580) (lf 1144014369366499382) (lf 1425580) (lf 1425580)) (node (lf 128107132035269) (lf 9372026940224896368670) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1157515274254319638) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 3211591) (lf 137449289236506) (lf 10403111059)) (node (lf 20535787572) (lf 9297915697060171284496) (lf 20535787572) (lf 20535787572)) (node (lf 100948774286038799349235726) (lf 9371909855430677545006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175128751) (lf 1157552658723962918) (lf 16175128751) (lf 16175128751))) (node (node (lf 120407194837147) (lf 3309943) (lf 111063962566726) (lf 120407194837147)) (node (lf 4094124077) (lf 7527172385566955733016) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 9298077857433082495048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957968363734) (lf 1108015261510713452) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 40134926016521) (lf 2105597) (lf 7453367388276404027404) (lf 40134926016521)) (node (lf 161631296618535) (lf 954848888547205148) (lf 161631296618535) (lf 161631296618535)) (node (lf 125907840344261) (lf 9372080982320913285148) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 725162012774154252) (lf 17114587343) (lf 17114587343))) (node (node (lf 25840603766799) (lf 3195173) (lf 7231862349700968775702) (lf 25840603766799)) (node (lf 11611185293) (lf 963883575726948419) (lf 11611185293) (lf 11611185293)) (node (lf 58829040082955) (lf 8855274917277769089064) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621357445551554600) (lf 1125988427595989014) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1252047979033067543) (lf 3359055) (lf 8560199067492894195748) (lf 1252047979033067543)) (node (lf 93696104730989123407757334) (lf 5829873772398985314328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13893165199) (lf 7896107283534492270646) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 17248583748) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 6241361947) (lf 3473789) (lf 9076843030437243453514) (lf 6241361947)) (node (lf 12684992669) (lf 9372080980121890029592) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 9298140910026889052236) (lf 14564368585) (lf 14564368585)) (node (lf 16712016089) (lf 82472499068936) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 110511187370117) (lf 3449251) (lf 129751768203276) (lf 110511187370117)) (node (lf 57727649128487) (lf 981891931754414110) (lf 57727649128487) (lf 57727649128487)) (node (lf 1468220762757849154) (lf 6862999530218191224862) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827033) (lf 1157552656979132428) (lf 1827033) (lf 1827033))) (node (node (lf 96217938911367) (lf 3457325) (lf 111060741341206) (lf 96217938911367)) (node (lf 11879702695) (lf 1144052856904466556) (lf 11879702695) (lf 11879702695)) (node (lf 59928820162573) (lf 9150566937645734903848) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255283307) (lf 1062938033081122842) (lf 8255283307) (lf 8255283307))) (node (node (lf 7896026202252887867526) (lf 3440993) (lf 9224254833649393369126) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 6346391613663047041048) (lf 3825639465) (lf 3825639465)) (node (lf 14027448521) (lf 9150666024534118629430) (lf 14027448521) (lf 14027448521)) (node (lf 16309199029) (lf 1157552660871446598) (lf 16309199029) (lf 16309199029))) (node (node (lf 52228882915351) (lf 774698305241579536) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325179) (lf 9371657643955939688476) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 9298239994716249522262) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204713140467) (lf 8560172030501967134728) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 5033287691) (lf 3162383) (lf 7231871352502177021966) (lf 5033287691)) (node (lf 97318121808009) (lf 981891932693938220) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874311) (lf 8855274911780210950174) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 1157533965415399438) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398537) (lf 3473723) (lf 91269800181786) (lf 44533509398537)) (node (lf 7583703085) (lf 6862891436130552741904) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 9372026947921477763116) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845393964) (lf 1062939679260966945) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 17044376608779) (lf 3178861) (lf 108864805060676) (lf 17044376608779)) (node (lf 1531963) (lf 8043537104443686584344) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 9298086856935755857978) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 1157560357721391178) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218043535) (lf 711652308504789016) (lf 122606218043535) (lf 122606218043535)) (node (lf 401441) (lf 6863008536317934354460) (lf 401441) (lf 401441)) (node (lf 6241820701) (lf 88520216551438) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227553884) (lf 9224416946743304585224) (lf 14020102025499227553884) (lf 14020102025499227553884)))))) (node (node (node (node (node (lf 1106053) (lf 16980599021) (lf 6124958620587021942796) (lf 1106053)) (node (lf 8191210140627843072142) (lf 819738699561877528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 9371765730346996776988) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 141303753916449) (lf 14832853197) (lf 14832853197))) (node (node (lf 24740957888523) (lf 3440913) (lf 8707610878401625505806) (lf 24740957888523)) (node (lf 128104984289417) (lf 981891932828155950) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 8043681222930297585694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 17248141326) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429036952849055752) (lf 3440961) (lf 107762474844186) (lf 82209907429036952849055752)) (node (lf 11879702697) (lf 6346391609265000529936) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629901) (lf 7600878309163263246382) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 1125990077601628196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50031738724379) (lf 3285391) (lf 9076707919149887209540) (lf 50031738724379)) (node (lf 8254873627) (lf 8043564126041450856472) (lf 8254873627) (lf 8254873627)) (node (lf 12618104422856315822102) (lf 9371909862027747311674) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204444672243) (lf 15570575464) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11208302727) (lf 140204578693311) (lf 7231862344203410636812) (lf 11208302727)) (node (lf 95119098552453) (lf 774704902311346204) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 8043708243428550230044) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 909815644542287880) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 3195163) (lf 9224281842053018107918) (lf 112711552835717)) (node (lf 59926672416805) (lf 918844288233209928) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 9297942731852075089960) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023655) (lf 1157533965952270358) (lf 2023655) (lf 2023655))) (node (node (lf 5704687645) (lf 3490121) (lf 7453232293481722200100) (lf 5704687645)) (node (lf 12416622757) (lf 7379517363785671557136) (lf 12416622757) (lf 12416622757)) (node (lf 114912858300559) (lf 7896026217641687826484) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114652847) (lf 1125991174495322145) (lf 17114652847) (lf 17114652847))) (node (node (lf 120407194820755) (lf 3449251) (lf 127556637229126) (lf 120407194820755)) (node (lf 8389107765) (lf 9371864807339775852568) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 9371909869724328706120) (lf 5973401625) (lf 5973401625)) (node (lf 9372058511608756486326) (lf 1157562559697469558) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1188989886728962057) (lf 3195139) (lf 7453376395475658784780) (lf 1188989886728962057)) (node (lf 127005875314855) (lf 981891931620196380) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 7895963155152276619294) (lf 117111747289221) (lf 117111747289221)) (node (lf 778321) (lf 1157515273583230988) (lf 778321) (lf 778321))) (node (node (lf 43433863536651) (lf 3162407) (lf 7453232285785140805654) (lf 43433863536651)) (node (lf 130304007577741) (lf 963886874261880899) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291233316286277107722) (lf 7896107275837910876200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 128108474212521) (lf 882794047985975322) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985504407) (lf 3424597) (lf 129753378816036) (lf 100615985504407)) (node (lf 135802505322663) (lf 6715317487938654404632) (lf 135802505322663) (lf 135802505322663)) (node (lf 5436465225) (lf 9298077847537477845046) (lf 5436465225) (lf 5436465225)) (node (lf 16175177905) (lf 1157560357318737988) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914386186381) (lf 3408255) (lf 135255500439656) (lf 103914386186381)) (node (lf 4228341791) (lf 6715326497336932417564) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 9372081008709192351820) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979499) (lf 7453223270889304653832) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 110512261243017) (lf 3178761) (lf 9224479999337111142412) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 918826688061136936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023109831) (lf 7379517371482252951582) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 1125988426924900364) (lf 1810641) (lf 1810641))) (node (node (lf 927828394321764486) (lf 3506479) (lf 127553416003606) (lf 927828394321764486)) (node (lf 1564847) (lf 6641512492847125954576) (lf 1564847) (lf 1564847)) (node (lf 100344827939109294114897932) (lf 9298275998224501112872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 747687708901818404) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84628054252200188107210760) (lf 3162467) (lf 9224263840848648126502) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 7526983234382605828120) (lf 8120639513) (lf 8120639513)) (node (lf 14027432081) (lf 9372080996614564446262) (lf 14027432081) (lf 14027432081)) (node (lf 16980418741) (lf 1157560357452955718) (lf 16980418741) (lf 16980418741))) (node (node (lf 52228882882575) (lf 900799095143686160) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 6862963500321660567580) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253801626) (lf 9298239996915272777818) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204578857147) (lf 9224263824355973709832) (lf 140204578857147) (lf 140204578857147))))) (node (node (node (node (lf 1597575) (lf 9445872513899808129212) (lf 8559928838321111941132) (lf 1597575)) (node (lf 270361) (lf 954846689523949592) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 7822257242551085383708) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 725157614459142152) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217707533) (lf 3178773) (lf 8707745986390446866446) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 981891933230809140) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 8043735266125826129950) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1157554856136638478) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3547567) (lf 8707755000186771390490) (lf 97316510998665)) (node (lf 11879686289) (lf 7526983229984559317008) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 9297996778346138517550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399366860) (lf 891803996489564198) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 50031738707979) (lf 3482023) (lf 135253084520516) (lf 50031738707979)) (node (lf 138001394393243) (lf 7379517368183718068248) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068487) (lf 9371927876426256826426) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 16510099574) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13355835527) (lf 9445881521099733975230) (lf 9224110704167666089996) (lf 13355835527)) (node (lf 810742502202318980) (lf 878304192388087836) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 8855419025868775440412) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 1157552656710696968) (lf 14967070935) (lf 14967070935))) (node (node (lf 918828891648401540) (lf 3391773) (lf 137448483930126) (lf 918828891648401540)) (node (lf 11068532865974057410572) (lf 1117002666804314179) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8560262138234951729288) (lf 7896026211044618059816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 10067386390) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3293515) (lf 107763145932836) (lf 1237015)) (node (lf 3825655847) (lf 8043618164838932889616) (lf 3825655847) (lf 3825655847)) (node (lf 122609439695047) (lf 8855419039062914973748) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654084739246) (lf 891820489163980868) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 981871590655615122) (lf 3187075) (lf 9224416980828165046342) (lf 981871590655615122)) (node (lf 12685107381) (lf 9371909843336049639448) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 9371927884122838220872) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070709319761976) (lf 6124958618387998687240) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 92919001325703) (lf 3260675) (lf 9224263826554996965388) (lf 92919001325703)) (node (lf 1035923583082487942) (lf 1135014318951071772) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670170696942895236) (lf 6862963501421172195358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761889) (lf 1157532865769537548) (lf 761889) (lf 761889))) (node (node (lf 9961593105863934074890) (lf 3309863) (lf 107762206408726) (lf 9961593105863934074890)) (node (lf 8707709976289488437388) (lf 1144031961552699459) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113263389532354) (lf 9298077839840896450600) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835670185) (lf 909811792090505242) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 100615985488019) (lf 3473751) (lf 9224434976534976888868) (lf 100615985488019)) (node (lf 1107989974287310998) (lf 7600761203478323494936) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 7583965261) (lf 9371900852629469298742) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856689) (lf 1157536168196784198) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990879889489084556) (lf 3539327) (lf 137455463252086) (lf 990879889489084556)) (node (lf 8523341879) (lf 7600770212876601507868) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 9372026969911710318676) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732002875) (lf 7453232278088559411208) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 7379454317793297612932) (lf 3326217) (lf 82472901722126) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 1080956277062393896) (lf 92919941079177) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 9371765731446508404766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105561) (lf 738668406630522894) (lf 2105561) (lf 2105561))) (node (node (lf 1187857) (lf 3277107) (lf 9076843001849941131286) (lf 1187857)) (node (lf 11745419407) (lf 7895891089861657165840) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849541) (lf 9371765739143089799212) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 1157533966891794468) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119309428007049) (lf 3309923) (lf 9224281855247157641254) (lf 119309428007049)) (node (lf 16711622839) (lf 9150296712871999160344) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 9298059835337991585850) (lf 1744981) (lf 1744981)) (node (lf 1135043461781291188) (lf 13557309514) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 86441664369572614550798358) (lf 981863889644314640) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 9371720694350722990108) (lf 516153) (lf 516153)) (node (lf 1126021967331803290) (lf 9372081016405773746266) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1144052860663513274) (lf 9076707886164538376200) (lf 1144052860663513274) (lf 1144052860663513274))))) (node (node (node (node (lf 11074084997) (lf 14093889002893577470014) (lf 6124994649384040972300) (lf 11074084997)) (node (lf 1319065) (lf 981891931351760920) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 9150422815860589019164) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 725164211529007112) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887797121270329483274) (lf 3277079) (lf 108861181181966) (lf 9887797121270329483274)) (node (lf 12550791341) (lf 981891933365026870) (lf 12550791341) (lf 12550791341)) (node (lf 128107668906183) (lf 9298140884738121613342) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 1125988427059118094) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674638256168252850316) (lf 3293509) (lf 127553684439066) (lf 7674638256168252850316)) (node (lf 16174686353) (lf 8043492064049366286352) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 9371864819434403758126) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413527748780) (lf 11141390374) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10404369013426501148682) (lf 3228023) (lf 9224416979728653418564) (lf 10404369013426501148682)) (node (lf 16845856923) (lf 9150404799263056248856) (lf 16845856923) (lf 16845856923)) (node (lf 999917878962077846) (lf 9298276008120105762874) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 135805995245751) (lf 1157554862176436328) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1122313) (lf 1056889) (lf 91268860657676) (lf 1122313)) (node (lf 1026919682631049348) (lf 918841536836894748) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463588810818) (lf 9298239962830412316700) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967038159) (lf 1157560353292206088) (lf 14967038159) (lf 14967038159))) (node (node (lf 1171471) (lf 3490079) (lf 9224434964440348983310) (lf 1171471)) (node (lf 11879686285) (lf 1144026463994478659) (lf 11879686285) (lf 11879686285)) (node (lf 50033081294923) (lf 7379535391378320605224) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 1157554856673509398) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47832447049751) (lf 3457357) (lf 108862657576996) (lf 47832447049751)) (node (lf 7986405399) (lf 9372026932528314974224) (lf 7986405399) (lf 7986405399)) (node (lf 122609439694991) (lf 8043618185729653817398) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 1157536168062566468) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 3391869) (lf 135253487173706) (lf 1286173)) (node (lf 12685058221) (lf 9298239960631389061144) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 9372081006510169096264) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456473) (lf 9224011622776840503304) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 92918464454789) (lf 3326211) (lf 9076707888363561631756) (lf 92918464454789)) (node (lf 26940786663461) (lf 900827138461597726) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027664488512367419458) (lf 7895990176750040891422) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 663585) (lf 10805673996) (lf 663585) (lf 663585))) (node (node (lf 96217938927759) (lf 3375405) (lf 108861718052886) (lf 96217938927759)) (node (lf 11879702695) (lf 1144046255204073539) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710789) (lf 9150548923247225389096) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 17248239642) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 8560172046994641551398) (lf 6715326495144419672198)) (node (lf 1515577) (lf 9297861658262689251352) (lf 1515577) (lf 1515577)) (node (lf 7583965201) (lf 9298122883533751631926) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 17248600134) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302559) (lf 711647910458277904) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 8855148809891132719132) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 9298140915524447191126) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 9224119709167897591816) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1812045835) (lf 3260685) (lf 9224065669270903930894) (lf 1812045835)) (node (lf 101716168335497) (lf 900814488306475052) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 7822257243650597011486) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 882794047180668942) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854089) (lf 3522871) (lf 90170288537626) (lf 26939175854089)) (node (lf 7583703087) (lf 9297843639466133225488) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849485) (lf 9371864818334892130348) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408012) (lf 1044925280483049505) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7969822190145161576584) (lf 3309929) (lf 137450094542886) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 6715371531134182948888) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 9371864826031473524794) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 1062960573539254346) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076311) (lf 1143993478645571600) (lf 122606218076311) (lf 122606218076311)) (node (lf 499745) (lf 6862999529118679597084) (lf 499745) (lf 499745)) (node (lf 6241869853) (lf 9372081032898448162936) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 137448081276936) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 13221798021) (lf 17114816759) (lf 9076473701182937939980) (lf 13221798021)) (node (lf 160531650773029) (lf 1143997876692082712) (lf 160531650773029) (lf 160531650773029)) (node (lf 9445588753034933305504) (lf 9371846795140289593372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 882794046778015752) (lf 8523604059) (lf 8523604059))) (node (node (lf 95118293082253) (lf 3424537) (lf 111060204470286) (lf 95118293082253)) (node (lf 1523884) (lf 1144021519950659638) (lf 1523884) (lf 1523884)) (node (lf 114912455598217) (lf 9372080983420424912926) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908967) (lf 747686058896179222) (lf 1908967) (lf 1908967))) (node (node (lf 10335994003) (lf 3227975) (lf 9076843004048964386842) (lf 10335994003)) (node (lf 20535787574) (lf 9371702673355143708688) (lf 20535787574) (lf 20535787574)) (node (lf 12322848423588720623630) (lf 9150666020136072118318) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734799) (lf 1062940782329954342) (lf 17114734799) (lf 17114734799))) (node (node (lf 102814874558611) (lf 3342711) (lf 8560199086184591867974) (lf 102814874558611)) (node (lf 4094124061) (lf 7822320290746845429784) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568553853078) (lf 9371864833728054919240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363702) (lf 1157560360003092588) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 40134926082057) (lf 2105593) (lf 107761535320076) (lf 40134926082057)) (node (lf 161631833489447) (lf 954870333855924252) (lf 161631833489447) (lf 161631833489447)) (node (lf 112713432342661) (lf 6420223629252828135454) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 1157507577001721868) (lf 14966972575) (lf 14966972575))) (node (node (lf 43432789811215) (lf 3227941) (lf 7305649325995941199894) (lf 43432789811215)) (node (lf 15906218149) (lf 981897981551394894) (lf 15906218149) (lf 15906218149)) (node (lf 58829174300683) (lf 9150422822457658785832) (lf 58829174300683) (lf 58829174300683)) (node (lf 1621361843598065704) (lf 1157562553255018518) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1252047979033116695) (lf 3457359) (lf 8707773020082839044132) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 6198808653873847435288) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966972559) (lf 8855337975369133785142) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161131920359472) (lf 1044942876494856260) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 51129237069837) (lf 3506557) (lf 9224416983027188301898) (lf 51129237069837)) (node (lf 16980091053) (lf 6198817663272125448220) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 9298239989218691383372) (lf 16711885013) (lf 16711885013)) (node (lf 16712016057) (lf 9076473698983914684424) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 110512261111941) (lf 3482023) (lf 135249326424076) (lf 110512261111941)) (node (lf 57727112241161) (lf 774711499381112872) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393167559) (lf 7379508364282998194206) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 1062926485121409036) (lf 1827025) (lf 1827025))) (node (node (lf 113810124955783) (lf 3506477) (lf 8560199059796312801302) (lf 113810124955783)) (node (lf 12819226791) (lf 5756068777307456864272) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 9298140890235679752232) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 1157554856941944858) (lf 7315742795) (lf 7315742795))) (node (node (lf 7896026205551489900678) (lf 3473761) (lf 7453376409769309945894) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 6420178589958019465240) (lf 3825639449) (lf 3825639449)) (node (lf 16174948559) (lf 9298239977124063477814) (lf 16174948559) (lf 16174948559)) (node (lf 16980582613) (lf 1062958370958917665) (lf 16980582613) (lf 16980582613))) (node (node (lf 34636696870927) (lf 783705504496336912) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 6862945485923151052828) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 9372026971011221946454) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204713140411) (lf 9076680864566774104072) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 5033385995) (lf 3211535) (lf 7305658328797149446158) (lf 5033385995)) (node (lf 128104984289445) (lf 1080958476085649452) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 9150422816960100646942) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 909805195020738574) (lf 1990885) (lf 1990885))) (node (node (lf 82208726765350394861289480) (lf 3522875) (lf 8560036932408750424090) (lf 82208726765350394861289480)) (node (lf 3288670225) (lf 7379400270195359711248) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323533) (lf 9298276000423524368428) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1062939682818326564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437673631771) (lf 3195245) (lf 9224263857341322543172) (lf 32437673631771)) (node (lf 4094124059) (lf 7527046284777389129752) (lf 4094124059) (lf 4094124059)) (node (lf 65427317907479) (lf 9371873833230728282170) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975031351) (lf 1126010965704917025) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7010483411371519295630) (lf 878288798956634136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 7527091322972686172188) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 88521021857818) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025499227553852) (lf 9076861008551869251592) (lf 14020102025499227553852) (lf 14020102025499227553852)))))) (node (node (node (node (node (lf 1204357) (lf 16980599005) (lf 7231763265011608305676) (lf 1204357)) (node (lf 1318945) (lf 900803493190197272) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 7379535384781250838556) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 137449759055994) (lf 16980353243) (lf 16980353243))) (node (node (lf 42334217674763) (lf 3457297) (lf 9224119712466432475150) (lf 42334217674763)) (node (lf 128105521160329) (lf 1080959575597277230) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 8043699237328807100446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 133056343867586) (lf 1044923633766301710) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 79724190736521) (lf 3473729) (lf 8707745992987516633114) (lf 79724190736521)) (node (lf 11879702673) (lf 6641539514444890226704) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 7896026214343152943150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 1157562554194542628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673615371) (lf 3408241) (lf 9224281871739832057924) (lf 32437673615371)) (node (lf 11585104751533025091610) (lf 6715425574329711493144) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415303) (lf 8855419042361449857082) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538391) (lf 17248878696) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13355786375) (lf 17114783967) (lf 7453223273088327909388) (lf 13355786375)) (node (lf 125905692598437) (lf 783712101566103580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 8043735265026314502172) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 10805641224) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552966797) (lf 3244315) (lf 127552879132686) (lf 112711552966797)) (node (lf 59926403915789) (lf 981894675969933379) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769540) (lf 9371729708147047514152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892551) (lf 909815645481811990) (lf 1892551) (lf 1892551))) (node (node (lf 151736094523416) (lf 3162443) (lf 91270471270436) (lf 151736094523416)) (node (lf 12685058213) (lf 7600878292670588829712) (lf 12685058213) (lf 12685058213)) (node (lf 14027448519) (lf 8043618184630142189620) (lf 14027448519) (lf 14027448519)) (node (lf 15503843503) (lf 1125991177113255974) (lf 15503843503) (lf 15503843503))) (node (node (lf 120409073901723) (lf 3473785) (lf 129755660517446) (lf 120409073901723)) (node (lf 4094009373) (lf 7896134288639582126104) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 8855419050058031251528) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 108861046964236) (lf 84122371432583)) (node (lf 127004935774343) (lf 1080949679992627228) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 8043537107742221467678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778273) (lf 747686058225090572) (lf 778273) (lf 778273))) (node (node (lf 43433863667727) (lf 3211559) (lf 91269531746326) (lf 43433863667727)) (node (lf 130304812884133) (lf 1135023667417153620) (lf 130304812884133) (lf 130304812884133)) (node (lf 99740291233317385788735498) (lf 8043681228427855724584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803273) (lf 1157532866709061658) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118208171548823) (lf 3359063) (lf 135250937036836) (lf 118208171548823)) (node (lf 135801968320663) (lf 6862891440528599253016) (lf 135801968320663) (lf 135801968320663)) (node (lf 7583965263) (lf 9371864823832450269238) (lf 7583965263) (lf 7583965263)) (node (lf 16175145169) (lf 1126007669787672644) (lf 16175145169) (lf 16175145169))) (node (node (lf 121506572230797) (lf 3441023) (lf 137454523727976) (lf 121506572230797)) (node (lf 8523341883) (lf 6862900449926877265948) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 9372026966613175435342) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 90169080578056) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6124994650483552600078) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 927833887450095656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393151111) (lf 7896026205547059920926) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105565) (lf 1157562552583929868) (lf 2105565) (lf 2105565))) (node (node (lf 927837190414786694) (lf 3162419) (lf 129752439291926) (lf 927837190414786694)) (node (lf 1433743) (lf 6862873421732043227152) (lf 1433743) (lf 1433743)) (node (lf 114912724082885) (lf 9372062974519473537064) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722712141) (lf 1157516374705487908) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 101715094462601) (lf 3195235) (lf 111061815083046) (lf 101715094462601)) (node (lf 12416639157) (lf 7895918115857467949080) (lf 12416639157) (lf 12416639157)) (node (lf 16174948553) (lf 8043681238323460374586) (lf 16174948553) (lf 16174948553)) (node (lf 16980287669) (lf 1126008766681628705) (lf 16980287669) (lf 16980287669))) (node (node (lf 52231030431767) (lf 918813493921603600) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 7379472334386467536924) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051418) (lf 9372026973210245202010) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 140204578660539) (lf 111059801817096) (lf 140204578660539) (lf 140204578660539))))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 8707502790911056789516) (lf 1597587)) (node (lf 270353) (lf 963853888912908312) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 7896044218846057807900) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1157503178686709768) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3277077) (lf 9076680867865308987406) (lf 42334217805837)) (node (lf 8560118005452542083208) (lf 900819985864613942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 8043744273325080887326) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1107974028549603342) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3178821) (lf 9224263834251578359834) (lf 114908697043081)) (node (lf 16174686381) (lf 7600770206279531741200) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 9371783754641110941742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366828) (lf 1157533967026012198) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10404224882845128286218) (lf 3506545) (lf 137452107808836) (lf 10404224882845128286218)) (node (lf 12819325083) (lf 7896026202248525037592) (lf 12819325083) (lf 12819325083)) (node (lf 122609976533143) (lf 9150666026733141884986) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672183) (lf 17248993398) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11208417415) (lf 2105473) (lf 7231871351402665394188) (lf 11208417415)) (node (lf 1026919682631073957) (lf 900805692213452828) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 9150566931048665137180) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1062938031873163272) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828892453732493) (lf 3490077) (lf 9076842997451894620174) (lf 918828892453732493)) (node (lf 11068532865973856010252) (lf 1144024264971190339) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769480) (lf 8855256902879259574312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 17248206870) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650343447) (lf 3342667) (lf 8560172045895129923620) (lf 30238650343447)) (node (lf 4228309031) (lf 7822320286348798918672) (lf 4228309031) (lf 4228309031)) (node (lf 13893198023) (lf 9372026952319524274228) (lf 13893198023) (lf 13893198023)) (node (lf 131956832059566) (lf 1157533969039278148) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 981886983952629915) (lf 3219847) (lf 9224434995226674561094) (lf 981886983952629915)) (node (lf 12685107373) (lf 8855419023669752184856) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 9298239987019668127816) (lf 5973286937) (lf 5973286937)) (node (lf 16712130793) (lf 7453124191697502322696) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 111060070252556) (lf 110511187370119)) (node (lf 1035927981128999046) (lf 756691603313459230) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172895966150788) (lf 8043555122140730982430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 891789696731193356) (lf 1056857) (lf 1056857))) (node (node (lf 9961593105864873598986) (lf 3326247) (lf 8707745990788493377558) (lf 9961593105864873598986)) (node (lf 1433647) (lf 1144034165206794330) (lf 1433647) (lf 1433647)) (node (lf 119860459299010) (lf 9371864816135868874792) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052579048063176) (lf 909815645750247450) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118208171532435) (lf 3539287) (lf 9224480012531250675748) (lf 118208171532435)) (node (lf 1107986675685179542) (lf 7895909108658213191704) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5436448785) (lf 8043744286519220420662) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 13288128545) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282853224602) (lf 684626312694005776) (lf 9076861061328427384936) (lf 990895282853224602)) (node (lf 4228243487) (lf 7822131141761518780444) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 9372062998708729348180) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731871803) (lf 91268592222216) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 7379454317793767399558) (lf 3178765) (lf 8559964868217642598414) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 1116985074618228776) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 7379535385880762466334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777825) (lf 738678859104550926) (lf 1777825) (lf 1777825))) (node (node (lf 9346855575561) (lf 3309875) (lf 9076861016248450646038) (lf 9346855575561)) (node (lf 12819226767) (lf 8043465042451602014224) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 8043618180232095678508) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 909817295487451172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828750302635278472) (lf 3342691) (lf 127554489745446) (lf 828750302635278472)) (node (lf 12416622761) (lf 9297870665461944008728) (lf 12416622761) (lf 12416622761)) (node (lf 6241820741) (lf 9371846811632964010042) (lf 6241820741) (lf 6241820741)) (node (lf 1117025763797401780) (lf 17248632906) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 86441664369572614550798350) (lf 1080943082922860560) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 6862972507520915324956) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 9298276037806919712880) (lf 6241869909) (lf 6241869909)) (node (lf 1144052860663316666) (lf 127552476479496) (lf 1144052860663316666) (lf 1144052860663316666))))) (node (node (node (node (lf 13221568645) (lf 115457138711704186634616894) (lf 7305586270103599759372) (lf 13221568645)) (node (lf 1319057) (lf 1116976278525206552) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 9297996768450533867548) (lf 1450145) (lf 1450145)) (node (lf 9298154428528259072156) (lf 738678858701897736) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9887797121271134789642) (lf 3293463) (lf 8707754993589701623822) (lf 9887797121271134789642)) (node (lf 12483674284) (lf 1080963973643788342) (lf 12483674284) (lf 12483674284)) (node (lf 119310502125705) (lf 9371927861033094037534) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876165) (lf 725164212468531222) (lf 1876165) (lf 1876165))) (node (node (lf 7674638256168252850312) (lf 3342661) (lf 129752707727386) (lf 7674638256168252850312)) (node (lf 3959873589) (lf 9150296708473952649232) (lf 3959873589) (lf 3959873589)) (node (lf 52232104534031) (lf 8855401021365870575662) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734823) (lf 17248337958) (lf 17114734823) (lf 17114734823))) (node (node (lf 87421711769747) (lf 3252619) (lf 9224434994127162933316) (lf 87421711769747)) (node (lf 1126004373065261210) (lf 9371765728147973521432) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101206) (lf 9372080998813587701818) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204310192311) (lf 1157560359734657128) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 22541666230281) (lf 1056881) (lf 8560036924712169029644) (lf 22541666230281)) (node (lf 1368103) (lf 927827290380328988) (lf 1368103) (lf 1368103)) (node (lf 1459212463857246274) (lf 9372026939125384740892) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 17114587351) (lf 1125988426656464904) (lf 17114587351) (lf 17114587351))) (node (node (lf 17043571204107) (lf 3522847) (lf 9224480000436622770190) (lf 17043571204107)) (node (lf 15906250925) (lf 1144026468625399884) (lf 15906250925) (lf 15906250925)) (node (lf 58829174317131) (lf 7600896320263237877800) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129453998121) (lf 1107974029086474262) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1252030385236410391) (lf 3490125) (lf 9224263839749136498724) (lf 1252030385236410391)) (node (lf 34638307581975) (lf 9372062961325334003728) (lf 34638307581975) (lf 34638307581975)) (node (lf 13893197967) (lf 9150422830154240180278) (lf 13893197967) (lf 13893197967)) (node (lf 62129722695761) (lf 13153894433) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378253) (lf 3416479) (lf 137452510462026) (lf 1946378253)) (node (lf 12685058205) (lf 9372026936926361485336) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 9371909871923351961676) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 6051207670890045292552) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 110510650499205) (lf 3350935) (lf 9224281840953506480140) (lf 110510650499205)) (node (lf 22542605918217) (lf 963877533244899358) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468216364308684866) (lf 8043564129339985739806) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 106390194915959185433296928) (lf 17248124940) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124972175) (lf 3391789) (lf 8560181045397803286550) (lf 113810124972175)) (node (lf 11879702671) (lf 1144046259834699888) (lf 11879702671) (lf 11879702671)) (node (lf 42336231399437) (lf 9371909852132142661672) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 1044923634571608090) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 8707745999584586399782) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 9371648634557661675544) (lf 3825655833) (lf 3825655833)) (node (lf 101553901283135817486237712) (lf 9298140897932261146678) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980533461) (lf 1044943972181000225) (lf 16980533461) (lf 16980533461))) (node (node (lf 17044242358287) (lf 878288798419763216) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 9150296715071022415900) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 9371927891819419615318) (lf 121510733373595) (lf 121510733373595)) (node (lf 67627146502203) (lf 7453367386077380771848) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 5033271307) (lf 3293453) (lf 7453223274187839537166) (lf 5033271307)) (node (lf 128105521160359) (lf 918828887084392492) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 7896044219945569435678) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 1157532865903755278) (lf 876611) (lf 876611))) (node (node (lf 26939175837705) (lf 3359035) (lf 8560027925209495666714) (lf 26939175837705)) (node (lf 3288703017) (lf 9371630615761105649680) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871693) (lf 9371909854331165917228) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314407980) (lf 1044925284308811812) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 972878685320454280) (lf 3342697) (lf 9224416963235979001894) (lf 972878685320454280)) (node (lf 16711622825) (lf 7379454317788934766616) (lf 16711622825) (lf 16711622825)) (node (lf 120960776315076) (lf 8043708259921224646714) (lf 120960776315076) (lf 120960776315076)) (node (lf 69827109511255) (lf 1157554860163170378) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 105014032031887) (lf 702645109250031640) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 7379508363183486566428) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 88519813898248) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019293) (lf 8707908112678497615880) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 882795696314450053) (lf 140204578889919) (lf 7231817308207136849932) (lf 882795696314450053)) (node (lf 160532187643941) (lf 711654507528044572) (lf 160532187643941) (lf 160532187643941)) (node (lf 1597507) (lf 7896125283639350624284) (lf 1597507) (lf 1597507)) (node (lf 6376087583) (lf 1157532865501102088) (lf 6376087583) (lf 6376087583))) (node (node (lf 112710479126669) (lf 3473689) (lf 8560199055398266290190) (lf 112710479126669)) (node (lf 1523886) (lf 918836583665786938) (lf 1523886) (lf 1523886)) (node (lf 128107668906181) (lf 8855211866882985787432) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1157516373765963798) (lf 16577798375) (lf 16577798375))) (node (node (lf 3557007385) (lf 3293511) (lf 9224434971037418749978) (lf 3557007385)) (node (lf 1482805) (lf 7379472327789397770256) (lf 1482805) (lf 1482805)) (node (lf 12322848423588720590862) (lf 9372026949020989390894) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114734767) (lf 1157554857747251238) (lf 17114734767) (lf 17114734767))) (node (node (lf 120407060603027) (lf 3375481) (lf 8707773038774536716358) (lf 120407060603027)) (node (lf 8389107771) (lf 7896107267041817853976) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 9298086864632337252424) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968232630) (lf 1126029657402867745) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1188972293469110281) (lf 2105585) (lf 8560172032700990390284) (lf 1188972293469110281)) (node (lf 161631833538599) (lf 963856087936163868) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111478853765) (lf 6715371534432717832222) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 725164211797442572) (lf 17114587295) (lf 17114587295))) (node (node (lf 43433863553039) (lf 3260709) (lf 7453223278585886048278) (lf 43433863553039)) (node (lf 12684992653) (lf 1080977167783411779) (lf 12684992653) (lf 12684992653)) (node (lf 99740291233317385855918146) (lf 9297996775047603634216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404873) (lf 738678859909857306) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87421443301523) (lf 3490127) (lf 9076707901557701165092) (lf 87421443301523)) (node (lf 135802102669479) (lf 6346382606463792283672) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191291231262545068174) (lf 9150485880549023481910) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 1157552660737228868) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 4093878285) (lf 3539325) (lf 9076861044835752968266) (lf 4093878285)) (node (lf 16980091037) (lf 6346391615862070296604) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 9372026965513663807564) (lf 14564368537) (lf 14564368537)) (node (lf 16711884985) (lf 84671522357256) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 137448349712396) (lf 92919001391241)) (node (lf 57727112224777) (lf 783718698635870248) (lf 57727112224777) (lf 57727112224777)) (node (lf 113812943986823) (lf 7896017198347805163550) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 1062938032141598732) (lf 2105567) (lf 2105567))) (node (node (lf 113811198697607) (lf 3522861) (lf 8707773012386257649686) (lf 113811198697607)) (node (lf 11745419407) (lf 5829855753602429288464) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947140) (lf 9371927866530652176424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255266891) (lf 1107974029354909722) (lf 8255266891) (lf 8255266891))) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 108862791794726) (lf 7896026205551422750854)) (node (lf 8120639541) (lf 6641539518842936737816) (lf 8120639541) (lf 8120639541)) (node (lf 14027448465) (lf 9372026953419035902006) (lf 14027448465) (lf 14027448465)) (node (lf 16980582581) (lf 1062958374515998790) (lf 16980582581) (lf 16980582581))) (node (node (lf 52228882915343) (lf 810727102260609040) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292319) (lf 7379454319987958022172) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356763) (lf 9372062999808240975958) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067229371) (lf 9224254817156718952456) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 1155085) (lf 3244303) (lf 7453232281387094294542) (lf 1155085)) (node (lf 101716168319113) (lf 1116987273641484332) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 9297996769550045495326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 909815644944941070) (lf 1876163) (lf 1876163))) (node (node (lf 82209907356971112272592904) (lf 3350935) (lf 8707610884998695272474) (lf 82209907356971112272592904)) (node (lf 7583703081) (lf 8043483056850111528976) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 9372062976718496792620) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1157554857613033508) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50029859676187) (lf 3244397) (lf 111063828348996) (lf 50029859676187)) (node (lf 8254890043) (lf 9371720692151699734552) (lf 8254890043) (lf 8254890043)) (node (lf 65426780905495) (lf 8043735281518988918842) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537923153974) (lf 1126010968322555978) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8191075032088930599054) (lf 756688304778575896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 7896026204447548293148) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 141300398063649) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025499227422780) (lf 9224434961141814099976) (lf 14020102025499227422780) (lf 14020102025499227422780)))))))
set_option maxRecDepth 524288 in
private def p42649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c20a86010756200c98d89b507ee0d8c1b2885919662e5c4c381770e7e01942a88d40a6370eac30087ad10064c664d09317936e26d298ac177172d4c4e338841b0832028408c5311922e4c3e4618220a61b230448ac9551229228e43088a2a61720fc41d86910e1e4c3433686670aee20e441e8d63107e357c35a8cb310761054207930aa61b20fc41d86910e1a1c3c41c8d5f107a358c3598d410d6a32cc20a840f08724c2e3b9930984460ca2983d26913414c1621993038cf2243c980c9ad12c94bfe336841b082a05cc0118176a5fb199c20d840f03a54bee20784071d220e5a97cc42500f6130a97bc25919c54bd6352872aa5e720fc41d88390e561a043f652f18d4e4b72977c6710cda006c00984b0a5db010c975c8c510cb26b4432524b919e492c22c52e98662490a973c03125b94b9641f883b0e194b8e41c863b0ce94b86185822305112fae970839f07362faa970cbe50752305a96fc5a3106a0d641e4877b07fa1eac9518904a5bb10a423952cb8ac24b2a96dc8390e594b662ad8011255a109c25452d7880e197c101419d833a004296ac213039d250e4a18656a5a7195c935929512ad4b461db8213033e073a964c2130c124b22967c21307620f5420e52cd8ea61a1a965c43909514b263178674a58f109c2ad862f257a4abc33a84c90b76113a3a7c83f0ace1d3a962c2430511392e7258e4d08394b0e3aa834ca58310e43058508a57f20fc3a752bd8c06181422752bb899214fa95cc90307f94abe2ad92af0ce94ade14482930d46094295ac42708994a5e94b83fca567088c14952b18ea21e72957c48b0a7d4ab6214845f00211e7e3cf86810f454aae3428010a5531d543cd52a790c2258a952c24106914a8e42d89a2a543195c45689b712b14a7e1fe82a912064a764db88d6928725644db894292bf217c4af8656a537196c29f52998bfa1bcc15884e511ba24de4b08936a52f240494ac9c313814a4e26485e4912726bc4495291852200cc257528f8b821f02453c997114d4a36346844ca4fb49f44494e439c8a390c20e528b842a4a04336841ca5131d5434352878d121a1a0b7c21502dd07f610881fca50b084410a8b58a5071aa43435281842a05d293fc21107b207f243ec4c310fa49f64d78928a4f7033c939891ca4f31a9c34352778d4a1a1a93ac0cf11932324939c99710fd49c621584d0a4df207435287a491ef270c47b526d896a1382235c42908d549ae418881aa4d326dc4565267906e1cf41fe898b131a241a932c9b7130d26c64cb89b0a4c7109c246846aa4c30aec054525f8d321a1a4a3c9c3128d24ee4e1893a92f726b44bd525da45208ea92dc9670cf149664658895930a225292bc6670cbe06942f34d15907e20ec41c8d231a3e1bb468a4cbb8ce2199c0118011002e32d600985108faf1064207801d00360b323e8c6710836106405081148f8b20ec41c87c50f9a1f4c3eb8dec8f9720fc41e8cbd196a1acc65d47c5907620e43e28d8d0f96365a3e2c7d10f8a362a91dd23b08ad49564aa891ea4a700840725251a41a2312927c849114d376641f883d1bb1215e42b88cea49b233c22d924b90ae2482748c83f107a20ec41c86670cbe3a443aa86a50fd61fb4395879b0f3a0dec2f285130af20cac297831d11d23d54423c8470846491e48d845a9d2320fc41d88391d2219ec33e92470e5922960eb8195019e2294924c9af10f93a4641f883b10723a4439587310d02491e16787ed06f6490c1998f8ea48b094c12e82591c6a3c0400a8230a487488411f4e91907620e474887530fd5486e199921b24214906211883f107a1b3c368847504a6115c91ec23b2477247c4aa88cc9d23144c11b8407082a0d2c41f883d247610ac29b852f09923d54211923d1dc23a4403c8845108e246c22b8475247e3e5c34e86cea47f11d423b847d1e8a38d400b844aa47b20ec41c8333247e211c474923d063948fe211883f107a231c48d823d08ae094c23a8d5b0db23e1a91ec37b11db1d4c3f6484f91da213c426c84d000548ee333865f0bc948e600b80109ab720fc41e86b70d72356a6ecc6b70d723762495c997125548de21b9235921e210c420c8410005230e42b88c2a46720fc41d9226a46310ac00d84f1089d48be03a91eca45720fc41d922aa3e3000c8f88220911b26b4446419380ea06dc0c9522d80460042915c2bd0e1d48a633c88c7135e259a913c4ef0e19489619992078cf2481c18e522380360042910c8c7108e23a418e521f8cf620fc41e86710cda1a8425486d8a43b06dc095521b847e48668ec88e8a42f0c644749215908e231c11e521386623ae2908c333063925ae4b58678a41f239c906c9ad1171482e194876a90df26b443751dba3b624aa904c6790636481e4b59205930a23b2424c9971091480e083802101cd34863be8d20a403477c263492d92aa24b28ffc02d0021212e262892b109647f64248002a3bf477c49551fba3c224a2493c92723f326b448751f7884a19e28fac23f23cb479446348538cf225b4428c85310a2000a8f9c00323e322e44d68840a3df01f415384d923db06dc04b51eb804200428f4c45b23cf246c8f2c847108b211400151e392ce47864d7891aa3bf212c8eec9690cf1476e4cb8968a3b326bc46351d7907e20e4170872c9e9b108c2128f4ca3ab154417f86b70e79) (q (ReplayFast.packedGroup 6 0x20ec6e286670836103c67a86ef1cc2022499853338ce2106c20c806302314cc60e98c22a65f20ec41c83331f4a1fb496fc3951d21345641e8ab488633e1c41c868f107a20fc333841b081e074c6118431156b1a743684431907210c46948f87264a20ec6e2883f1b7e19c420d8419044608a41418cf50232357c598490f8d1e20fc41e86a304de1b42218cf870d1e4c9441e883b107e1054203831f08621dac34087510da23e741378843a65e3c7a218c83d107220ec6e2831f1f0e1a3c55a883f1b7e19c420d8419082a101c372876b0d021d4436886cf050609bc08c834b1662079c10783010cf211d418f883b107a1db42b68839107e36fc6e286ef19ea0e9455a8dc30cda197c4b28843121e10c418b8d75052a345496f8db70b26123479d532f86960ccc0f3532d92ca19e28edc67923b6130a995cb31006e4c72994d30d04394c9641f883b0d221c324c5c85d13154c760bb8ba4a61700ac08b521f8b624c6a70fc419081e00441158d6380260b326afc1b505421bbc04480b31cc1356641f883d0da2019436746d98db219ec36b4773825a079c0978d5902660d5c3b98d5f0eb6358a6e7ce231c3e11dc7164d63825a20f441c866d0cbe358c3ce879f0d5616526b1c83f107a20e4417866d0cce197c2bb8597085a37746ef86b3090f1eb424389a7124726344914d5f88ea04b40f3883f107a20ec41c866d0cbe357c3b586810ea21b3c2cb8ddd1bbe1acc19a8f969abf20f441c867b0cfa1a443ce83351f391dce0f38133025a0d5c41e883b1ac6357c3b6c7730cfa1db26b1c83f107a20ec41c882f024237346e88dcf0d664c6a6afc415081e0ca423a921f107e20f441d88390cda199c32f841b081e1a643b487510b2e37746ef8c2b0d66074c7ca82c90e1d356641f88390cbe106c20385510aa6151464d8b351b8e035c1024d47809200426a0c0d51a4533b600e8c05802e0a4a5cbc419082a0a2c1488a9d802a47aa54dc2830461079e41c883f1abe20f46b181e71a821acc2d68551261620ec6b28a9d105e19b4333841b082a4c7434586cf0d021dac9928ced05f61bbc1d4873f130e262442c885b136a268c40187ad0c0217cc2fe8365180a35646a38b9725a22a6a992d31d0d1620f441d883f03ce1b3c340876b0db210542079308a63b20e441f8d5f107a358c0f38d41262b1acc7c353138d2e113290fc83f107a20ec34587690d021b3a0f3d30b107220fc6af883b1aca079c6a386ed1f153d8641e883b082a103c34b8773089e00741944d4d857602b2659c66d0cce15da636d21f16571a2c3684739823600420f3c1e726163e2a0f3c1e7006a4c2c41c883f1abe20ec6b286710cda199c377873919da4c4c5958cb30a2212c403f80a70d62301463681e7006a20e441e8d630cda106c20a85b1262931b641d88391aca0eac300883f1abe1554180820f107a358c417841b0f5a26844d1885910b622b4442895b0386040432b817903be02d496b8c6c996720e441f8d5f107635943778ced03ce00d433686670836105420784391a9a05dc5cb8121263916a6170825083cf4c2c41c883d1ac620fc6af883b1aca19c43368419082a16a435886b51966079c71884b105261bbc376869b19da351c11184390ee5079e41c883f1abe20f46b185a90d6a32cc41d8d65105e4cb40328063172e2cac106855503ce351c3768f6100fe0414444885f131e1cea7b0c839107e357c41d8d650dda4c2c730808b2651079e41c883f1abe20f46b185a90d6a32cc0318b2b00ca2e5c998932d261619c433381e70a2210e421d8f61264a33b40449329a5fa3012992c839107e357c41e8d630d6a32cc985883b0832103c16682230ee53d8641d88391aca20f4985883f1abe10642078e610dde1dcc67682230599079e41c883f1abe155441e8d630b62083441d8d6500fe04144418885110e216442d885d115a235c44e890712ba05940f38c05014e33b437783a90559079e096883b10723594417865f0836101c30083ab0cae070c1fe81e702f2080463645a98cda199c39c85a9265215da54dd32b197605ca39cc839107a358c336841b082a0d9499893148b5320e441e8d631a9a16a441d8d65107e357c39c86ed1a8e1bbc676930b105e106420787ad1346216c4428f611c5a4c4c595868b06021dcc3b48a9b0d020b3411186d09ec320e441e8d631a9a16a441d8d65105e1eb44d3885d11a6268c42d8885107e357c39c86ed1a8e1bbc676930b0ce2199c20c840f265a2a6c28882cd087608641338773044632ca54dc07f01422cac10793248e734c2c41c883d1ac620fc6af882f1c624cb439c898910b6268c9988a9b1a9a16a43d64a9b907220f46b1930b1c624cc47ca849909463d0c7b08475153615b499785a308b210d48fc8918a6630d8c1b28cb300ca2e5a997d30b1c6220e441f8d5f265a1ce44c4885b134620f46b1882f0f591ce641c883f1abe20bc39c532d85fe0c04659806316554cae336841b082a05da994d30b107220fc6af883b1aca10e46a386ed1c62128c7ca532786024c962aa8104a6171a4441c883d1ac620fc41d866d0cce1c3498585a90b5a35346a084390aed4c8e2e78f6ea6430c042aa873ea63f0e94401530b907e20ec386870f1072199c20d840f26164c7660280a703a54c2e98586e3107220f46b1883f1abe20ec6b2882f0cda) (ReplayFast.packedGroup 6 0x326c350868f268e1b3c6ee92ad0262371c05e8e689c1f20e441f8b35001600149a08bb7041a01fc671803705fa4d4c68a8e0f10b6221408280fd0a9202d46e392ad2685383e17e8037107220f441f8df106ca16c4106882f0ce219b444e88d1134605940968e0f095e1ac413287ab046e1dd49a64e0f8016001441f88390cbe106c20392ad005a371c7078205017a326a9a9c839107e2cd467182fd26822edc01b8005107a37c41b285b1041a01fc32f841b082a101c0108023004e0094038820519364d4c082888510b622740b29357825e4d561a481e6a6a720e441f883d0ce219b432f854f0a9210c46e3853f09e2129c34e8b2aa6a322744d28884a69f19c43368419082a0a442578d14a69b20fc41c866d0cbe1054203859b06a24d2e6ee813303cd4d262e78de6a68f20fc41c867108361064233802708c6371c08b8db1166a00e405e8e0ea68720e441f86710832106c08b8b350cda197c2a485530a9e371c6d884310a7e13c42545341a5fe4a849a188f5825a20fc41c883d1be220bc09f93410286050408d8c9b186e37740f3879f0b461dec1ac83cb1dc205f46c987a925f626ac19d886111e94d0e9a19345907e20e456b8010a68719b420d8415002605da9a0c6670836103c950811b039d4a8620d84150cda05ca7cad2a103853cbe23b8f3a9b9f0f2c1fe4dbf9b7e373c797847d1e7d332e41f883919961acc7ca4ccb907e20e46658db0a567106420a92b29abf1ad46af533f907e20ec344870ea67b195c080885d12b94cee99a8956a673195c44e89a512b5217642e8886a66f22c40f75335938622c24c9c78311d226bc4c953319d6a1054203834d1f3a0cd40f34eff8cda197c2cb8eff156d4cae41e88390d561e7298ec83d10721054203834906961d4435585910f35499620c840f01560b3277fc83f107a20e49324dbf9b9e11fc6df48d5907e20ec41c88d51dfe37ca421cf9d082a101c4214f958d72338a718c69904652e96338866d096220f441d88391a2a38c43768df51b6a2eec67486b3174938c6338866d096220f441c8f951e8638c423f8ccb1b654c367a284d51ef5332e35a8ccaa6172ee43bd8baca5fb20ec41c883d1bea20fc6f986710cda12c46da86b3007238b2932d1e30dda37c4909c77b1bb9478e41e883b107237d43bd8de09dff1bc46804dc381a2034c39848d5907e20e446a4dbf88f23d6a68ac83f107a1b6441c8df1176e338c6d886b9174b00f47164ab7a4263c8a46ac6ed0de633ea218d1e311aa1ac4218883d1072370c41f8dbf105e2adc97f8ba50b621eb44d1885b1312345477f8b3124170c046dbc5550e79345646a868b107e345255bc8d50d1610c441f883b107a10542078ab70da234a6340920a98471dec75c4ab7984620e455b801111aa1a2c21888391076103c20c8c23156e20f46e1866d0cbe10541948d290ed6380c3a88753089612342518593051236dc93281e70ef60c847805265882a103c203834d0482046c1cb829ea3c710c441c883d1b861054207835f065234a277fc6710836106420a804926160a226cec4a3089535d6986821e99eb20fc41e86a304f21b42636c839264a20fc6df883b1b8a103c20c8431059a33d43778eff082a35d2611c8d508624c9441c883b1b8a20fc6df883d0cce106c20c840f18da36741668cf50dde398471881d318460224598805500ae1b62746c861111531b66368d9d8036380c2078431082a0ca2667c85b13461eb2636c035082a1064218883918da333c1448005264a20ec6e2883f1b7e19c4333841b081e0b3408c8cf516621bbc730808901de308c74681d105be0a5c0cc80e298db00d441c86710cda106c20c841518da04649954c6d907a094c01a88d5107e006c6364d5f806e38b246ac83d1072370c41f8dbf11aa333c35a84311df210548f148d5886220f441c8dc3107e36fc46a8419082a0a4c14580251abe36743598ef923c7103c6bac329064234a26afd325081e106421882cd002620e455b807f006a20f46e1883f1b7e20bc333841b082a101c0318065166202ac5d2820f0602155408285b106ca221442d889d134605943d4812d0eea073c0ce8329069a35d4694831703cd23562189325107220f46e1883b1b8a20fc6df8419082a33d43778f950d661ad46ce8ccf0526018c02e8b311abe308c05692fc88634c9441c883d1b8620ec6e2883f1b7e10c400c88d5199e1ad48f18cf504621bbc3478f94a3c70aec2184d4da3c619e246ac431003201fc10c8839156e20f46e1883b1b8a20fc6df882f11aa36742a886b31a9a33d411182270896380e41e883b0cda199c2bb876c9a9b0bec37783a905621cfc93288d691ab20e446a80631a9a2cc2644c029022d23562188019107219b420d84151a9a2cc446a8c230162088c694811f2639235633884190836045c05a843100fe086499288391076371441f8dbf105e19b43338415081e027467a82fb0dde0ea47018e310562235446d886310ba22c44dd8177039e200c5d2816302f2190475a81eb03e632226a6c0ed086200646a64431907a20e46e1883f1b7e19c433686670836106420a840f08621ac435986b51b3a333c99882231a52074c6119335095e0a4435791d6a66b019408f8ba4a52319c43368419082a01449485331907220f46e1883f1b7e10c43598d9d0d6a333c9998b31264a))) (q (ReplayFast.packedGroup 6 0xe9442d80db15ae20bc0ce80111b26067c6f385f30f9e1ffa469c83b107220fc41e824304c2326c9a08bb7082a101c0968131025e37740f3834d0f2a380c34b876a85e3263446942438486216c20a840f06521a6415d82308487216c41c883f04c2326c12180db26822edc33886670836106420a840f06520864136822319f60bc40f3812f15aa09446118b2b02aa046c0e780a905be045a611c83d10724ac2595c839107a20fc6f8866d0cbe3ae42cb921295ab20e441f826119364d045db81e7025e090c06d883d1be219b432f86af0d5a164c6ee815d18450bc641d8839107e37cc1d482611936090c41e8df126822edc1b2820d00fe20bc1208d1f079e0bc494f48f387fa0594482889d934a227242dc415081e216a130c0db107e20e456b8415081e101c1308ad5069a05344794ad581b620e441f8ad7082a103c4798839107e101c32f841b04c2090c1a3820102f21dd441e8df126822edc1b285b1041a01fc41d8df3105e0cec61b86010756070c98387a884c3090c41c883d04c21ab4958426183ce036c41c883f15ae1054207826111e7004442dc01900360ca470146e9823e30da152c90507f9098641c883d107e37c4336865f04c21dec6ee814f0b2d098641c883f26822edc336865f04c2046c75c85970549098632f841b080e0984100433b8cce106c2078197039d09860968243046e20e441e883f1be24d045db83650b6220ec6f9882f0cce106c2078407039e30dc3d486010756267c4d0886310b223cc4da833b0ffe0f043e18247872e364a121c0db107e20e456b883d1be2091c12180110236098464d814d029e079c6ee879f0ef63b847918e9125f63e9423dc3851b25098641d8839107e37cc2078243048e036c56b80110236199c20d81cf186e0eac9a08bb7025a20f46f883650b6208344178419082a101c23d88591136240c4d081650f5a1ea401a86b10eea0a441a58ce303ce09846e7447b907620e441f8df3081e090c12380db15ae004408d86670836073c61b83ab0c024d045db820d00fe20bc32f88ad136a070c3ff817f0f86179c6f34243907220fc9a08bb704860abe41f88390cda197c20a8407055e0d240f381331bba1654995859685ef1a5c2bb42af907e20e4336865f082a101c3a883510b2e4d2a152c1331bb9091e41f9341107a19c43368419082a0064009801b0512345497784a90d422caa121c839107e4d045db883d1be2091c75182cf199e39a4353872b0a2614bc75482a50486371c15788d7136e4b12152cea30832101c6678247107e20e4353872b0a5e3aa42898e9f1cd2197c20d820519360b3c41e8df126822edc1b285b1041a20bc20a803502ca226c44e885910b6235c48282af1d360bdc37483fd04aa0a9467182c3051611ec24c887d8d1a1b3a374c83b107220fc6f98415081e0e941948d2e85ef105420383cb26a90a9641c883f19f63a6c20c8415054a0bdc75a8ce3267e0a2a157c07b00fe20fc41c8ad5107637cc10c82bb19f60ea415482af05f21ba446a887d01994b164d092c49b8f384c74f883f1072106420a8eb10522371a962c3650b6220bc6e14ea3848e383e41f88390d4e1cb26e3c25d19c511ee7548eb50ce2199c751850709aa10c2123c839107a20fc6f89341176e0d942d8820d105e091c01a81651142217c4d4847b1b871ac43d6447b907220f441f8df126822edc1b285b1041a091c01a8165113a216c4ad889b10b2235c456865f080e106c6678205193639a47528e9f08321054758847b05164bdc74d447b907220f441f8df126822edc2d8820d00fe20ec6f9882f04320aec67d83a905520abc17c825b11aa2cd4671843100c6027c6d88c3708f618040e181df0cad091e41c883f0cbe101c20d8ccf040a326c7348ea51d3e4d043388419022e4d3c1218247166a1a3c16780bd0d3a4902667c2e7107220fc68f8247016a20e441e883f1be24d045db83650b62083403f8035020e059459a889d05e6216c44280fc848f090c15d829a8487384c74f883f1072106420a82891d36095c67140db907220fc9a08bb701b6370c41c883d107e37c4338865f0836106420a8407022e008c012804b0092081466586d919364d5c75840db907e20f470780db00a2090c34e868b0d9d090e41c883f166a383c06d80511b62154c0128035083210541458219107220fc9a08bb7041a01fc41d8df3057633ec1d482f90552041446b89b71105036e707883f0832105406d8ccf0522090c12392da999f20fc41e88390832105434e86cf0d1e4b1439640db9c1e20e441f8b35107a37c49a08bb706ca16c4106882f0cce106c20a840f25221ac49a180b500564d346e3854926a6347c06d8c9b0c52333c1f782f919f64b84697811f0f5a30dc4cf81cf10c605e499b4ccf907220fc9a08bb7041a01fc6675353907220fc9a08bb7041a01fc1798ccf999e04029a6d343016a383c94886b1107220fc9a08bb7166a20f46f883650b62083403f882f01ba037c64d8d1f079e0bcc667810101fa19140b181f11162218c4cf87ac999f20e441e883f1be20d942d8882f199e22129a1c839107e4d045db8b351c1e4d0c336867109524a4436080050cbe106420a934d0a7e4b6c2788243015a0aec144534d907e4d1e41c872aa687002c002883f107220f432f841b083210542038031005a00cc10282910512) (q (ReplayFast.packedGroup 6 0x3ce3218243107e20e423d8de701e219b433380f30aee04b441f883915ae19b432f841b082a101c00b80110042009c102859519363774098814881e71784096883f10722b5c336866708361054203925702e615dc64d8bb70d2e04bc09881e71bba0d3412380f28c8738a441f88390832101c207841501e204b49458163176d11ee2e3847b24e10f261ac83c907f911ee078812d107e20e456b866d0cbe106c20a840f02e62edc08f81211a5e373419486990eb61a1c12381e7026637742328594848f105420383490d5a0d32121c0f1025a20fc41d88390cbe106c20a84070402326c1218de702fe07ac5db812f03ce091c77192c30fd5091e41d8839107e37cc20784070f861f3c123424381e204b441c883f0cda106c20a814683d703c409692a0828f051c0a4c173176d051e41c883f080e197c078812d0836080464d883b1be620f46f8882f0cda199c2d88365026237742cb85e70eea1f0c1d586010ffe050e98c87a881e71e5434340f1907620e441f8df30756180441780f110b226d40a481eb01b620fc41c8ad70ce2199c28882431c7a03cc65d8143028e373421c8db081e720e441f80db1c7a03cc20a840f11ea2edc194811f1a5d090e1218839107e036c207841901e60b3467d867103d62b5c20d8089054e2cd474d8115023232ec14d829d02360b7c97d8ee6848720e441f80f110b226d441d8df307561804417880283d703cc06d883f107210642078431264a0b3467d88d5011e3982079c83f107220ec6f983ab01e221644da8601105e03cc0a4c6e3100503ce0a480f3107220fc06d8ad70ce219b4333841b082a090c28884391b9a04845db817303d632ea130c04b0021090e0788859136a22b441d8839107e37cc1d58601105e1ffc12182608553179c26742618f8620ec41c883f1be60eac300820b081e101c0e18179072e11ea121c83b107220fc6f98431075603c442c89b50c0220bc401814901e6005406d8ad70ce2106c20c81b70116136459a81150096004412185370999090e768811b1d5107a634d844c829303cc00a8839107e2b5c0f481491a5e047c5db92ff002207ae20d84150cda23d40b941e981e6005406d883f10722b5c41e8df119961b647588e5b004606dc39c8ed8829303cc00a821901e221644da88d7107620e441f8df30756180406d8ad7105e19c43368667083610542078407044633ec0a480210ffe200c3e186e311aa31b4286801105360a741cb811b035205cc26880d900d1052641d8839107e37cc1d580db0ce2106c20c8115166a022417c82a881e720fc41c80f110b2050c6e686710832106c06d8119166a26d441d8df307561804417866d082a200c0bb8bb7023e34bc0a480f3096210e4218808b11aa382c111803719c5052641c883f083610543368177176e047c69786710832036c08c8b351b6234540a38223011233ea0a1c83f107219b420d84150242050a0a3c839107e19c420c841b01b6046459a866d082a382c01c814382ee2eda079c90f107220fc33884190836036c08c8b3501e2216449988ad107637cc1d586010416199c32f8cb3085a10e4218808b0a9e070c72484e102f23a442598e670bd24d22078c83b107220fc6f983ab0416036c41e8df1105e19c4336841b0832226c4d080f11a5e03cc5db85b106ca059401a81210232373459a80370072338c6d881430432088c67d8089028e370c258414785f210b421c84310a9e4a620a1c82f083210546e1829281e719b420d841502e6268406d8839107a20fc6f8882f0ce2106c20c81431bba168c0a38b35023207ac02f806119c61b641b18e5b0f5606dc0794147907220f441f8df1028637740a48363028e338a0a4c839107e050c6ee8839107e20bc4d0883d1be2168c336841b082a05dc0a482610f59052697f8839107a20fc6f885a315ae20bc00886e90f51051e20d84150cda05dc97f8839107a20fc6f885a312b220ec6f9860104162b5c417806500b236c42a986570c4a326c09f8010828720e441f8903107637cc1d5820b107a37c441781470286052c0a48c9b03ce0d641e583fd107220fc459820b01b620f46f886710cda106c20c841502ee090c3218b3500be04540f586d9016a396c0db81e88c8720fc41c8ad705fa338c02c8010848720fc41c806100ca2cd417e8ce281e3240c459883b107220fc6f983ab0416036c41e8df1105e19c420d841906be047c5db82430c86168c2d68ddd1b624a840a3814b1936079c1e583fd03e202d408a8b3510b620fc41c866d082a0fbc17e80f119c607c40328c9b028e4a0242dc839107e20f46f882430b5a36c42d18ddd0c86047c5db835f120622cc41d8df30756082c06d882f1c7a051c0a58c9b03ce0f2c1fe81f105fa03d467180651c1507ae02f8061199503ce4ac88b3107620e441f8df30c02082c06d883d1be220bc338841b08321dec0f381451936189432b81eb016a03cc08a8b348dd320e441e883f0dd237c2121c839107a20fc6f8835f105e26843d487ad023e2edc336841b082a05dc0b9826104861ba60a181411bba1dec0f3426180b601646654243a5fe4d1206dc839107e4d045db82431a5e1ba4469885b107220fc1308c9b01b64d045db820d15ae199c20d840f039e05e40ce8ad50022364c4d9819f078a218c6f388b10c3e07b256ac83b107220fc6f982431a5e) (ReplayFast.packedGroup 6 0x221c486898d12c6227c32b857d02c926d606d8555060220ec41c820b134626944428105011623b60908dc50872374245bc5951bc122be41d8839107a37d406d806510bf33a435a8f86816720ec41c8c3b107a37d406d882f083619b420a831f06be380c3b6842d023e2eec0bb8035090e36d421c93250165121e2a886b30b5a121a059ce03083610543368177002e20ec41e876d107230ec21c806100ca371459c8e310116499405981ea90b70d3436045a38d321a5c41d883d0cda199c20a840f0aee168a123c83d107620e4336865f0b2a091c6b2879f07511b061d48d6486b31d4434582af8d3e1a1a121c6c10d0d050e41d8839107a37d4336865f082a101c2cb834d1bc2079c3bd81351d7103ce12180f3085220fc41d814302360d6442c82ae83d720fc41d81eb0861216641e883b082a103c0088445003a168e194876c8287090c2148415080e050c0f385a3069a091c3a8885a8b4720fc41d835988621c4c1ac447b8852005c247844a86b323547c542af8ce2199c3b9851082870cac23d841b082a19b40b9840f0cce074c12180db107a20e432f859702860ea42d186ef06b230e41578c2a8b4720f441c8cff19ee0abe3bd82ae86b30cac23d866d0cbe165c121840f0cce106c0e9841502e6050c1d480f302f220f441c83591bbe04cc3b98eb4875320ec41c91e3055e37821acc5b106ae083406d8839105e19b43338601075622dc09088030d6a1acc4da89bd10b2217c4d088af0f52070c3bd8cf71b96335c6d28089011e15dc99984391661050e06d883d107620e44178b7f16ae2ee45dd8bad16020ea430083590dde168c0a1880291a7258445748b786ca487a122c83f107a2cca121c8d301e610a441f883d0ce219b4333865f0836105412182bd048a4c740f3847b108623b4008811b116e05cc55b859718da144456a822316022cac56b8b338d421b42595c48f00d92b5e41c86710836106408c8b2b15ae2cca595c83d10721dec0998ce7166e00dc7094b01907a20e49854ad781b620f441c8ddf1abe335a56ac429107a20ec3b6876b08721a0423848ed8456007470148b782363bfa122c0f304860af446984290d5e243c122843111da004408d88b711eb1d4434348ed8cda106c20a8015003a08940bb8ba4916f036c41d88390cda197c20d8415080e165c9988173069a1bb40f391e31bc22eec157c1331d71091635782bd11a610a441e883b0ce219b4333865f082a101c28887d700221a1c08d87510b2e0d34238824f0872088c3b64243881e234c214883d107619b432f8415055e091435786870ea20ca43b682431c050916214883d107619b432f8415081e4c74194847b0eda1dac7018681048710e422284710022046c2cb40f3881e101c121839708521d4c07986a70489216e3388667116d03ce3a987c3085223b406d84310a9a199c207841b03a220fc41e883b107220bc38988d510b6398461c8c3b17da03cc2fe87fb05f62c044da8859130e1cfc35a86b317c64ccc60e42458ce2199c12288b78ee61444239c6970d0d091646986868487199c207841b03a210a441c88b7048a23d433e8681053e090c2398ed509b7136c6198c1903162f6a239c4290ce2199c32f841b080e080496b80e1115a11cc2378509029e10f400848d78a5e49c226dc4db190205fc6c642438cce103c20d81d101b620fc41d88390862133c3868ad510b61bb446b824295ab036c41d8839187630cc60c87cf12071bb47d148f588520a74476c8d324f1235e6f681851b2d234e20c840f0d321a4416648b7907620e447642458cce197c2f488b309920912459c4290a5e1332456c4290a621342431c83b10721fba430c861116d216e76e81b71cc11dce41f883b0dd31a443874643891e01aa26dc18502fa325a23dc75126550abe20c840f264a0b32122c83f1072051e353872a81e7022c0468bec81e33c6c1998f9681b720fc41c86670836103c06d80f103a630da078c0db107220fc338841b08321054207840701e204b40a3811925162cd45db80f30862022c0b18e0a83d71c4c46a8e608293106420792b304461b1497282cc81e719c406d80f30cce14343718839107a20fc6f88419080e103c20a80f1025a051c9458bb706ca16c420d8119166a20ec6f983ab0c02082c417866d0cbe200c4da885912b226843d487750b2e37742be8e571c5203e432b414781e603c4096883b107220fc6f983ab0c02036c56b883d1be220bc338866d0cce197c20a8407006a05246e681eb176e16c41b2814718da4b042868db10dc61dcc401931b136a332c42c89a10f521dd42cb83511bba0094122857f08e23d520a3c20b107620e441f8df30c020eac0a3847b038607ac5db811f1a5e03c409680db0ce2106c20c840f0116023c59a8cfb022a008426d82cd04460abc16f824d048e092226dc4d3264911ee457885f137a22b442c89a112b220e441f81eb176e20ec6f98601075620f46f885b106ca036c41787a91006395c06d80f3107e20e433386710dc614342188775107a37c40f58bb70b6203c4096883b1be61804105882f0cda197c26d86570afa165c6ee42439da21364720414781e204b441f88390cda197c20d8415080e05e41008c9b02fe051c6f34149907220fc078812d0cda106c20a814881e703c40968839107e19b420d841501e637340a4c1210291)))) (q (q (ReplayFast.packedGroup 6 0x2ce34e872a80ab25844444049907620e441e8df501b620bc05986b100aa4bfc5dd83650b621eb44d189a51312050c024920b1671012641f883d083619c420c81170096012436c4143828601fc41d8839107a37d402a92ff17760d9405986b1105e16c43d689a3134a2624442820d01b602d40a48b3901a2034c6918dc905ea151c39e414986021554080414381b620e441d805502862ce4180882f107a37d497f8bbb06ca02cc35885b10f5a268c4d289891b6d050e20d867108320464010811480ab02cc35885a3107620e441e8df5107e20bc20d866d0cce197c20a840f080e050c01a8cf500aa073c24c81eb03a630ec105824517760d942d887ad134626a44d28961110a26244508165025a052499986d10d3e166c1a886c08293082c01a86b101b620ec41c882f0832103c59c806706021554990828302920412122c83b0cce02cc0a181cf0946168c41e866d048907ae0598143039e128c2d1883b107220f4336866703d62eec122cd590d0215dc3b441eb80fe050c01a80b30d6220ec41c883d1bea036c417820d06ca16c43d689a3134a22140f59327167107ae41d8839107a37d42d88365028600d410680b30d6220bc3d689a912c222840b2812d039e12642d1883f083619b432f8407020e018c10286d1193a1a7c098859b1bc1073e20784150166050c41f883d0db20a0c2d1883b1a521b3a02ac143006a02cc358883b107220f46fa8adb01b620fc417841b0cce103c00380170026380c0e98c3b0416073c6da86d90aa216b402c805517762ce41b283010f5a268c4d288851312041499080890dc6387c68041cf907620e420786670836004c0e98c3b0416005401a80b30d6220f46fa80db105e106402d805717762ce41b285b1060215543d689a3134a22144c481052642052604486e3059a34020a1c41b0ce219b420a840f02ee050c12281491c0612a407981cf00320ca20e7c83910762eec56d841b0cda199c2078739039e30ec09085771ba1052641d8839107a37d420d84150cda05dc5dd85b106ca02cc358882f0f5a26a44b088a1041a091409681650286268c4d2895b134226dc4998adb0ce2199c20c840f085a091c19d84391b8a0d8c0e9811918762ce408f8037011634c4674814903d50d8e06d854d107620e456d882f0836199c32f840f00fe1ce40e78c3b0bfe195c27084b30bca37b42e58ed4867720ec41c8adb0286091c20d84150cda05dc5dd82450b46199c2078dd1089e048461d81cf02362162123c43d087e3d82122c1430166168c123848d048a1a8419d8e03016619b432f8415081e101c194826f0692308c2cb433b8166091c35088391076106c20a866d02ee2eec41e833a848f20ec41c841b082a19b40bb8bbb0cda197c2ca883d1072091c19dc33b0ea21e6a19dc83b10721054203885a828720ec41c883d1bea106c20a866d02ee2eec1b280b30d6220bc2d887ad1352258445089a3134a24142d1883f0cbe101c6da86d90d9e1a0434f86a10d461dac9708d01267e0d2c4218d6511aa37140a1859b0751050e41d88391aca036c17d883d1bea2eec2d88365041a20bc20d86710cda197c20c812d02ca00e459c8119022e027c61d83a70b260f246a0815c816720ec41c883d1bea2b6c06d841b0cda199c20a840f0166073c0e98363090e05dc5dd81431b6a1acc716803902c62ce475880990e71050e41d8839107a37d420d84150cda121c0bb8bbb0b620d941b1840f0cce02cc0e9807f039e168c56d80db105e19c425884af25de10b4008833b033e046c64e8ded02861dd43a886ab0f521da43cd89a1087211744db8dc51b9224cc2a685f124d9121e1b1840f0cce106c05981d3039e05e42d1883b107220f46fa8adb01b620bc336865f082a00d40098011033a0cec0cf811b1b2e32746f6817302860f14104861f17761dd43a883650b621ea43b4899f0aee270c21688b1090e07b46da8131091e22da1b1c41b107620e441e8df501b6197c20a840725fe2eec1b18025004600841028c9d0afa36d43598eb1025e0d246b2457d86c620ec41c883d1bea036c028885e86c720e441d92ff177620f46fa80db083619c43368419115e36d494884af19d200b46af8117167102ce41d8839107a37d406d841b0ce2106405992ff17760d8c457857d1b6a04649488b391abe33a21b1c83b107220f46fa80b31876036c013888b0ce219b41b184a68afb20e441d80b325fe2eec0028c3b083619c43368419110e22bc6da84af0afa00b408b80aa915f20e441d92ff1776221c216883d1bea0d9406d882f083619c420c86b3090e00e40b18b3919123ac2443c83b1072106c338866d083212c497e8db5167236fc0168116816720e441d883d1bea036c338866d110e02cc258888a8167221c41c883b016634c441e8df501b619c43368f870d661ad46da8ce9094e017403180f3082a103c98480a8913f004c0084887907220ec41e8df501b6221c445d3151b69221e41c883b016634c461d883d1bea036c20d86710cda10541b18177095e2eec079801b0afa02c4959885e8afb20ec41c888686c720ec41c883d1bea15f41b1836519d201945dd457d891e00d441d8839107a37d406d882f0cda197c4578bbb0b623e1c35a8ce900c62ce41808555136a1ea43ba85931bc215f44764887887204846e8457d841617fc04581051116) (q (ReplayFast.packedGroup 6 0x206e3be8be286ff178474841ef8d4e07ba196c33317c507be35486a50d3a101c20a834b0d0220ec41c882f17da339c4588f871e2e21fc14f87ed0e4e3e4c0f7811b19d633cc5d68be318da1df431183cd1c0a3d9440d832d1382270c480890308a62ce41bf87c907fa0bfc6644b39907a30ac3e5490398da20f441d8ccb0f9232dc35a8d7883df20e4340883b0fda3e4c0f78f171f0e101c20a834b0cce197c2f392711e9a2b6c3e28903136b094c92e490399a233543be8f651dc23dec1c28515136921fe78b92df0d3a22c47c38ce7025a2fb42038415069619ec41f883b105e103c1cb8179023633ac6798bad17c61df431183cd1c0a3d947918fa51036108c4e58961116a07b448182950e1e491443f8f8a920720f46198c371872069c61e48b199ce2fb434e8407082a0d2c336865f0b26199c458872719ea4bcc4818f1b1e522ce42f3811b19d633cc5d249038cda197c2c98407082a0d2c5f688b10e4e1a746738cf525e633a42038415069607bc05a86810836199c32f85e725ae2ce4997890299eb33d42078407072e33a608d8ceb19d233ce3418419082a0a2c1488cf1802a48b2675c6830ce219b425384af19b7005c91648b18d3a20fc41c88b10e623d947918f970a26336a673cbed080e10541a5866d0cbe164c0f780b508362adc10282f51207079c0f780b5107e20ec20d86710832341c6a88d5518ce1c9c6a480bd16520454673829d25e634cc3e882c30f92240c6a14ce79a0e20ec6aa883f1aa219ec1bd82950e1e33ac37792431e3d2fb634e8407082a0d2c0f780b5107e20e4338865f081e0b3c398829b053e14fc5f68cf5072e33cc08d8ce719e22eb47c38be30efa3e3a64dc83d193533d61ca92fb1e2d33ce2078407072e046c6738ce919e31a0c20c841505160a44112922c99d319b432f8593174a3e1a673c6830cf619c433684a7095e48cc3eb922c97db0bd40f780b50cbe106c2038205156e0b3c14d8415069619b42c9883f107a19c420c8ce71aa2354c08a82bb05162fb47c34cdb884620fc41e8d171a32116c35a923c9937326c662ccdb0d66331a5d2c83d174a3312673cb290176319a5f6c6b519592e9641e8bed1bb22e920f7c6a903dd338e4d7891b19c3108c22b4cdf81360b32662cbed1b461ad46624cd9844222e633c9301117107be35381ee99af4c8c76a4cd5907a20e406d8deb0d6a337a669c6670cbe178a56dcadb15ae20ec0f38adb0f92355a668cad715b60ccc77085cf1ef5333e41f883b01b637943e48d8683df1a0441d883903de1fb41ca8e911ce620e4340883b0fda0e543f5883f1072199c32f82e70e6214dc2f24ccb99a21adc6cf4c37907a30da659c01d046132c63eb844a995f0a543874ca7809219e261bcc37187230ca652c423249a08fa651c423247608fa59cc83b10722ce456b8d850f8e360a650c9ad1172087264ed1d912212ce641d8839167236020f7c6a503dd326e41f883d1b4e378c35c8cd8986720fc41e8c3298770e1476c4c2b8d6a35aa5ddc02918552cc67d28f2316623b825cbc33316630e1492141ef880e10541a58e85107e20e4336865f081e1a741738731053e144c29b837b072e3d340bc8b31023606a40d1859b156e079c0f782f59eaa30ec7c741ef9a0e35446338d4f07a20bd4104861f03de0b4445a896111c92cc6203841506961a0c5cb8b3117762adc5f18f1b1f2e3ac490888e9135e3d6c2bf924699130b3c9214c3b8afe3aba5f6c83f18752ade5f68e9f066a2ada5d6cbb9175931b65dc883f107a2ccc3e487cb1b1e1ae46b44b33907e20f441d8b329877334c6ec8da0977320f441c80db19962ee435b8db298731ad435b8d12986f20ec41c8ca7194a1f1c6504c339a3a328c35c8d10977707cc0148bbb0af930ae08d81f302bd307608d81f30365306621191e880931f343e9804897c720fc41e8be31ab634f435a8d3e97db0ccc55b40f19e3603c49214be3907e20f46578cb10d6632aa5edd22904792eee3418011083619b420a815500a605da5dcc83d1072332c67348b1907a20e44588bb90ef21ddc6834bb9907220f445881e70ef6346a5dbc02903e603aa5d6c415080e0d2c07881e6974b1acc66a4b7f86663c5a59ccdd50f92375a59bc96f0cf12cd600a8010966737bc67086b91b5d2cc634186710cda129c2578b2b804248e2580cf1f06663e7256dc83b03ce34d43e38d3895af1f543e7804895ab1a0c33d801b089526d641d88391aee35f43e38d7a934720ec2188d730f8e35c24b4c4d51d8d24164b491f690ff1b6c92e4849817a02fc62b47639b7636e43778cf2819f366c67886ef1b3101c60eb80cf0006212443f406f80e2001403747578eae1d8c34348ed8776074a46ac30d022922de31b8592916334246908d1882eb01340ba44ad8ad60c5408b44ab895619ac25648af877e2032450c5592575222e00981cc9113158430286748e7b20dc39e48878ad204520e9c21303a50346068819c90fb0eac40042af8eaa0aba42fc0170d1a367242dc14b06d6113242cc6930895210e349844e8d83196432e850c8b9716d431a855b0ce915f601480e289c3195c99d81f0890f000c927818e889b16e40b943c980521ce21d4c7550fd90d8e925823c8677112422686930a19091e16f829e848b20fc41e86a103d7123443e41cf8d2a48aa0a1c4f10155) (ReplayFast.packedGroup 6 0x4a3a457c83b115d235610b88d4910f085c44341438036050a226c215089907a600e81e890b3109c42c4843884e210a0a4c20f029130f641b93209877109c95e4c398b764b2a61bc36f25c130ce2b092c0984700649304c03884e4a3208cc2170231044e10b81128223085c0884117842e045a225c4270895045610b8114839b084c0e641cb8426072a0e8c21303a1133621584cc840b0844102420184220802224c4270891113e213844e97db20dc8ea4447884e111a238c42908e111b6214846c88df10a42374177842a05da0b8c21502e105ce10a8172899710ac26544cf8856133a3e0c83d0f8107fe10881fe84070844101482d907220b2406c83b101912b610b84ac90bf109c42f485b842a216a5f1ce0f00912e960f78c22972f18249684b398d52475a468c9a511a12ade3fa87f092170ff432b92a71215259633c8ca112c9240648083fc92df0ff4486890a92cf1a9c29d802d25b9247e08380ac9237041c07148e188460d8a467c9c311c1231e27882cc8f8b478445d47a3859a0a6a36bc32b063913461bd82a10539115e21584d1034e03aa20dc07b24010ea6161829c86ff0b7c015825085eb10ac34342a9872a0a7a078c6b70f9501667488395107620e41d4404983de20fc41c86710cbe1cac39682e70a7e10ac02c8359009207bc8eb8f16809303c40f791d700b20aa408d8ba50ce220e441f872b0cbe1cb4173853f08560b3c41e837f08363d6c7b584570dae08ec46788c711fe26bc4b782f50cfa1e7433c832b0092490a36bc25904ba3bb46788e2285eb2e944b382f488af20e40f7883f0e5a0164167837b24860cac611441b907207bc41f872b0e5a106c02c42f58cf207bc41c883f0e5a0b9c395865f0db61f1445092e51f150aa60f7883d107219b432f8415080e0d242ca87a280b307bc8eb8f1701e219c441c81ef107e1cac32f872d05ce14fc167851323ae0dfc17a8457085607bc920868f0d1a2fb42038415069620fc41e866d0cbe164c154811b004600440ad805900b61b5a17ac671107207bc41f872b0cbe1cb4173853f01e20dfc16782f508af3d947b58333047e233c46388ff135e25bc474845690372b6c1bd924288af2e94653921085eb07bc41c883f0e5a0b9c338872b0cbe14fc078837f084610ac167851323ae0aa417a881b1f0e3e4c08d80491a9a115a40dc4230ce220e40f7883f0e56197c39682e70a7e03c41bf842b059e144c8eb82a902360bd47cb84571f4a247c92144578846115c797847d19b638d217ac2f5107207bc41f872b0e5a475c203841506960b3c28984191f0e0ccc65184751e5e2f8c34d828a85eb19c441c81ef107e1cac32f872d05ce14fc07882f506ff20ec41c839506fe1fba17ac0f103de475c41c883f0e56144c39682cf0552046c32f842305ce19c429f842b1f260bd47c3881b0666247c22b847d1e5e48fc71a92331975206e0f78839107e1cb414a91d7080e10541a586710e56197c173853f08560b3c2898adb1946228423a8f2f25ca32c217ac83f10761c3c336865f0b2607bc41c872b0e5a108c8eb8407082a0d2c16785131f0e3e2c36d867912ce26bc48d88c708ae08ec23a825310364912154cab705ea3292078c671107207bc41f872b0cbe1cb4173853f085603c41ac81ef23ae0aa478b4b31a3ce115a154c0f103de20e441f872d059e1cac28982a9248219f459842a99d220aa2598c1ef01e219c441c883f0e56197c39682e70a7e10ac580c68b0d0d03c60f791d701e23c5a4dac7510ed103c67aa81ef107220fc39680f10e56106e16785130ea207bc41e88390f3a1e6c1958579194903c60f791d71e2e07bc41c883f0e5a0b3c74880f105533d947b58b971d9503c60f791d7107220fc39585130e5a0b3c1738b390ce2197c29f92fb053a3a44215842301e22c0433e82a91f4a2cc448f845708ea48fc23e847711421f4471a8f450f8a008c00b89b500d50aa60f791d7107220fc39682cf1d2203c4338872b0cbe0b9c29f92fb053a101c20a834b08364b5c33686670832103c61985791806074415d82a9051630e2601d2fb1d2220f441d833303ce1ddc69b8c6b1ac2300c3e4817d1dc50aa621586670cbe0aa2580c1ef23ae20e441f872d059e3a4407884230e56144c17386710cbe14fc97d829d08561a1c61d8fa51662247c22b84771e8a1a6c61b491f83de20e441f872d059e475c48d891f135e25544b388cd0cf208ec36d82591602073c7804c3b83de19c441c883f0e56197c39682e70a7e10ac34391d7059e3a4407892fb053a101c20a834b0cda30cc2bc8c3b0d36089c61c4c3b8ce219b420c8415051630dc61cc4a7103503c60788f98986f10ac333865f0832103c34982cd055313c41544c3383de20e441f872d059e1cac289833319492ce697d8e91156e30cc61b8f651ed63b2c1c28b38986f101c20a834b156e079c97d8e91107a20ec5988b390eee15fc6b087c91d7930ce6198e731e1e3a7c761842308b601e40eb927a9867329473d8ecb1d4a01e40eb8c2ba4ea08fa5f6c1ef107e20f4338866d0832105414484a90dad2eb62bf845a9037206c5dc4ba588463d5259cc407082a0d2c41e866d0cbe2adc2cd81e71a661ddc69b49c198ce02f45944999804e2cd2038c07900e1240e012923881e330ec078481b90362e92458c4570db6353243fc9851331))) (q (ReplayFast.packedGroup 6 0x3ce7d287c319a6002c0e780490d62106420a83a901e632fc66ecb39051532fe41f883d1076337456b87c71b22365435a8cbe99bb20ec6678d6f0d6a33743e48cb89adf20f441d8de90f9236226b6c7c31f4a2f8c41d88390cce197c3b982950bc635bc56b8d6c9adf20ec41c8d671b5a1f246d54d6d9ade1f1c6b64fa59f3a012276cced90e753e8e98884329f3b07bc41f88390a5e1caa7cbd25519c13dae26984329ecb2f8c41f883b10721c4c38682950cfa1fb2431cbe3107e20ec41c87eb10c619f46574f6180f221427adc02708e13d56161829a9e9b10949964f45a60610d2797c6950d0d3c8e0138010980b4c5c484433b8ce2199c20c841503d2301419d4f0f8662481a684c0731a1133460398cd09dff16443cf4eed843a3b8e90a88ba9dc30b0c2844edda3ca08f2671cce312513b664c589c89dab09b47634ecb89ee1332763c02504993b0e23b8d8399c2360c48c4e2d88ee4c1270dcec31c5a096470d4ec384ae097c78d4ebd86da1f0275cc60f0762074275ac29f099a3ac60708e9e9d4b00742254ea38066094274fc3e304053a6e032837502ed39ee2dd85b308d539de00d92b49cd339d473b86749ccf0c1c08c4e578b7205da724c32b049d3906199823c9c7b0ce411e4e358d3a1a1a714c55d257d388e31e82029c3f0cd418e4191909a22a40c84e13840203aa707c3b506061072705c6a708dd38162128dae9beb395c72a841c9be73b54769841c9be30ccc11c4ded86660c626f5c2530475379e00e869b1b920c4c2258de18ac64afa6efc42524b9377618f82329ae708f41298d729bb321fc4654d739ae608ca6e8c6a31ba1340668083189baf4a8c3d64dd58aba11ba6e8c26f0499373e94b88189b9b11fc4bf4dcb86de0a426e4c01d0d361d3c189830f0461371e18a80e69b8b0a046e1c3251c6136fe2b288d49b7315e422d4db78cf611ba6dac033005a42026d9d2b70491355e2518d569b63004c08a4dafa3fa35f449589b69b4b149c6af4da3802601b26d0c527092211ba6cfc6a9049a1b2c39749ada65210ca1a9c51513590d3e1a98401069d26b64d68ce09b3b11dc2194d9b859e08fa6ccc25d0479365e346848d089526de23a89b69b27159c2dd84a69b1f006c2254d8d92f64cb26c2d20d1ab1042608480a89b0747e42194d798d4635e26bed235086535ee28a925508b535e613b833d049d35ce18f8318920b130c49589049ad7481418e4d69835a084c0e3867496031d4c5804d658066350243cc879122d249e96e84710a2611d44934d61802e123c95a4d5f891211ba6adc6a1091a11ba6acc2570439355e00b8c029a831a846a04d55884a21426a9c339047d354645a83fc9a93144c5db4d43927a255a6a0c48d08e134fe6a684589a7b109426a91da9a731a3400d8c03089616cc30586749a6f109c34686869a67095c92e4d3188ee1162697cca5103134a61958253049d348e28a84c323f6116a690c1631a3f04ec44a884c9a3b2144477831887270da41a6438d871a0e4a404c7530fe61fc441188090839346e192826b1c61346634d89ae9a2f159408b4393872610721dfc615077e074a4d0c9a11a2b4c5c3ff4d138d520b6c134824c9a2314042274d0981de0252683c5151831340618f876e99ff157467f49b7936e11ba67fc313257d33ee12f821c99ef094c10e4cf585da0932679c475086533c61908cca99d711d4289846e99d31d4c40387f099cf0b3c66ac7350e5d334607791fd10e60252665c3191993483c11049278986249c2194cbb9226257437d4cb7884e1d4c2394cb1864247c2653c4290d4e265a652c95f1395328e3fa87350de92ade34d801d089d270e26a8436936f144c26149af803a08d24d6c4c308ea134c22549a5a3c211624cbc75324bd25e62148978931b123c0138068930b1364261497f89aa10ca4bcc0310e7125ce28a845a92e31cec4b6c98b12ad258e2e38ab68677109c19d496190664c6a4aac427262505d61ba81748c87005c321487d906621f249fc835263d24361b492a4886f108421b47ad906a1eb23d5c8350f55070e10581c2902f20c440b48199062206240ac831102903f610780fc81ff083c07f4435884210d2219c42108651ea641a87a88ffb20cc3fe44558846115222cc42308b1041610781048203083c080473f906e1cfa0b2c20d02c91ffe41987fe900720cc40147fb90661fea400c8331001130e21284c2898b109426244c1884a130225fc425097d131e21284c68e7720dc39d48fd921a23f246fc90d11bd24964b0893e91ff258449248b592c222d2001c8ff000523c647f88f0913323fc44c487991fe21e2436c8ff10d922ae4aa88aa912f255444b489192aa224243bc95510ed21ae4aa886a927b263449e4935931a24d2471c98d11c5236e4c688da929726944a54945934a25124a8c9b712a124ce4db893291f326dc47c46e193861b82454c9851151223e4c2888e8aaf265c2ab495d932e25fa439c99710e5256e4d7897290cf26bc4334959935a25c2370c9790dc119e64b686788caf258c32b495792ba195a4a0c95b0cad24264ac8656920f255c32b45579282155a1fec90907f9215648383fc800721540014ca1907e07bc9a348ed884e488a0f6c20903d9040e107810288b7108c22d41f1841207c2445c2131115028e05188ec914318bc4504c6b907a) (q (ReplayFast.packedGroup 6 0x339623a8ce0903747cc6ac41e79672168c0f780490852079c9668f8083cf079c0f7883f1072206c3964a998b220d2a40dc0491e260b3c98e86670f86197c2f18a991ef60ccc40d4a99907a20e477f41e79e2610542038ea906920cc40f380591eee1b6c0f7883f107620e439682cf047e490c8ec87c91532496a671cd8b02fa30c266ed24901992ee620c841500264bbc1498bb8934720ec2188dbb0f92268a669c6df0b9e212a3b1c83f10761d8a667c83903de20fc39585131209333620c8415081e101c66684d91c961354666c0591e86135c730491f8026247a65ec92d118132868ef84be993f00cc1274c9b92d632669028318990320fc41e883b1b7a333435a8dc098db1adc10e4c35a65210d25dac2cf05352cce4ae86f895b300bc12649698846214a4b2d20d04412296012801090c701e4452482f98ee318c0998b6090271f1c640481189e213323ebc6dd12091f4628a8ce325f1036e06d804881e700cc23840db81b603cc7c947738cf21bde03d8d548cdb0aec00c82308b5b0f4c40c435f8eaa165a0f6c0151f31052e214868681e710a40f792cc81e310a496640db88ea03c406d80f30db6052c3e381ed1ada19e449681ef1ede212c25f807b0a263a14024802d08dd0cee223801b0a1907b60a580f101b61f1c3e1883f107a0cec0a580f30de603c406d87c70f8620fc333865f03da05e42f48ccf1b2a33e20f6c6b108ea03c4269814b01e61bcc35c866d01b607b43158811261a036c3e387c303de20fc41e88390cbe101c3a8879b0092334c2c88be305ce081464841ed81e61ac423a80f109a6052c37986b90cda1bdc3b985ad0a961fdc417890903da49a41af47739bfe135470046f792d23b42336c059107e112c3eb8773193d0d7e33387c30cbe11d407880f301b6052c3e387f70ff21ae42f184d30d6220fc64d8c2d0ee6070c26e84d91e6907b6079814b0fee16b4417854b120e4cd44af86b90de6134c07880db0f8e1f0c23a86b1107e19b4333865f06be178c64d8ccf0ee606649868c9110261ddc0f68dd3025a165a1afc9a90f86199c32f87750f520d7c2f1883f082a103c64d8cf9261234b20a5c0f30db603c406d87c308ea1ac441f883d107620bc333865f16662b4c6f785ad0bc6379456b861d19ae4cb46c8817912f61bd437b84d30a9617c43b9814b0eea218c61a81990fa23262431c20b074e023c7ca47d1905e08241e992d2829720fc41d86670f86197c2f18de50be2335c0bc80db0c3a20f46f7882f0cda4c3440987790eee35746ed8597025a052c0a98bb5193208340f688610cad03ce078847500b23ddc21286df0fa22ccc12980f28fa301647bb86df084a03c406d87c70fa21ae407947d18f8620fc41e833b8cce197c2f18de281e33dbc35b80f1065a1bb436f8be316720b9c1678ca10a26377c739807b12090cb636f842501e701645f18b39059e497478f40f19ede1acc23a86b100b207bc41e883b0ce2199c20c841515b2339419682a110c61bc46e0850701e203cc59c868705161d6c11a432d907a20ec35880590832103c67e833b0fa2370419682cd1cc23a9426b8f4290c701647c547d1907620f467e80590ce2199c196850c86771b7c21286b106761f2e6c686fa8677134c26a84d906761dce079844a867720ec41e8cfd1c9a0cb620c841505763372079c419082a33b2078c4271cee0cea02cc83f10762f8c7d280f308ea3d3402c8f71065a3e04348870f052a37a45dc8ce518da1f24078432d809210a40f781cf8ea6377202cc049194214ec0f787730d2620fc41d870f10c6134c59c87d10a260164739807b120a1b7c65b8f2880b303cc23a8ca10a261f440e78b391e9a106420a828b10c6134c3b9850317c61a4c02c883f10761c3c14a82a119ca2ee4371825912ca1f2c36f839f078e3ca47488179070e23dc47c89b3138a2004320881880b310542038ee71c8a01dc48286df1e0e01641a5832d1e01218e07987d1039e3d3420c841516720a2c672847517722f8c41f883d10761c4c7b282951e5231b43e486b70d6632f23e8c049194214ec2898f4d1d1201ec3e88e5b1b5a24123e8c049194214ec7a68e8916723c6c0e78419082a0a2c77c807b0a262f8c167883f10761a4c972870f09a61f44431892923b208ec70d8643804e190a72dcf4d1cb63cfa4b2c42512c9478e12c823a99cb11d441e883b16661adc3598ce49f3309b41184f4d81e611d40f7883f107a1a2436740f39e9a03cc122804881e703cc7c348639f4a3dc426184c10dbe171c4318f989e9b3e9441f883b0ce2199c7a6868923c61c3a3b9cfa5107e20ec33886670d221dcc8f1cee10e193d360798f3f1cb610cc8fc8dad1f4a3d347b84e5b9f4a3dc441f883b09a6135c38982c31cb536b67d28f710dbe36b47cc4de9839e106420a8cdc81e72f8c41d88391bd203cc3b98f2985422f8c16781cf16723c1c79491db84b208748ebd2510475475642b89769bd31d4c3b982950fd9212e212884a9bbb1a443434dad9f4a19c4333865f1eca218c28485e51b570e541d44d95852a2f8a6b7c2531bb935b62128f6e81e735b43588fa50ce2199c02480f31ade0ea46d58d950d2610f49724daba55a32826cac509264935be02484291f4a2f8c41f883b0ce219b433382950e261c3c21d84b10a1232fe013889e81e72f8c07982950ee5) (ReplayFast.packedGroup 6 0x45a960c01909ee4af616480aca577093c1ee836700914ade34d8232a56712c423852b187ce18fc10152af8c0e20326c1c4791b0533fe3548cfea54b0acc95252a7853a0a7c15c82b305ba1072952c2b90d4609bc34782951ba2092c00283d504660d9c20e521f8576487a950c55d0e420a6c15982bd257d4a7e15e86950e214a661b6841ca52f1a3c15752918d3223d290fd21f05353e2e3088f8aa51f0c1c06c8114a51b1d4493b528b85760af4288527b8c621f9c416527587ca0f6c14f526d8b8216f40f44e0387ba380a934c72924cb1d4c3f95261803a1a6c9114f8b99fa3e2c406525f87c220b292bc63b07b620b28efd1df0999493e395924d8e66492e18492bea48f18b433a85b50b6607a2922c5cb0c6a07a42d98674a3bf007434d91dea4871334938846f25ba3c4e3168f12a483135c219523f857a1a5438a523d8c723a7a90fc2e5053a47a600c82bb0cda47a490f8234a4770e5439487eea47330143ff52358e821c3a919c00524470a7414d8231046a484c1d69222a43f0eb490f522b8d4e1cba911c3d7243f0c1420e52158c26074a909c23506de08c2905c01504fe08c2900c86f10f547ee00a827f046547de23f8432a3d30aec00c866d06de08d28efcea50a6e2d142674dbd806636f28eac01504da3e627d2c02b0d520bb41284f779eee010a7cec60b0ce93e6611883b504653e562c8815a9f2700cc96e4f8f85720a727c5c3b305393e1e1708f4c9f030eb414e450f91b623ea285c50f0cca142a7bdc3b105393dde4368916918f13bc4634f7188f210ca751c6af1d453dbe0b180449d37170c74d4ea985be00ac3548ea9048d3d963518b009e9b0a7c1d7829a9e870b5479fc30f05353cee170829a9e6b0e24794c1ab1e3f0eec14e4f1b8d5209e47634f178d521cca789c5b511113c2e170824c9e0f0b841544f018a724b723c4cebd0f12377277fc2c11df30e2c14e4ee7922624ac97c4ed185860ea405783b103424b52757c4ed091619d2742c6af00663a12754c24d1d230a6c1ea8e8986d23912742c24d06d20a7c1ea8e4d9c9a0a7a73bc3df02a618e41024e738c7a18fc3994e61857e0a7272dc2cf052d393614d8e4586160ebc20e4e1b85be00ac707c6a9049909261248e0387aa0a7a700c2b3053537fe0158de29bd3085c10a80251bd137be0db8ec09bd3005413680669bcb085c1088de385be038a666c6ab1999377e23a806e9bb7001c0d54d8584ae08ec6c288c49ba7095c6e088bb1ab13706108821523c2476422d823d026604d45ac4ba7842e084410a8ba715da02f45b3436388460d8a6dec6af08dd36ee170829e9b5b18e40ff4da9827a116c44c89209b4f008c39c4d958d4a20743cd4cff8e5a1ccc67f824c90e30254021886710e136461ec8633034e0802263c6df0b9e131a66fc30d19bd363e21292008ef747648f084590ef608f26c6c3311db935c60838013123e02ac6b6c3bb25a935a608c8d5d860e0a6a17dc6ef05f5355634e8b009a8b4a741564d39828a05ca17dc2fb0e7534b631b83e10f2e20b2687c29f05360ebc18682cc9a1b13bc2664cfd877a1c2c4064be78b8a0de40bb4b1f97ce022c0478b1e97cf2f9c0468afc99f30c5408c4ced84ba1af48ea823c99af16d42e1815a8d8b17140b942438d8a090a35fd2bf101a1afc5804ccf8026074a666c0310b224b72662c7590d0d057624f86d482b30564005815c995b1d5493b4c8185c23d52627c5031b1d313614d83d7053930fe34e87410e5d2f8e05880ab061a045a5e2c6890a0a2efe3a08710977309dc19f824e809301247074809809220225d2c0491a712dfe0248d68871b01241c64889809222222e5c0490b952d1602492c6967301249644adb80924b3a56bc049255d19d60248674883b012420e49a3856e0a6a4bcc0490536093412882b706d21072487c4d300b3144c266404980b20122469c253047120fe1bd829e907b0c8466c483b99c6325241cc17f182d1d8e03988508ce3343468787c71a15199e6ba843480b33e7402c465f8a2633822d1c42110a510c6150829a826f225409b441b97a204bc5a74419978a04c45a241efa52a206202cc0490852168c0f792cd00b23e4a20acc21190e05f46b8440f977e313c0c28c4c865b041c0344245872a0a72114c37b0635079e36e81c3884a214a06dc3ab0c02070c46989bd0ffd016602480db107a20fc0f785a30da210643678499082a016459c828880b30cb402480db121e4c745d286710cce016412285070f86079c41d865f0bc608a46568f8f08622dfc3e38d448453012406d890f263a2e94338866700b2091428381e70452268c56d84d5261a0ccc78542298ce2199c02c804901b6091428385a3107e07bc41e86cf09321b440f3841917c60b9c14a81170ec6380c666822901590cb606d85a3107e07bc41e86d104a60cb40f3440784ba08ea06dcf87081e168c06d84070cce1f0c32f85e303ce01643388419082a006c0098019187e2ee428382930f8e32b4640440f83ce1b7c20781e7084a07bc41f883917c60b9c3958e850a26106a207c04915ae335c4bc8b3917c63abc78b82cf25d1101e02c81e70dbe106420a840f080e3e2c6fa807709b2333a656c0591f16135479d4c3f907e20f420c841525de004c00c8da91b4e0a4c35a8cc486c715fc19c836296eb30fc656813116e9))))) (q (q (q (ReplayFast.packedGroup 6 0x308c10882151d023bcc03c8ed3064232a4110837b118206ac48a800b08662e7623a806896ef374c57e84bf173a085c1098c230286370474080791da617847c48f910db63bcc713842b0ce614bc3538d3316ee3c5401982e12596367c6de4b77999a3aac3538e271de619bc2098673082e08dc12b828906b24afc2588f850e5611ac23f879716ee32aa699c661080a00044168733059e0b846998f149ba712fc10b821302863ce26e0cafd1ea219bc25f82170426050c33984a9173a308c03f8e811de63e24713807908f23b4c19b85e1015602a47c884d305421b6c2198cc9135a244c78a825304be25747c286f90d461cd434586d295fb12fc1738afc9a073d4423c8cc984ae26b2661cec908f2385265ec3211953332418d44bf897e3db403d8e80897f085c1088213000212fc173829f01c615f41bd8005005602ac7b6807700fa38ec7238e3f0552399436f8f0e994311e419b44bf842e084425f8c5d85ce038a5fbc32106352cbe70882571d312c96198823e897f134c2e38005005600840168029165e12fc494c2e7053d12fe20982170422084c20b8b2500ee01f474b8e3f1d82385476480a918460b0c14a82891d7e3b6c07482570dba144c6e08929097d2c9610b821104263b3c03a8e530152308c150829501d2144c5924bf18f5e1daa597c00b042608440d5837b005200ac2e38bf7072a2cbc14d82cf17e201dc78892e91d4d2fc671d92e91c8d2cbe33986690a1a00a401680210056134c10b821105420af414a80e90a262c9403b8b2f1ca12c96209841705123c447128f4b1d4e3bbc5f88b2497ef0014109821701520b0c015802d0016084c10881ab000a008410b80a905420dec01484d30b8e308c1ca829501d2144c5fb8f691e963bac7868e210dbe356465e84be97ef00045978f111d4e3dd47bf83310db6481a597c413082e0a245fb8b2f1e4d2fde5978ebb1e0a374c71b4bf184ae370445d4b2f80021b7c6504b259e2238946ac8eee95fb085c108821301c603a400284c901552ba6209840d082e10146fa4a078826105c149802505150cde10b8213042a281c19b8afd15d204845928b2e973b085c33484f71da10e9e1d587fe866f085419b82131692281c72a8019074d2a2e33786610d5a1abc2cd43a7882610345928b9d024a0ca45c443379caa004c00c8a07000e00145f883371c3a058c75083a70642085410881550656104c2068329151634721d3c005000e08541088337140e39540098e1d02c63a840aa803700322fc433786610826085c20686730cd2330c194832118ba32a405b824101c639a219bc005000e395400c801317e2084410a8d03006e2fdc090811f086a24448ec83371c220554195932926560e9c11f8e18866f395400280070032004c5f88bf7023e340c01b83371c324ca41d3c2170422378c2098211081a37da19bcbf7000a001c72a801900262fc408f8121086a245c4618221074e24448ec8d0305fa00dc1b0841304221034994932b066e37de05b832918b90cde6fb820701fa01541fe8337047d4cae10b8211059e02e40718e0c97ef00140038e550032004c5fb4de39bc63832994c421042e084c00188411afa245c90684d3086a02bc09182a10441340e5f8932517ef084c5f88413081a0ca41908bf697e3104c10b82110426105c10a8e1702c600dc74c81551a062f245ef82890482038c9958bf09a0708541088e1702c63a640aa80370826085c20b811f265232a462e82890482038c681932b817639ba994c413081a0ca2993c84f06394c96090811f0ccd2dde1088215188604bc5bb4ee98f5e1b52592c66f0cd215da591c217042a32ac5c680371649281e00380050826085c1088213082e085400e8017003638245038afd17922d240b180371c762f7c0aa8289048215f49928bf0940f005c00d8e09140e094c7744a07802e006c704801d000e001420982170422103420b8215140e058c08f8e3b02aa0ca45918c5d19520a24120857d1a064c9605d8e38940f005c00d8e09003a001420982170422105c10a8a0715d22ddc5b18289008a219c42280b71bc638e2774c01b003a3ba49928405082e104c2068e43042a0ca41908b88a64b104c10b840d023e00dc1948b229dd3104c20682151dd1330e2098213081a105c20282151986007400d8e4305123824723825717be3ba65bb811f065232a2661c66f0826084c2068669082e101410a8e4b1e12387400c8ee90512095c5ef8b77024215dc661532388fe11dc710532189ee1c4c3f084cea51f157c947531f86de0d9c127531d8842214298dc019059208d260ec1f3183a046c98ac1ab262718240e9530d8932009c2374b13962604bc576530b8d1238d2984c06d00ce16d42b48674a60f0034188830501cd4c1618085550e794c06342867f0ed21dbc1dc836f083916761b285b102ca4d4408145998b3a196c2cc52ff885216d42c952fd81760f3c0f852fb8d0a002433f83270ed60ef411a52f7885210ac2ad853ea5e7109c214865d0cb6129a977c427085618444028506a5cb0da4182824105214b8631f8204a5bf008c0af4ad589e22b5296dc5bb0b6611c296bc6090bcd4b4629884cca59f10a422e92451d4a182c0f44dd58e9e375495f52cb8d5e00cc6de92dd0b6a12c2964c6ad25114b1e29b84cca58b21940214343805e0d0c12852c38ad2) (q (ReplayFast.packedGroup 6 0xc046e747f992de26ac3d647ab8422084c5e9862b1032375c4e345cd9066084c10b8aff01fe084410387750b9a1ac43d5899f13564a544b782f306022fcc616871f102a136a2e6c7751066084c10b8aff040e19cc20b92bf274630b21c0c39f10661fd4108821317a60f1410b8aff1ace03fc3378413040e19cc20b83810fde136c2e692bf0f8230b43ba8301102a27144e6931712de1ffc1ae85f917f219c63b08c268b9b03fc7d08213042e2bfc1088bd30b9a30b437686ef082a2fa43388e37007200dc60d86cd17c119c610b86730cd2085433887f90d9a128c65a80668ff3085c2068417042a01bc03482831ac519c601080231d2a075c75d45cd8426085c57f821527321b1c5f0858580de00dc71b43818fea19842028381105a1d4c3f843818fea08441098bd31ace03fc10a87850f1e1e346008159025e1fc475d40ff8cc210143e180ff105a0e043c7878d0b0a0e1410882150cd210343e1880d042e081c1098673082e31e45968d8b18222e646c08d35106618041d585a50c4a0d5c1e587af257e361c1808555121516163e18661080a20b43ba8669081a20341088207042a17242e686710f5220e441987f902fe4e844178c770b4a25044a585848ff320cc108821502b2085c1038213178e2bec5fd8c0f025e0d5c1e585a50b0a3acc4a789470ff2228c480890701f60592338c21104264e9a1c0c0ff0cd210343e1880d0422084c1c08671274f062c0c287cf17b119c63e18661080a20b43ba82170426305433893a102fe2bec2aa854918261c7460546718f5216c41b28669081a1f0c4068839106617342e482070ce14e9610b821116120c0463d4c158422084c63e817f182920e6108821310714e8610b8211161215542a48c7b0e3a31ca3d4c211042608545a3817f16c119c64af89a90f510e063e18661080a03fc41687750cd2103440682170422081c3398417042a19c495f93a7070231e45968d8b173236246c3883307560d942d8830127423a344b781dd029306dc0a44381842e084410383810706359c0be8c93192a2c549d28c90a74f085c1038213042a30446188c2f15fe2d44616838107064e9641983650b624e8e180896f274326ac3d446718f86198420280ff105a1dd4334840d101a1ac41c28670a73b30bc0be8c92a73705f43008c949acf0844109821516d205f45a84671842e08441038213042a31e45968d8b18222e646c488330c020d942d887ab134e26a44c593051b0e1c746bb86290a92257a07fc669081a1f0c40682170422081c1098673082e085426d8831272a4e4c63c8b2d1b1630445cc862b0c024e6c18082fd05e6361c65c8671257e1b2436587211b12359c6bb85b10072154c05e895710ba06dc07f539b84263044334840d0f8620346c586010756084463c862b07a608545cc8217165a20c41038673082e4e6c4b789cd135649ac3ba939d1b0e4afc35893a11b121b1c6b385530b5e242a9d0c21517324e7e2d887aca73b081c4b78991042a2e6410b8b2d0cde104c2aa930512161ac42d887c11b114e6e1088c790c560f4c10a8b99042e2cb4418866f0826081c1b0835706ca0d7465c8d351b12349c9cc8d870aaa4e6c3e087610eea1e446bf926b1b021684652539b8d621b3439e8d67131e16bc4af53998ce6105c36492bea72f040c42e88549aa304bc1ab8d5103e14e5610882130faa1f2441d53938422084c3e38839907231fa9c8c2170426103420b82cd003602aa9c7cecf1c7e136476d538d8e521fca9c5c92119c14e260928436a70f0c0c1664ce98c0a33a26b6c6091ad94ace9b692b2a70b082c107820915f201845e453838c5a165269fc42308ee34fa9c0c19b26ff18240e8537d9aaa20b20a9c15326f718e41004da3822a368c08b5379814e48529bbc30d02314dd603c8002a6e715cc2ba8674a6e313bc267536fa5e23c4c705536d88e2156c96e536b876a0ca29b4c8d50abe15ac39853678ea237729b2c7550fe54d8e267855924e14d863a988050fe14d7e00b8448a6bb18142864f5b891e3d6a9adc63f10594d6617182d70839344600d8d10a6af1da41b9877081a30b0c7aa83a9084e140c00d80ad01a202c29aac32126a70884268c4d106354d461bd829ca69f1a549194e8987aa08d47448e30a69b10cc25b8ce0a40301cc07780cd240202420f4c42703d14d2e00991eaa693343431784cea68f1a7c69b53458ea6201434887ed0e4a1a1a9a1c02d01c94d0617382a8a67f1a84246868d0da54cee00380aa9ca74cec039807b1ca54cee73f80771c713396672844aa66f0a9c10e53338d9a129a998c217042237fa997c52f1cf12a662098211080a085401881551532055a995d32b00e601e471f532b9c7201d47355329903a4bd2965c23f063a494e167883e9cd319a433986610cde39a403f80130962383423f83369eeb1aa4170872e9e0b1a9c2354e97804e4bc271dc413080a0d326fbc413080a0d2a6f1c15502b200c42c94dd388560d62587c211042a00bc08d834702a902e610b82110182031405c8b0e95fb085c1089252897f2bf425f8ae900e634cc7404dc19c4e11f47c24d9f8cde085c339821500ce01bc00b84a69a67085c10882e70a6e03a2655c21704222dde016853101c9281e013866f042e19cc10a84a7140e01ba57ec213042e2ddc00980a9054202ac2698dd315fa) (ReplayFast.packedGroup 6 0x7860908c7483bb26a43d641d9842e084c0c0817f15f6078460985550422077426d883103b2187c3d480ff040e103433488191396499440688390be6257c2d88c15138a4c5c4e58207042617cc3ff895f074a16ac5fa876118190786108821303ba136c0ec8217030205fc57d8a2d0c3e1ea407f8673082e085495f86b1194a20643f789c72546078460a93990d8e16145ee41e186ca4e7a0eec217042606040bf8afb145a03fc1088673082e077460992bf0e3e1c745f780e90176355474a41dd83b2084c0c0817f145a1ea407f866f0cc2104c1088405042a07740f08c15102a22145fd8159025e3aec40e86e483c3085c109817f15f62fbc05d8555060220dc51581890c3e1ea410385b103c2257c48388e5131e4cd4169873d25fa1ad40978edc83c3085c10881e10e4603a474041dd83b2060410b821302fe2bec2aa8837145a187c3d482070e4a1ca460580bd03c2077460a8815110a2fec607812f0b4a13820eec5b103b907861098a2d0be617bc60b87571819077610b821315f6155418088370cde081c339895f120e195c4c7893b1d1a1cf428f81030d621acc2288035095e301a0ecc217042606040bf8afb145a28ac0c487a901fe08441f783d303ba07641e783cb09b62fbc5fd871f102a304c60a85550b3a00dc4288bdd119a090411c8f27103a37da0c0c2110426060463c81e11b0e0e041e983cf09b61c7c685438184260604608821118f22a8c339841703c2361c95f8ca519c60eac300821517320e046c485b106ca193c10b8b2d01fe081c31484db0c5620644e589cd12be25bc2a482f31aee1c846854629842e2cb41088c79040e1c7c38e8d0b1aee0bcc3148549121516b631585ac934326843d64ca5881a19a41d1cd551019078610a818117320e046c485b106ca193c1098c11042e2cb41088c79040e0c042aa81e1037205220f0caa3042a2e6410b8b2d042231e410983d303ba07641e783cb09b616746858d350b9a00d401b92e5197105260a48555060206ee0dd890a82930c040f081df07fa01540a443818c9e060455182151732084c10b8b2d042231e407f83a307020d841ab835d197234d46939399102a361c26d85550c5608545cc82131822084463c82070ec21d7c6bf8ce30bf616ac91c464f83022a8c10880ff042619cc20b88371062381c6c384db257e1c5c58043818302324c1d1838101fe193a649caa3042231e410983d30796136c40a8d348747084c0c08c11042231e41d183ab1a4e1d7c671464f842a2e641098c11042231e410392b9262e193c618c1211afd30be02a882e8c9f1d7467186010ffd0e0610b8b2d05fa0c0465c93991b0d060607f82170422081c6b3838102fa0e7458a81810c9e19242d585af0b6232346428c930c4a233c4a7896f05fa0c0462388a31921253e108835d0ec23182467c211137e1d7446748858cde198420984050f1a1b92312c21114b6084c1e083c718d2205426d418184220e040be8217162a296c1ce8d6701fe081c1098181188e00dc17e83610c4a136c4a78c91106e15544cf83c118d2205464986b5036e04146eb8884933f0d8417e803707fa01543fc494f842e084458a82070e3a1c7c64580e918ae152442483c31bf64e5a312cd6706c2085c108817d162a0bf401b839d040e20c41e3896f07fa06dc4e68055020a191440c418184220e040be8217162a296c6b380ff040e084c312818107da0d5c1b2835d18d2324c63093991922155440a84db12821dd43c88c8f0c46205c4e5895f0ebe4e6a4a0c21102fa085c58a839d0cde104c3af87c12736325435887ff1376262c98248158cde198420984050f1e1b969be87c083030e040be821114b6060407f821312820f0c1e083c718ae31a426d82410e3e324440a8c950e5237dc40e8fa10dca1bb4938884b1efd20562068669101a173440a4941870205f4312821704222c5407f820704261034334894105e60c0462b8c9111461c8438f8c851916136c93285530c4e203440c939b194925061c0817d0422253c6308d67040e18941ce896f137e25043b381211919253e1c0811f1acd25061c0839d02fa03fc108939b119f1ffc64a48a38ce6105c36592be905f00e42a987f9836e0412312c211106e20d4648939919250e066b38213070230c431287ab8ebe1d745fc8123184d1896334840d04260e04618880d04222f4c1e28d670ce6105c61787ab257e30b43fc837d0426085c57f8555060216c41b2883504222f4c103896f12020ff44d588cf00aa1eb435986b518362f84312882f017602f45f98729184920be108821317a629141038d5105a2300440a8bf28c4b084c10b8aff04222f4c33786730c5218940ef8c251852040c22e8035095d205620984170e4a09044cb828a8ff3084c1c08c310cd21034932880c8f57084c334840d101a1d4c52287f30b9b1984202835926f90e06108821317a60f1410b8aff1ace1fd41cf8381185e0d942d885cd0fde1eac35887f905e60c045f9871f18591fe62d883651066081c3fc47ab86ca20cc109821715fe081c3398417257e30b4180855512de499c4df80ff0ffa084c20b8673257e30b43598c1b137e084407f86ed082a1ffc33782130ce619a42fc8c270872141c46b84a68b9b20cc109821715fe08445e980ff0cc2081c3398417080a173441684db0c561eac35892bf185a))) (q (ReplayFast.packedGroup 6 0x13920dec20702920e7495c81b910aa262c42e821704221b5c0be8b1501fe1b8c10981010112022c20784150e0a138452841b9842e084436b814902fa2c541ce80ff0dc6084c2a78555082a2944382840f011235120a4c6d701fe104c10b8211040e084c2028215154631e45cc8b2d03722f744e5882f106a16c434893611786136c1e9862b0292361c0de8d770e421c64685936705e602ec42a8d5111c6204c1698237069506f610386d7042231e410b8b2d042a2e644e5882f106a16c45ee81b9042603fc3488aa326c22f0c26d83d30292361c31586e30a9202f40de82f919de1c0c41d860112be26f440141bd90aa242c42e81bd02012fbe300880293971b5c6498bdd0372085c59682151732084463c8aa301fe1b8c10382130d224d845e184db1062272c6c38301029225bc32485ab137e35fc401875d1b15272e07f86911546272a5eec21517320d941ae882f1a4e1d8461841b983721b5a5e8c8030a9e30125e4c213042e2bfc60886d701fe0be41808be90e0629425e1c661080a25b6946882c92af1c049c949338aaa25b461e49098a9e022c484893309c5147e36b851f0f5203fc9b086e30422084c516895709b62f0c3ae875f181a048c5fa4bc38422084c5e383d30c3e20e49c985f317861fea28fc0ff26c21b5c3718211042606140c58a2112ae136c3ea861d078e147c5ec839f0ffa2f0e0f789b28a3f084410a821316761d743af851e94a308441098c2d02fa32424e5d28d12e319bc20987c10e8203fa4abc661080a20b43c59366905f1b5c4178d8890771b5c1088213107524ee15e8298905f0844109939c90271b5c10882131a6a318c0bf8bfa8fff129c03447f98d5a1a1a3b2c81d26c91cf634e8d368dcb144c6c746d78422084c0d7818c8d8f10a49b346bfa6ce03fa314c7410d3a1cb22d7c6a526cd161629b927089c30c0439d43d1860215544b843a789ee133a1d2cec50cde19cc661838189520cda17dc68b0f5e1b3a0ecc68b0f5e1b4207fc211042606bc07f818d8826103420b84051be5060e7678edb042e084c269938f09aa02bc61193911d8906060c087cf0f92325a0c0c81318f103fe1088213081a19a407f81810306062c0c28381031a136c93283c7101a20645ec89c50be60e7c68a418d8702084c0c081830316085c108818515f207645ea8555106e28840c68207074e0f4417d9305131e0e944af42fb8302060c0c58185074e0e04109821704222be40ec8bd50aaa20dc0c680ff040e103433482fb103a20345ec85f3073e48e217dc6b107a2084c1088a210cde19842098405105a1f045eb86b31792138417d83a58be617bc5ec8757179d0bee1e883a70426085c1088af90aaa0c0441b8a21042a2cec50f820712ae21744c581050e7647f443982fb17b20e943ab851f9786048c5e742fb85f61bb404b44e18cde19cc01a8cb709610f46109821704222be450f866f08261a7435386a90d4a1c9439187c1178203a45e68bd7017e3a3c73c8e871ce21acc35a877b10890e9e10982111442085459d85a50b622f444428bd68703084c0c08183030a062c108861b179a187426d8a210e460e041cf839917b22f0c1d2c76519890e060c181810316061410882130c3a136c30d8bcd0e522f041e182151676288430c8bd1110a2f5c1b2821715f207645ea85550602287c0c680ff040e499c3598bc908ba13847b491e708a907660c08183030a062c108821303b2187430d84db0e3a2f320ecc1810306062c0c2838103b208441098a210ce6105c95f8ca517b20e7c2f9883301fe081c91c4381842208541098b3b0b5e16c45e483a517ad07660c182110302062c0c28213144219cc20b92bf194a2f641cf8833042e2be410a8b3b01fe081c32285490aa62f345e4871d0e420e9426d8bc117ae0f1c17983651b9d060e0c080ff042e08441038213081a19cc33484170f5207645298bc71612147c1c08c1506ca060c32285550a92154c63d8c7318de1c7439086bf09b6314c41c83d105e60eac6e7418383021ea41c08c150b62081c108821303b22f1c2fa851f0306136c30e895f137a272c07f840d0cd2499440c880d07d61ffc41c41838a3e06043d48381182a16c4108821303b22f1c2fa82070b0a257c4d483650ce6105c0c192bf0d621eb20c1c21103b218a4639851f03021ea41c08c150b62084c5e385f5040e161432b8e8d120e24ec4af898f0306085c5848a510cde19cc63d93a5074e1cec41785cd18de00d425784510a32193e36e88528c53147c0c087a9070230542d88211042607645e385f5040e161432b8e8d12be263c0c182171612294433784130ce6105c38e872918f64e941d3873d105e1ad46378c410b9a00d4257829110a23a8c47786d68b9b3a343fc4585830208440ec861b18e61ca414f44e1903a19bc3308592874f1ac40ec821103021ea41c08c150b620d941098bc70bea294c07f8ca510720eac4d043818a3e08440ec8a530302084c1d384e10702186430e8c77110a136a28fc21103b2294c1098673082e20dc4188c7b09b6173495f44e1842207641098bc703021ea42d583cb98ea1d8408f8c5a874b19cc20b83a4874f084410b8b090ce6105c2aa855318f631bc1d2c6c7257d0e060c08211042607645e385f5040e257c4de81810422084c0ec8bc70bea1ea407f821104262f1c1d38c7f0eba) (q (ReplayFast.packedGroup 6 0x3d441786c9251a1f0207ac0ff01fa015436b82131822085c57f830114a203d417e8be105e62fcc1fb821117a608545a884050b6204040b2812d025e2434600410181fa01545e4883b0426085c57f82f917d203fc36b8c11060229443828c210bfa0fcc371889b262e060440040f783ae077c99c816481eb084c10b8aff05fa2f841798bf305f22fa410a8b510826105c01a803901ee03d460d86cb05260a4416482ed1c71015610980fd18221b5c1be821104261b5c07e810100aa2f4c10b8aff01762fcc05e8c250e52136c41881d718220f1410a8b51040e04140a4882f03720a9444e81650b561d7461341498b620d944794105830e084c07e821117a6085c57f805501762fcc36b81df020230441e2821516a2291407f8413040e105c01a803700722f8460d8105105e20d41b28901252a052440c84db0fb61c941218f2f0525061e10980fd04222f4c36b8c11030e290c52281bb01fd015610980fd18221b5c1088bd3030e290c52280ff00aa06ee3e186911786136c3e9885280ab084c07e8c110dae08445e98187042a2d4410b8aff1486015401a803717c2214446081bb07360e645f4821d17f230dc11182471cdd06ee10a821301fa2d44080821715fe015401b8be10072306c082882f06ca20d4608821117a600d41e28a4501fe19bc20982070ce6105c1fe8901116a4a540a481bb0fb6090c257829105261abc79741bb842603f4608821117a60f1410a8b510dae104c103840509b64d9431581f11aa204b40dd4149842603f4608821117a60f1452286d701fe1a445e184db0c562062082c215042603f43d58b5080ab0404082821301fa30441088bd3078a085c57f80ff040e040c02a814903b620bc0dc875f26c22fe4703839907f9076e109821701fa2bfc082821117a608545a88413080a1674096812f03770d3460041498426085c07e8aff020a040c440929500aa30441088bd3078a08545a886d70eea0524417859d025e04c40ed8c011852205c3cb84da8293040410980fd182208445e983c5040e06e40dd83fd073205220ddc21301fa304452286d701fe084441b88311c0e294426d87db0dfa1e2c34341b9842a084c07e8b5106ba05263af8bf88203041410980fd18221b5c1088bd3030e085c57f883b029217f42fc8415184e060408087ef03720ac40dd8102856308541098b51042e2bfc5218039183635f40dec4391e8d06ee0c0821301fa304441d839f01fe1b8c44193170ff906e607e821304222f4c10b8aff017a309405d8bf30dae040426d8181020a304407f86e30e4216b476c8a508203084c10880fd17a6085c57f8101184a06e405d872917e506e607e82130202309441d81490bf2309c10886d70bfa10543208c11073e20cc0828bd3078a08545a8821715fe29141038d5118022054417836510aa0ff442e88b5020607c401a80390262306c614845d1871040610980fd107605242fc8c2704221b5c2fe84150c8230441cf8833020a2f4c1e2821516a2085c57f8a45040e02f46a88c01102a20bc1b2885510ba24f40818101006a00e403f8c1b186630e425984510a35052641d814903031f0c33084050422084c36b883b01fa30443e484db105a1a9452286be8293084c07e8c11073e20cc082821117a60f1410a8b51148a1b5c07f86e3040e20044de89bf12de0d5c1b2835d180220bc5fc881509b618ac4af85ab0ce1041610980fd182208445e983c5042a2d4410b8aff148a1b5c07f86e30cde081c329864b0a9e15542a4841514a23094382870110762fac0828801137e25bc1b0835706ca2f84600882f0d921c643c441058dae084410987c90e3a136a07ec6d701fe1b8c10b82110292359c0be8b1514b206040dd81b907da0e0c1e18625105e16c4082883b273621f44dc89bb137e227442e81bd0b9a05940db854900e203f20dec6d7029205f41088217162a359c0c081bb037203fc3718383020a4e6c41d887d137a30bc64289bb13160f0c62b83c118d200d401b8c4725ca1ac43658c3d14a1041636b81491ace05f40c081bb0372189441785b10422084c1e384db0786315c1e08c69042e2c541ce80ff0dc6081c38f8a510aaa0414207870b190e022c2ff81bd131e015449b895f0202138c28b8729191506f610b8211162a155427041058aaa022415688dd253a01544c381050e7e00d401b86b125ca311a0ddc21704221b5c0a4817d162a03fc10988371066294464a87010e06321c057808b1bf1060610b82110dae05240be8b1505e60c0462b8a510e3e085c10886d7029205f458a830114a203fc10982f9081e1c14643808b0e0620ec3f78181075239920dcc2110dae05240be8a5b073a359c1038213037219242d285ab0b62323c646882f110a253c26d896f119e1d749ca41b984221b5c0a4817d14b6359c07f86e3042606e41ab836506ba31a44178c61102a136c3af883b27364e5443e89bd13664a540dd8623191e1e444b8894114a106ee10b82110dae05240be8b15040e257c2aa881714a21dd44b841b9842e084436b814902fa2c541ce8d67040e21544b792b907fa236c49a898b137e30bc0dc899f037a06ec36b814902fa084410b8b15073a03fc37186410e762944158883b1002060438e871f1092322a158c21704221b5c0a4817d162a0e746b380ff0dc6084c3818701081e321c04482b1264a) (ReplayFast.packedGroup 6 0x13bc9a4451b8026369a124c2dd0491145e9bb8d6889cb3a14751415d8d1a0572270c2d51c010cb6009832c89b7108c5d642fb8d3e0bea0ecc69f03b10a3e0158cf4851b0a3c208828c898f0af49a7441586d634e2207cea91f490ff634f8bb887ef01f426343f38eaa49ba1f7c7551b290fb61708f1687d71a9c6d04175842a05d21e8c3dd12190406017810081ff1a5407f415387be054a1e5c3bb26f10f163578f9287871a8498643c18d2a4c6a1cfc3e726b50e761f392e081e71abc0794383884e49b21b2c56b19f10d863498c4e86bb0de4362435787b649ea180c61119f90bf634d8ea485f300bc6bc40a38c1e028a169c615115d0ac623b82a58ef61af2111c4d30999078600880690236077e1ba817283b7157c08a41bd877a183440641bb88521abc34341b98e821b420c5c699064e08ba0c4c55b030f1a5c2254181880610441a441658bda19642f5414985b60942082c57f08b10406356834704a103fe00c82c9046103f62af8117022a004c00880b1004e228207dc67b09ce112c07bc55b099903d66eb898880ab103433487dd101900de108821301fe1b8c36b8055006e06140c580fb09b603f407a86410c8a186c5e680f717b20e7c40089bb1316084c10b821115f21c742708bd481ef084410986d701f6136c02a80370316061407f80fd01ea186c5e68723144203dc3ed86870e0e0a7207ec211042606140c58a210f8603de3488bc281eb084410986d701f6136c07a8055006e061410a818b167616c410b8af9106a03fc371820701fa0fac1e18bc1020203dc5ec8801137a257c2aa871f17a903de07f80f5106a1b5c02a8037030a062c108821504262cec2d880fd07d603ec26d83c31782040407b88df07de085c57c86e3040e06045e58149020a103a0a4c08d055904061088213144217cc2f78bd9179e1c943ab40fd8422084c36b80f500aa00dc0c2821503162cec2d8821715f220d407f86e301fa2644080840f07360be407b864b0be617c45ec8bcb0e021cec5ea40f7937e1b8c10882070426195c40080f717b10406109821704222be410381010cae153c2aa8bcb0e0a2f52080c2110426052207ec0f50dae015401b818504220854109818b16760d9410b8af9106a03fc1038101081e03f40a4c5f30be22f643858bca81fb1b5c109821100aa00dc0c5820701ea20d40c2821715f2085459d83650202103c2d880ff0dc603f45ec81058e060f445ea410187360be44b740fd81ea1b5c02a8037030a084410a821303162cec1b285b1042e2be441a80ff0dc6081c1cf880112de26f418082f912be2f54207854f0e0a2f2a07dc0f50dae015401b818504220854109818b16760d942d8821715f220d407f86e3040e1f5430e83c701f62f642f9839f100226f44df895f12de153c2aa82f917962f54382840e81f700dc1e380550c3a1f5407a86d7030a084410a821303162cec1b2821715f220d407f820701f617c45e587010e162f5420783010736373a07dc0ff0dae015401b8185031603dc1e3861d0faa03d4108821504262cec2d88835040e34ba07bc213042e084457c854f0aaa2f2c3808bd4806f03d441a80550dae03fc37182170422081c10987a90b621a449b080f702fe17d45848a531786136c30e80370072154c08280fd12be0fcc17c89bd1006103c3818838806f015410882130dae03fc348936101ee05fc5298bc309b6187410b8b090bea03d43d485b1106a1b8c10380371212173c7c8403780aa1b5c07b817f042231bc10980ff0d224d845298bc309b618742fa80f50f520d942d888350dc619bc3398c71006e03ec21680fd0e0220e44b086b1023e129c62d86a702421a1c3ad8c7481fb084410b8b09040e31ec9d28555020103ee10882130dae03fc348936100aa03dc0bf8a531786136c10b8b090f52104c2068417080a048463a84391e8e173c9c98f330e160e9c20780891c9500de1088c7118de085c58485b1106a19bc3398035006e310407e84b10872078207bc0ff26c21b5c02a87a9042e08441098afb14562f1c0c480f70072301c07d85f10bde17246048d7d037a303207dc0550dae08441098bc7042e2bec3d480f7031228ac4288039006e03fc3489361145a2f0c26d83d30c3e03d41b285b1106a1b8c10380fb029226a44d5895f12de153c2aa8c0918261c143808bea829325d41b285b1106a081c3d683d10d7503ee109821715f61b5c02a87a901ee08445e380ff0c3e03d42d888350dc6081c18082f901f6304c5f2895f0e0626f441c893f02c903de10882130dae03fc3489361145a2f0c26d8055178e187c10b8afb01ea1ea41b285b1106a1b8c10381870372304c07b83f305f22f94382870318122f4441c40f78426081c3d4821715f608445e3861f0372304c1e980f70a9e05244ab8c0883730c042aa80f6830f084c36b80ff00aa17cc2f8883918120606385829c82cb084c02a86d702fe28ac0c48851020723bc18d40f781ee195c74681028293085c1098afb0dc6081c325854f18121c143808beb107225bc4df880081fb084410b8b09040e1ac436580fc820b00e42a981018b9a195a07ec93318f503d602a86d701ea05fc108818518fa08545b08121079503d602a86d70a3e08441098c1503162f5a02ac6d701fe19bc2098217042603f45228c1115fe015417c82fd06022fa45f08a510dfe)))) (q (q (ReplayFast.packedGroup 6 0x31e460788b10a2649c42668f750352134c14e82a1107a439486090e718fa43aa41ec6910d161a6441e8c7b228920f63458699084631ec8a1883d229131f636d8a5298f722146788917066236748b74c0f8d221a648c7912d181e462a458c6910d161a644589145238611dc442938a98f3178463d927091631a2c34c842318f2450c458914898f719f45e9c5e117a531e6442842312422cdc67086db08ee471a63bc7a70d7931d61ab881d072d31ce45d88bf23b248148f19253063531c60058be098df108c7b04c6d8cf6318e29b892905ce49c43f3873298c31b6c4294c5f90a2315a62dc259043d03f6765853701f9316634586912321315e12c88c1119a314e10e87fd23c5313e11f82cf05512276190867b00162272623c8ef11824d5207ec62501f9310693a8396984f096461349898cf6002c4c482e1187b09441b4824c982f002c29b8c1724e130e61888bf8986f041c0334c3588464dd2618c107015130be40e872c985b094c7204c27866208f2612c28700d9308619f825097a70aa41ca938c87df162c1f744eb8cf6493a0b4cbd309d605a25f0cde50cf60b7c1bf828f1d22091a275c4eb17c1306e46188f126a52f8629b8be0982f24a41738c159b2203aa5fcc24d04a20da41494bd3a58e05a60b4909497a301a4033847504a626b2529c67923ba4cb448a895d241a2fac219419f94a61be20b4c697211605a45fc819e93270cd44c9419f800e133c2668bd10abe045c5f1840b033e2f4a608c91124e2478432f41698d2e422c0b48bf989a641e46088bf91b39304e338867898231a2c8534c0f8db62cb64b58b2d26592fe648b888591862212596d20d240a4d5241ecb2d1b3905a634b8169211511561c286db241105a62668bd10abe085c267869120f220f40b48691099a133c5e882170abe20f4331800717f21a2c34884cd0a26133c3178454916311dc45844558846429c1908cf108ee3364110832b0ce222ec45f85e123c2481408e8455063615e41bd8eb502b120f63178423000e2ce433a80b10baa0a84338883c97f30a84058819f12c20a720b4c663000e05a42df816d0b8a04742f0819f01624dac3b683bd10192f460038bf9015a02ac1dd8bd08deb257437a4c0d8642326a605c00b099206940724bf9800e133c0cf80aa9077214441d4bd997f22f62604c6dd166d301e2dc817097b32f6432c865d0cb635c45fd843b094e1a242834bfb820e002c0038bfa980311e46704bf997f218f410083d901c20a7a5fdc32d03bf077c0354bf98016041c62e4bf5979e019a599cb3312252fce12c825f1f9d2f660058bd897d731b437c4be98d221a2c33d881d249a4ca25f2c25f1edd2f86348868b0cf60b9c2fe92bf0e5d2f76173829a97b3041c9018bd581ca0f8c10042238a26088c2fa475f88ee09643af87fd18692f4696a80a717a12f4e96a809f17a318242674bcf82de05cc2e1806a979b16cc2bb4bc98cb2198c2ca4bc7815202b430992d4978718d49384bc18a0a19d25dcc4f50cea14842664bb58dba4c0a5d6c4d51c092e661ee829e972f49c4266862d0c0a179a5c5c52d09e92e1e0548d1701612c5610982170151263e1db83b5131e2c52596c6db26052c5620583b7076a045c0544b0990d6230257fc27704952bee1da8f8094b3088437d8a5392ba22f2528c4211e891f163e28ce0945b0c6466588e9054247646cd829a93974c4421b49bf972e02c24d5c8531242245c9a649a99242245c9a68b36933f11e42fa485d8dba21724c8c2dd04a1263e058856501512626005867b1f0e0b842fe8251053e261e1ea841c89eb13ac27a497187aa0f5c751496187624b524afc81d0fd5255e012824e929f09d412749419a4a31640988b86927b18cc0ff49339266317c0978b8a926b0dac0b94933826a04cc5af490d87c60812484c307022d23ce195824a8597087c64c88be858b0b2c162841c91bf11e470648cf85c2139245ac141002122be40e879c913b2304477889b843e094c7248318910b23c49aa488384f201b2440c52f24e24dbc266487d8842217603e885290ab3b4426748498baa133a41dc8c1043d20e6301860b099d20de1d48f55106b0dec644482f80fa000a361c67b092a1b0c33a86310e55205643689769027148c27584cc8563096423b84351222256c158480985360b3c11d48038cfe004c916480184ae356411d87fd85422ed23eec3f30c924a641f747db804e126423847ab8b221ea601884708f17494410f475f88ee478c64e84348eb70cc464d473b8a9e2cda392c7250dbe1b6c8504725a14a1b7485a4723a1361b6c84b46fd966e0cc436bc8570d8b481c35fd253047d19c685686db2151195e906920526a503f62fe84f707523b2c7aa83a7058603f41eb81a9072e1c841d987128ca70cac1f9462587523b2c7aa82c30e424c8207ec4f707523d541d382c30c4a03f41eb81a1072d192e1508cf08c930afc77c44f589ea19d2322c5e7006d190678992708c4b102c1d783b101fb19fc26784cd01fa02ba30ec5b908d5186e26984ce8c03134c23a85f48bfb0ad416c829a86a701ec1a945f5884235f22f9c07b1a0d17c636e8d3c8bdb006c73445eb8d323a222e6c69b259d172621392468b630f5c8f445ad884e49122d5c4891d5d169603d8d228b3b00dc40441b98d3a06e20c4c5590311153e21180028a3f) (q (ReplayFast.packedGroup 6 0x15e409d816100da1a2c7f74f3398f61b9a63fc89d010e002c00383311e3e0c84678831905420a9c47491d9184e365463f8b1511013c7e3458c7b234937ee48a892d136f26dc2194d518d22469a694c69123663abc854489d9e3e227421086911bf645c244ec6911e3e22746a88321084234a244ec42100f6214444e4f1f9e3e021c005916722be3c9e78a88809e3f1a2c10c8f1f0d2239267248e069e3f086478bc0871ea21a444c44f018c0e1792455c8ab063907860f0806a9dc716347804edd8bc2133a629c25918a51ff63fe821c9db301d48044ed185420b3c8ed4ebb919a08f275ad25300e13abe33d800b1cd13aa608380aa9c3701e462f4c3980f217d2176c53b05da386c7528c3901cd3a9629d82ed1c36039c031846e832b22a40ca4e95801624a4173853b034603aa748c67b1d1b002c744c07b1c0920d641a829a971749c45c584ce9d0b161c24bc49708e139a62988cab24853996005852f1102133433486730426085c61185109a8749c471b84cc8a33350c28c4e4b88423232724c67b0016262429784171baa3dd266cc00b0a7624a44b382e701d60f649bd46c586621b123ffc98919b219cc3ff4e37899236f478983c49c5b0a9c6684e29a406038c14f863d07b20802703cf6d1312459a6ebc3311b3721446834c71a1ea046c8604c59861e38a2043c697010d193e1c8829e810f1a64043864f225926ae34c8d66810f366c08d8c470d2e375c3278c591c0e31bc3488dd70c9e021c8c1908d00fa31c44d591569b37375c6cd864f0d2e1a448674d298dba19ec0058b371936230c6944df985420dec6544dd78d2e375a6bfd2051afd375e32783211b36021c2118c47110a2cdc36e8dd71bf2432c12c811b1926440c45f8c6f240a35fc8444e078d22441a62cc69718b1366e6cd864f1915380628980ea9bf71b745964d9b9b36193c0438dd718f637e634b86e30432193c0438f33131245426fbc93d24fe0e743f94989931233626ebc68b0d2e46026e7c699227130466bc811b182136e634891b29353444408d90da8c9f193c4d481689b4f0b9c7aa49ab8846317a4d4cda708ee26ac21188851351369e32786e693571a44327808723651b9e348868b2385194e21180031355193e32986e700fa193a6d0c4231c591b9e34c868b0dcd34a66948c928dcf36843298087227211dc04384230cf6002c1908885190a245c4bb8b3718de367437586e719e2088435d832b117e094c12c824f240a35fc83f4da1810e46c26c4c65f2405194e34c86529b0301dc64346538ca6021c2118d811b1244e26c0cc890ca7194c6c08d8b010e44426c0c0871b363602329cda11b1611dc08d80870846436c623888524aa245459b8459020a367436d86eb0af246d48db865319e136860438d951b371b742118b2c9b2b1a2c8d84d8b8846362636e84d51c59361e48a8d9c9b031a2c889464f8846193a6bfc229125135f617380e69acf1a4434b91309a4f0dec4944bd597aa039a64cc1d719311e2e03c902082d31a643489144810f1e2c644883d02d2359c0438c11023635e403a8c7d8a9e31f2608c6992181021e3c58087107b1a6434b912c810f1e2c64481691ace108c63e800300ea01cc6bc80870f1605a46b386990d22349c83c914518e2137441e408788ee0a84043829d1b3a06a46084d798d3243d26b3c699205121e643c80969a73439c08d911699171a4434b918a8f17322c6b38d390642322c3c5811b0d2e1a44882911718fa0a9c987478b9a720c843c58697219a306c63e4d7788ee35a626e85f49a73322c3c58d39023634bc6b3c0751ac70c842118d349a731a2c8724c8b82d21e2c63f8d392036046c645902098f331e462b4d51a2e231c48544d458c7a080269ec5131b7131ee6138259118b23149068c928f1731ec211878b10a234f23c5c1691a7234dc03a80730d2e4414845878b18e2454a69ec16918f634dc10c88cd184e1a5c3488cd922a534e634b903c9a6f1a2c34b91889a5f1a2c88a4c7f8d16416263dcc7f18f634ba69ac851190931ee348868b0846470c19084dd054e31ec8f88c7100e6429a645cc791916315c8058c71206934be63f868b02d241625f5c2a717d5349e34886990cfa09141ca82a90bc24e1c1de87f09a4b01d40014d238396345e1d88f1e844f19ec00582269a2b0db41a44cd98cf6002c66c445792520b9c29b84569a170cc4683c8cd11de4b2a111c223166133f618792be844f0b8414d8227049933e6907831a99eb13746ce4cef80ea2142671c0730be933661708f8705360934662c30b059905a634b81689987486418c4cb9a492032a455c195115623ba63cc47724aa245463c4cb58afe0cd46d44ca58192232411f4c998afe04f236bc6d7166d325e2f09270992b0cc46cc4c938642087a3c5c25902364334190878b184d3246771821e991b01e442948b18fea29620b4c69908a222c40b44c8788ee17d23ffc5fd0d161a6433d800b000e26241708215042e19bc3ff8bf8916322c46438c8d1911322e23b8c8a991b1a64896869908ee43d4645c079186a17d4490805989a601646704c898d161a648a14c879162321c1908c8518de4412643c68b18fe0c846428c6f2229321646088ef26a531fe4428c7d88ee248448b8c7999c2243c6ce4c0f866228b61908a2c9163204c348868b0bfa4afc34c84230236) (ReplayFast.packedGroup 6 0x36543b5860d0aed1e564c783288eb7002c0038c368d8b228c096811d09ca0c84371813f001e002c00384210d8a3db43ca814f22ce31ec1988f1f19e20c6415082a711ce091414d829d209e48348db82e505b20dec0ce838919261b6c9128b87083a094c8da84990f6e1b52362c4e50642228c09686e3027e108436e87950eb61b123cac7950375228e35388d286bf1abc007800b06be26248344795801616a417088cf1c761e543c9824d0e5a228c2385069801614bc96e81518016054471d501780f2075c799884ca00b1f543c14e3b8016233c71d85a89f7312543dd86ce91eb04fc00786ab11e9065603c81d7032a2132458c31f1161238e4e488e305a1366e03c8d9a9e67225409e4ed5a1ba046c8894e959bd23a52746c34d19fe1e4c3434e8980f601dc80248618ea236520f8d26b03e221844e64d958f5e1dba320ccab0a621904968435f8a5e220496e8687172e1984337835e9a17003c1ac4c85857608d24d4c8570d7d13963538e0709ca3214469c9a90dba1354746814f11a5115622a91b689cb13946ca8d0b1c0f002c2978f8108de18042664d0b827e002c0038d0b1daa3c7c36e812d001604740bc8e070d89342e09f84211d121b747b6921f029e342c827876321393a2609f8e889e3f002c8d886dd09aa381403d814f214d3c5e3b781bd0ed53be63b7876b100e15da76ad1b11eda37448b34d958016365489c86dd09aa381474fc07b029e41e274ad1d51daa09b40f6824f04660c0c1ee931f08393a26003842119b1386e29d83c29c0f09bc78549b789aa01f44db4dd19ba209bc11992bb046135fe98f80489a533c4490f903299b348a46bf44e58dc610b42728e651b29139627286db0dba46dc653913889cb1a9c2724c7fa43e0aec58a48d3a0e6046c83646c5801643ec8b38e9509aa3a2484044e59a5231fc35886e3027e003c00586c509c237542d482e11eea1a1c67f84e5053e14e43c983e11da60e5441647739bca0b7c27246c5827e003c2108687029e1b148b3877321011b1609f84210ea21b120a7c14f19b11b1659b8857000e234c3628daf823644626bfc331193635bc11e46c5800e1b1446990e898ff34a40058421227243d426a811b265a19e48fc892d1b9a10cc7e3847508de11c428985f125f201dc83c902918fe0cb26a8c3331a0d34a66bf8d28931326246a84d7f8dc6002c21688811cca3bca6a8cef9199934a63538c85801e321436d86dd236e265c89c4ceb9c0e04044c48ccd0c7a3a7a0a8c1510b5132160bc811d001610849968b3723f22f640a793752139249e36e84d500fa249a469d22506660dec64d829f063e0b3c4698232982f11d47b54bd989aa01f42198ceb0be122f61508296913b0cc48fa42278a6e0b9c68780e6827f021c113889d027e1ffe86a811b221104fe09f889d010e3c7a09fc13f113a021c6a8413f827e305c21686e304320c8444e808708421ffc8af8e1b08aa425463691aa827f2f6460b8c8504322274043813f1e2e457a09fc087113a22f482384d50dba01f4005842104b2386c6499095118224544968dcd0866130c7f184750a26041c196813f01c9321644e80872335305e043889d0d3244d25ecc89d044e021c5ec868b21ad2f6644e8227010e34a45ec889d044e021c21684210dc61a6485e8c85010e386c60b906897b32274113808717b234a634890d897b3021c113889d085a1b8c34c8bd9190b1ffc8614bd9810e089c44e90d30d3242f40bc842104b2386c6499069118221dc48a91ef1b9a405c5ec8fb898230a841224989999a381c0708100913b227411389890d2234e24c4c89d044e32144d486dd13123042642c89d0016321408d8ed311013216113800b1d562202608c89d044e30420a7c00b029d2cb612c8c92913b1a4444e498988422cb244ec89d190a086421086e713120c8412c8e1b192635fc8544c8582d22276005889d00fa36ba4a7c33d129d227644e842102d20c846428f611a513be6883810094a7108426e82a714a5381e1a3859122061eaa0a7c53b05ce259c0a780ea913b381c371842d1cca2272757c2b91df1227644e8e071d5e1b8c7998079219d3c9e0058f26a2631a2c8b75107868e16443d5852d1d3e440e1278e9b02b1381e34c889d0dc6381a44ec699113a3e04867c42110a2311c6cac00b1de6220244ec89d00f2365484e8dcf064209646498d7f9afe22fa44ec42110a244e462b8d94844f1a641138087113a44d2724c3311a39089e44e8169113a1a6411384211c921b7437e50b59f1222048d950a186624c9a748c3b103952fae23f85f497830b3c1958ea2844f2fac1138bc1025a3a448408cd99d2a3362748c89d224e1a548b886dd09aa3a445e042279782089c44e90979de6233a724c00b1de6220489c4beb913a2fac34c912697d722745e0822719121ac40b486e31c912f06043915f010e2274113913489fb13f45e048bd89ae3c7c6a886dd23de21cc43b88bd122626045f58432a0131a4482d4fa58d2245c27d0c16302513e4e23f8f6e97cb11fc5f24f81801622047bfc52f097e49c27a2c4d50dba38124c4c69122e23e244c44daf8dba1354210867b1b5d3cce8408e8113113c7e34591a498ff16e45fd489d913a31ec44e8f3318fe13540438f1f06420cc433d800b000e0c6462388e7112e24549068433192611d4129825708e2))) (q (ReplayFast.packedGroup 6 0xedc45a81410416083c1048af900d60f2c1e8829a876f0dac32883fb07f2082c1078209006a008c026804706ba2c0c57c8b0b162e0f2c35c8231160a1eb44d382f104ce086c58383b7065122d6105820f041222d40088a21013e275a45ace0f0416082428580650aca14243098611144247ac46a93250e1d0196107820913ae0042030c36b041e08240308065009e275c45a4bcf86d6109c34b92b500c2019402788b5916a2f3a9c9c3bb083a0c2c1868066a7231abc74a538f876e074a9c6c04700214e2e106820b041e082459d805315f12d56106820b16a22d543e38b56930f0d9c4c3537d900a4d843f6863126f7180c2f252eb85d60d0a7c9cd9904ba4bac7c95379829e00424a0c6a10d0d24ce4998940a3af095c8eb821ea5330b9494c536ba31e173c8bf5365a1ea45242e79138a6b700bc0aa52b7803a4ada9aad16b22a213748195353a2ea43ec2e79166a69f1a9439753498062220247dc98b11f54ce661d85e6a66b0c3404e82cc9a8b1ccc39889018d3a4afa1ccc0e31a8a039a1adc39906b62402998c63d01ae07fa992c31502294c861ee830908392f8e055855f01a62f8a90bc689242d4c6e23e8b30a62f180c5e653118c0616cc3168674a61f01dc26b84c4a61b1efc2e2815b02ae0f7c1a5530386ce0db43b54f9d875a0ca25dad2b5089616cc7ce497f976a25fa6bacd7508654bf6278844aa5c30f2c0d54bd397a6325a967c6ab2521139634884e483db00940f642ed8d4e0bb2965c42310a120be212882ea577108c59851d58d22475295cc42b25113a560128e949f731a847dc4ea58d4e3a92441c025110517b635885ec97e31a2c5f8494f8046253a86cc68b21b13a1634890ce986f1a5461b4bb98d563a122d4c6a90b5106e634481b8865b0084196498d802e26323edc6a10fb51eae35587aa881f4cc42074b8b8026041c010806a90ab13dc42a4889977217745c5461d8b86187224ac495111147fe0ea81aaa1af07540d94bb99716175c5dc4e0f885600421c9c42923fd0dfe11a90d704610a3e1708e0e848f0dfc147824705d20f541c952a18e664a76950872ca5330b6420e4f019e021fb294ac3131ba906ee3a98691037534b66968cfea4ff0b3c44e527b900a1faa6f2c52f1c15308615d8f3a85d31ab401582df1bca3084174526f8d4e4b32936c6a71cd1499e12c8eeca4cb20143b452518a5e4bc263fc01918fd49362dd876c97c300ac5f05247921e10ca6e8c68f1ba11dce019877292af1a8c13c895684db00ac351826ca48b0b3c2898c3e85d30a3c16f82e91c99490e0eb8a5aa45b10ac946522388520d62734c02d1cd12fc63a88bf0a43f201438a5219801e0aba90bc7410d9d483e35192cc80b3495402c4989800e26228eac80505861c524b2c2bd100a1c3a272c75309c91f8e0078d5484ef49c43f1872a84471084111426d9bca0b7c123828f05360e4413b8e4484930a844b241eda3aa37a413681ed0566092247bc8f7070d482623b825911c135ce1988d72a40f16cc3d042e9868a0ba41284249849210728f4c6db08421b5a8c8c00f251934962108d249ba31a8c6e850d98ea21ebc3b447f98ea21fe285ac2e712523d346208628a12f0f541cb4f27880a0e5a774c63101671d0405946078c0e179a74fc8050e1939968ec920d18a534e61608c1b87120a724dfc2531dd126261d384f7059226fc1e048f58622045a3acc9890c960cc447a815108421a9c0a78d0710a23e0469c87591cca306c41a4e659d3e44e269cd0b500f642a24c4c6a71a720c8447a864b08422624516c3331459366e1508835906a0a7269ac7410da526264c4919100fa34d269cc64b027e054447a90d9066610b4210800f029e1a1c69c8d9b1cca1d626cdcc711b3641e269cc3331a72366c8544c1b85420b0c678833521561d8c82e464b8d4e425c190813f0842003c60d864b1e4e459c9669175220f1b7c59b464b801616a4170832b0c960a6a84bc13f02a2441c84b813f02a2441c0a888cf1dc63e22272c80509c9479e2b6921ca16b002c85a519180163e3444091b4a2af219c7b75113884233ba883cf1522e230dc8935103875240a286cd1471f1a30dc8e450d7863e094c90b4df184b21ff235fc6bf24211ff63fe921106f60a7414f82a1059e08749288df08ffb23a447391d9241a1ff46f849a9a44a26a459b44e58ee21dac41c84e4a1a70b0c27b8710a19f003c96650c38ea64a1a85ec8050ee1399600588810a5e3994202840d0cc219bc96e9271057a165c14e811b0fd20e5a834c16302753c7e3ef87148eb304fc216800f000e30dc15e86870cd219cc11a8b150a121d6438a48a38ea2228a771c2bd1e752f161618bc49c7744e436f91489c0f01f403c909c9b5f181c3864d958d564d9a675c6ab1dc531de18f8c770edd30de00382bd24452f662028669081a19161cb8644936f1aac005811b19d5263e15e82348d8b13cc2eb84ce89cb16f42bb419f833e087222ac8571186314a1afc6dd08a905463538e0702a20d7c27283210d8a1084005814f1836245c5ec91b522ce42741998d9a88ab245c49789b686bf1b140bc811d09ca0c8409f8421001e002c2c88927251211520a8c6c502f204fc1af86c5001605e408e8ceb0016054446789271ed91b163538e070d8926266d790e88d8b1a9c36248d386620cd48b948a38f5e) (q (ReplayFast.packedGroup 6 0x2bb40bc819915ee2b9c3ea8777070e03d440b404d80960f7c0238207009a0ea414f829d06060b0420e836d06ce0da404c806081eb23f44e6409983a6183c30a876c80c30c0c1ef820d0416083c56e80d511aa221c32e80f500460812026c04b008e0834105820f00c20b0c04c804d15b902660cc8d22809b012c1ef8061056e081c160841d06d20db414a804707f60fc4323820d041627e45a08b53167a01340a98173016a008406b80990022053410083970c7e1f0c5ab88e310310266105820d169a2d3c32a865107f200d402b8b490d72114c24288ff03b90136105820d00960f7c03082b7040e0b0420e8369008e2cf41b68b53130e2d0c4fc82c3057a068c04c800500ae2d2435c80f503e6060434486d50d4601320c0c3211de903d6105820d16a62cf45a486b91cee0b740ed8b4f0db22d342368180813300448f5802311aa197410240618dc6012c1ef804707f60fe41fa820d0416081c01a829b00c2026406a80f513f22cfc0b981a31a72261c20e8b4306da0da45a98b3d04360aac46c88d104ce1ae45a4805704c105ce1ef81fd0406008c0a6865d1b62004207ac0d507be06641d88adb03fa080c1b683690046053432c865d1b46333c0dc92f30021026637180470c9a0fec1fc83f5041a082c103820f006a2b74571819907622b6c4c3836d06d22b945798ae104360aac46c88db11a226ec133893f0d6a2bd457886150e02333c05681d080c30834105820f060e0b5c56e8199040619644b0404b808e0834107820915be05cc04c8061045a1b8c10680470416082459d83b1041e2b7c4fe820715b6261c1b6836916be2db45ac824716b6012c106820916da2d7c37186510c9a0fe407a8b6f127e4c643d640f58dc6083410486550ca20fec1fc870301ea2daa025c6b90d6a2d8c5b5805700961c0c0ce8eb90ed9091e106820b04122cec1d8820f15be27f432683fb07f20fd401a821b0556236446d88d11376099c49f86b916de2d8c30a8057009606740e8422d8dc60834023820b04122cec1d8820f15be195432683fb07f20fd4103832b006a01fc083810d013e02747aa8adb130e2d945ad82cf06d22d7c1e082ad16b2237446c821b126e234473684e304c601ec6524099841a011c1058209167605cc1d880990c2a0b4c1ca92d481330834023820b04122cec0b983b116de0264116921516c908b60238173041208341058b3b0762083c56f8207045a2d6c1869335130e00542f5422d89a6011c0b98209041a2dbc04c820b16760ec41078adf13fa081c15086f305363974183928f15b6261c266836916be3dcc5ac824709ae086c4d54099841a082c1048b3b0762083c56f82070132043404f809d15b6261c5b28b5b06d22d7c11686f316b2086c77d42479cba135c7a080170896113c025819d1d7105ce0b98247041e011c104820d15be081c1058b3b1c060a7c37183a9053a014c1b6836706d22d64104820d16be2db41058b3b0ca219341fc82f116de24fc4dc92a30f5a1ad438f8b6a85e30eec30a81d2848f083c0238209041a2b7c103820b1676380c14f830716c2195432883fb07f22dc40b986e307520a7402982bd06da0d9c1b48b6d16be2d6417882470e062dac35a80f581ea1cfa123c209041a0da45ac836d16da0d9c1078adf0ca219341fc83f516de1f244d08f030d720964348876b16c63c943408887067a091a178c20d0416082459d83bb0dc62d8432683f507e21f0c1788b6f0fde24fc9bf89b302f223da178c20d0416082459d83bb0dc619541fd83f507e2185438181d116d605e435a873f11f60e1a0b9c20d0412011c103820b1676083c56f8e03053a014c1dd933506ce0da400a8e30828b1bb43e78f9e80cb0d241a686ad049901861868d5c80a70a7c14e830707761072023c36b008e0f7c20a81450cb608141a482e90699011e1b5820b0412011c2df817300460504029806500c2288400842dd8ad64c920c0c4531ead01863078061039a074c1d88f2880a74e2c051860f1ef6333a023c20f0412011c02d80531616083c1048b112716005c0c08d17199d060610782090c262c342178f3680c3043404e8adb0539013e04e829c809b1a941a7404790b60dac5e780610cf619fc3458047001605040c0849702e5011e10782090022008c027804d008e0d745858b1716061ae47c14181810e04fc795406186d6082c107820900c20ffc0c08af91442011c008814106ba0b741dc89b50699060668b806186d6081c0c082f100c222d40e986630c2a05cc3b880232555018610381810416083c10483d106d6081c03089d7083a0f7456d83b7134d275e15a810d0159269e178820703020dac1d489a70d0a1d4414f88a507ba0d2a4d3c20f04121dbc3b8835d0c2a0b4c01192d50022091499a89d6916b082c107820907a32be4510938c85e3081c0c0836b0416083c104832903da10744c383dd07c20edc1788af91442017c8f5936904610ede15d829685e3072c98981b283db0acc13d823083030dac0a0835d05ba0ca40f681810692261c5cc42dd8ede1d4408e834f069a0b74132c38f053d01865e7836b0ca20fec1fc820b041200d403083b7116a05040b9835d0cc619ac1e8805f160a4e145de8bd70d721eb44d382f104ca099c11b8219160e0ca43b78751069d2c1e1ff8348960b027c90a81cd1a7214421e8cbcf00c2) (ReplayFast.packedGroup 6 0x6b40d583950bc50fc62128f6c87a3104c20b8db2876f104c2068417080a37d47408f6d084a3342155c423084a3d2a052c40d082e231a02ac2a109a6085c10886730cd210b49458055014a0aac08d8e271de63b4c3ac83b71ea237fc23c8c391d010aae15080a505563bcc71383b79e2a1d6468142ab9de63aac11b842d0cde104c2068673042a0ca4713864b1ea2058c19084a908f22e22105c42100f232c2052c00b000e082c7794055876e10ac21686730cd24a2c15084d30cc20844109840d082e101410a8055014a0fec01b81ad052a0fc4011809d1c1e004c16687090e0a0f4439686870fca0aaa1f8c37b0842085c10883f1000a004c071932b085e4cac209840d082e10147378ebf1d32390c0eb81b7090d0fc6216801107e2281a1fdc0550542134c25f83fb085f108410b82150bea210423a920d19ee01ba1e8c413082e1a9c34e83d087f710b4339866925163bca1e8c28b1b3d029621686730cd24a2c779842d0ce619a4945840d082e01541db842b114a004c16687050e1200941508f75099200dc1bd829525061a04126825104a60cac10e8d6b117d01561db842d0ce619a494582a100aa12fc26480a507f6108426983d1084232c21e8c413042e08442068417080a390c6688e6f1bfe039401480e91dca49fc74c40a5876e015426484bf085a19cc334928b0542134c05283d11c4e10ac008803308423bcc8f98d591e2910562108217042208542fa8841241a356410e8e711d3a00ec01e81d715bd0fee21083fa87a30b0c1e884bf054210542178421103510be4cf8eea882b12fc21082a107f732c470b43d19c4e12fc1e885e10bea12fc21084791ebe31847b443d1897e0fec17083d087f7267c78643d1881a19cc20b8405053e31d46a243b7885a0bc633986691dc2141a02ac211042600dc0d68295085a19cc334928b0542134c21592710a260bc405282c300aa14bc1f883d080ab134c1088213035a10ac00892710a5e00dc2098673082e10141f892bf05260edc01786a90e5a092c02a83f907ea0d321fcc40d1e4d0fd63aa895e87e310342028d55072d0bc69388037052a10b4339866925160a842068417059a1c24382853705e10ede20b8413051219cc216866f09520844109822d076e0d744d68c4317be331c0bf8ebe876f3bdc6648f1886bb097c12e8ee485e30bc493885130842134c1ae84690d3a0edc1e88cd11d0e3b0c73c43d19c563b0c71043b79cb23b0c728435d806e084410981ad06ba10ac34383b70fca1cb21dbc661080a20b4396435d881a101435292b9072d0bc6216801f1c1d0b467408ae919a2389a155c7931059099e26985f484c710ac8f54261885a19bc10b8673042a002c03480671f120a0c0a884a6848f00cc6f2422da64638ac23c8f58841b171c1bd80368417085c10a8bd0841300c47ca41dd86160a420edc48f091a0a420e8c375089905c62df817083971a3436a41a58c6a165a0cec3830f8106062df893482e70c4408c41538d1e2a6a0a6c5b30c1a19d20a2c201040603d6014815a813b008c0aa40998ab2142428586110e1d01868cd91ab0b9e4422029c6950461013e52a8010809b1a6c118404b87760274025866503a1012e04e88d4808f011c106820b041e012c026804f15ba03d4029810700c1014e07a8099041608341078047009e2b744fc804d00960f7c73b8b4f029a0814011851b0022005c00a80571692054c0a285650abe2d2c2668b4d08da014a0a9c20b041a083c56e81a70712337c0a9928f0535054e105820d16922d3c5a6927108da114c2858e4f1eba3d2426c8b4a829b083410586590c6618fc31e81b1169a49c41ca8389101a2d547498f7d0a2a3a5c7b340f5813205e4027804b008e0fd41f88647041a082c0d1814d034a2d1c5a880f5073a2d5c3ea838711f2271440c4145822a2354183829681eb068c4944099841608341078047009e2b744fc804d00960f7c32a83fb07e2191c07a8099029a4cc40fe8201169a02d406a863316822d4493886c105a22d2c47284b5124a147207ac107021a05ca04cc04b041608341078047009e2b744fc804d07be0184958820305ba05cc31e83070e610186105820d041e2b744fc80d5153a343a029c4531c9e3d7426c8f48809f012c1ef8061009e02640298153039603541d8829e80a7013c030804b008e081c04c8e9100a50266025804f00c201341ef8047041a041c086809f013a080c0b986330c7a10ac2138a09142a282c50084b51ee63cc473e8ecd0dd6392a027c0610096011c10381990132013c029c3df053e0c1c06a8115110e1974102802300da0da402940998096018410383df03320a7c06a8307002604543328ccf0812014a030c04b00c2026407a80131a4503d6023820d041e012c4e883df00c2051407a8011029a080431e8d7c81eb011c02583df00c20514106820f13a203d40a680110132054e101865911150516011802101eb07f404cc1990539018602583df008e0834103820f0776026400982b501ea1074011802106da07f4579819b00c22bba04cc3bb009a012c1ef8047040e4e0404c80f5004a0084011820d041e2bbc1ef80611a2a2bca07ac06706d24e4a04cc20d041e0eec9c08aef002a333c9c382cd03960f2c30a82a9061e06645758af515e20514573406187be0fd41f88647041a083c73b81fd073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ce2448cf511b82221a445c673082e0b9c40e829b195a1a9439686ff257d221e040875502f6007c3378661110e165430a4887842e08446ff801f082610141a4417b8cde19cc2579347095102067a88217042237fc00f866f0cc2166c04088cd11de05ec4438331066a3c82443cd27063905ee10b82111bfe007c75b8e9d0d7e085c1088dff1115020610b82111bfe13ac92a88871122116c22c851301ca002c44584230826085c1088213082e0854589841b007200ec5b38b790512214461184bf010205ec28e8e3e9123222c2bf83311e41222e00f8eb706663a72443d255042e08446ff8413080a007c1a88887042e08545948b8f00721162443c01f0c1e3aaa427c42b001e0fec42744eb803e384410882171bfe3864209840506920cc42348e2105ce0a7c074837b0a2613ac00f8e110af215fc1f98e3290b7085c1088c5c909f1984334842b0bc9211e432884090334bb411e438180fe19bc339801b0701205e12b821e8fdf001495a47d58846479411d47cf842e084c00980aa8f5b3b243d1c1b71ca10d763d1835d1e311e8e12b825d1ded121610b821109091e4634987148e1319bc3398451095232822f5c5eb1e2119564d288e885970c84165451d8422084c0d644eb863a211c47442f589de2162067c3211cdd033606688c90475013e12b883a807b4a24094401f807a1144337866104220854027811b019e013c08d8211042606ac1ca82110426013c08d801f035a06ac0118029001a0014587803d08a219843398669082e178c1ac82f50cf61a5c34c86910a3a4afc27586550e5e133414a8b150a21195610b8213081a105c450872901561e8a275c4170ce64afc33d803d09d61cb428982cf19c2248442b8f151de6389c328c25704750bd6006928c803f013c5878751023600f42288211042a05540ab8799003e0bd41fd401f823619bc20982170ce6105c10a867f0d2e1a6434584a7003d0cde6568128809f013c19b84e38d2e109c9464337809e109c01e84510f5a1aa432a404f825200f4228866f0cc2084410a8651009e033e3848de2809f04a401e8791009e0014006802f0052008c656812908a219cc20b8691257e0cdc20b86730d224afc34c867b08a2147433784a70846085c109840d17d220743968513059e338448c891d12424834939885709c602ac26782cd26560a743f080cf019a1f3c70b8e2b18a638623e7c0ef26ea38fa271c2130ce619a420b851111422e1c14a8036866f04a433086730a7e4ca2027c6730cde00f42288791094e04a43288413042e084420b821502aa0d1c027867f0d32007e145806f0a3a004410b821500de0cdc03f801e809f084410a81290ca205540ab87992572084410a81290ca205540ab87970f3219cc337803d08a21e4425387530cc2084c33485e5259a1fac004880525de138c28e804f154a28c4554817f03051e460948651042208543c88155068e084410a81290ca21e440aa832b0f5e1a7c3458753007a114433786610ce619a417a85e5006e0dec27184a90daa094c18e88e923b208f478a44e382521d4c27147918d3e1a2c094800d2599194601e8451010e19443c892190f5b19bc33084130422101410a8593069605623c8c00f241d1946334866f0aee00f4043875308a219842098211042a19442c987c102b23be43b4832b063e201418c88ef122a3ce47c28f891b3a33d426984531ca91cfe41f831a8e1319bc33084130422101410a8593069600bc0ab46d9891a300a01ec211042a3d4401e86d906564d6c08d875902521c2479c46d98db23ce43ac803d0d5e10a410b82110e7e23bc3c88dff1d011e4621084130422084c2068417080a214425f8079035a37ca39fc21104260c6418e832106f63bcc0d5899702511b6610a8217131a389c01e80310852104c1088213081a105c20286d90e1204a44768df51bfe3a0400881ab00e603bc00e837b1de60ca418e832113be213a384c6970d5e03c236cc03d0d5e10a408d86558d2e4b34094c66117b100f601884130422101410a8a991e2a001c08d87591da63ce436c8f8d06960ccc0ac87091e2a0ccc10a8217131a389c2148413082e1a5c95a856d007a094c1448291047a1a844659205063a0e144cb8f90807b2c8c32a831911d223bc8ec8891047a00f40944655863e0c8432a47099e2a085410b898d1c4e104c1088417091a076c22e8f8501ca09746cc8e8114c23d8446646d9842a085c54c87591e72263471380071e2a104c10884170f56164424681db02b23e141958d991196481418c831f06421a5c32ac2331de5138e011866f082608442068215013a055c19583470f2215e42c88f151ea2138c79c8655002a3bcc19492091df21a2c7c24655842e0854033806904a611d447044e3842e085400b806700d2128c2714651801e021c656464d800e198410882130cd200dc0d585e480a319bc33980510951033e10b82131c723a2c58f80ce8c97198410882130cd2003c2f181ac8c8f1d5479746158422085430a8b8d16c604d45cf46158c2a34ec0988c648c2b04cc0978c828c1f15fc7c6451d8a3a08b479645eb8a2a39c228ec22d1e7a11f470e44e38826085c20b821504a60a445ce88e0896b04cc09a8b5c892f11d495d44859a0a2c8405e8c5088d3085c108853b2685114e10b82132675113628a8ce087f7198410882130cd2) (q (ReplayFast.packedGroup 6 0xf4288807f11a22c547a887091c4d00f646d8ed3041a082c0288f3900aa108427b817d05e21a5401e8231045e005418f8e210f46058c426888f024d00f6178820b00a213dc0be8e511da6083479c84d304a60d447108beb1eb200f4137822d1ec50d4679c805100aa108433782170ce608540a98015094e01a40108e790f46060a178c17d1da6083420984171dd60d441d2803d05e20a2a1d2c381041a3b4c0be83511e7201442698217042a01bc7108beb007a3d621c0c20d1e72180402843519e72082c02884f709a6085c10a8f6306a2094c1788f0d0bea095c6ef8e2086a33ce4728822d05e3014479c80551e7508b646d8f0d22260ce475d417d9da6083479c8421042e08541168003122e0bc40be803d06a211d40378279042e085446d820d1e7210840018921122e0d4423a806f04a621148ec838109b6144c57e8e3d1ce237bc0c1438180a23ce402a88091e410d4679c8f6b00a1054e00a815282fb082c1068ed3045a10ac1ac866f11b63ce4210885111de007c33084130422084c202859b06a211e4719857f069a0cd470f8c6702fa2ffa01ec20b0d1210ac34f803c85e3082c02884f715d108b60288f390842134c00189171b3a3e12106c20b097e08342c2932a841b083425f820b00a23ce402a807f11a22c5446b83a4841b12fc10580511e72015403a8079045a234458a820d1c1a49c4384932e841b3ce4105822d00a20154106422d841634cc995420b8cd219cc0288509045a141c10582f0845b0edc0288f3900aa19a4339850911c6141c58a85ed07f223943538381261608b21fcc6690ce60144284850707f20ea22f6c6730cd201442838509075210342028753072d105621084d3246d0ede339866900a214244688f3886a33ce4133805085e301443378661042e084410986730cd214241788b7f000e02a2106c53711c1082e1fd81a90751063e62a812f170506360db818280a3014479c418391b62134454818e815f085c10980aa80a301440578edd099e133404085c70a263a0446d8421031a3ad40ca40af80a2085c109820b041a0d4471f8ecf015e02041618e6b11b21f3c76d818300f600141d286dd0d4e38121a8c20d0826103420b84050c960fea106c351041a135c7b64351897e01dc464420d80a20204028820b1d02104c2068417080a08346f942618cc219a42f2420d80fe10841088213048a0e5415081ab0c9a334471383b7057a0982105c42100a2236c00f84130422084c2028215041601d48fe88a70102083426b8415036e28d45e58b4b026204bc4cb8c1f17fa2a2c1a8420d80ea236c73f81b7031f075c0c7820d032110562108075108221bc20a8e6f1cfe47bc0db8e8b012e0a841e8441591b6084410981d7036e2f2a1dbcef3076e10bc71343d18d22487a105c2170426082c6118e5484173954028808110c62364004820b07a217b47b28e8687a323640048005042e084c05787cf11b61084028801f0826105c20281950b8e00dc1e88295069a0194964868b0525082e10b8213015e0b0c3e782a10102236c2108211042a105403c81d7108248343cc820b1dde385c26a816316c9105600f8e7f1cde3a2c706807d09aa1052431c37b006e198433481790bc91e667178efd1ab23c721a8c79906a106460eb819080a3236c108821310c63ce4028837b006e06ac25f829f0eb20b3c7a892cb119a0b8448ccb251e29014679c80511192213e46d884f097e10848508f1510a223bc70f831b1f1a1ab446fc32125223bca464c4cf1ed9014643184130422084c2068417080a014425f8077035a192e2298df480a301442598f390842232426a932710c623f43258f3911b6085c109832b11be02bc16183d106623c7246fc8db1cbe0cc419a8e471cc61ab49b348c9896623f42108217042224646ff891d06562144477831b07a238e446d82110426237c49243d1842e084c05788c911a202ac14a800507a1249610a821715d608445b280bb05c22e02028cf3900a20cac48ec421264d01461088f390842135c48c84b311fa236c109932710a223bc18d805111bf04bc08f8bca80a3085c1088dff11b6007c109821516962d945758089026a2df45d1829515163a8c5c0824b04a202ec02880251cf2237c5cd491991b623fe8508f1491fb198433485e3006d218e46d8661042e08442068669080a0e5c01b85c70bd2133414f8513059e23f47628f47070a218c73a8dff25d23c2247ec405081a0e5c3308669006e17a414f84bf05c2108416784cd0a2634cc47e88db1ce201c476048fda4fe236a47dc2cf0fa923e623b92ba91ef1c8438848d9842e084c46c48d1802623443e748e58ea619cc3348687196e1a4428348e380122c52470c217042203940028b1491bb10a493748db803e3aaa46cc0ab11a3015458a48c98426085c61148c788ea07a224bc513092d22d62148b00914310a4448c6a11601222e0398d6880a70af402948878826085c20b821505220a2c013801500d1090e10b821500d2090c0334081842e0844040802118b90206234808089d70cc441a417b80ee1b744c24081810222d4445801f042e08446ff88871d3a22d4040875502f63d442758413082e4d1c34f92971d424a1c597828908f234cc00f8eb31d4219cc3348ea70a0e1354660488781023d4427588871142224245ac00d10b5228623c8755268e) (ReplayFast.packedGroup 6 0x19840c18d411a16165a0c1c0710422084c25f81ad082610340c78f811ca60aec19481af052a1a9c0c182150076085c4c6800b082e0a4c5fc820b16e62d6457080b7019d063e25f80710422084c0d68007042e02a47c08e528307085401d8217041900f60c18f510af2236c01e81310266063c13186a70076007c3308413042219a4202834918d232dc2f1418f8af2063a131c03b1aca1abc0198215042e2634213801f0826105c20282e11d462fe434d8ee31d190986350926283531aac3cd403d8af200f40c7d25100e200ec1098217042a26342bc801f082608443398417080a00140058033035a06ac1a482610522063c105869b00a608c495f82950d4e007c209840500660d2400282150076085c4c6841704c20a440c7820b0d3606a422f922a84c31a34350848d035311ac264844a807b01c401e800b07f500f601d8207007615e46a08215042e263400f8413082e101447e81a90d5e0b842d48bf9069a4a843c9803c835301c42bc803b084e236c00f84130422105c202821506920a440c7820b003a00440d48b69026a2e42121c69b1965060e0c1803b0426085c0a188db042a3d444c68cab1efe389c74082431caa03bc0b188db042e08544e78d1e84870cac0c18f5119563dfc74082150076085c4c68e270426050c46d8335066239547c68f1501de1aac64f825302c6273c423803e845b00ec10982170286079674080731ca9060e0c1803b040e3d420f1c851030b23bc70f4183803e19bc33081850b2a11a4116801f0cc219bc0c285950cd2178c0c18e81042e0854577821116d200ec4c6877511b6104c20b81e503c602f405d8ba9170a11745d087210e522ebc5d9926b1392262c9828bed0d621acc5bd8bb105261e1c01e422d842a00ec10b801f0cc219bc0c28595041b26340c6c8db02c6389a0c2c6610cd2178c46d801f08260844109840d080a08545d58c8f185204bc6a7834902c6047c6958e271bd20ca20c1c8db003e19bc33084130422101410a85971756323c097834d1a9d01c6330840d0cd2101403886448253106c5ff407180e23b4a093c693256901c60408070815f005c13140718076084c10b80af028604a446d82111d02075c0388183024e1e8c50f4127815e00ec10982170286049c7408071041a060e46d84230afe0cd480b40718076084c10b80af0286049c03881291ec6108c0c640af825200ec155822d003602bc26985030102090c0c18e7f10ba3a2a0c1c24302520aac0389375125e060c7bc8f631f36145436e92f88307236c09482ab048601e4422889310a223bc0c19375125e248433086730a7e01c4337801f0b3609847a58f5f0dba13140c28e1e84c3236c10b8211042a32642bf810509b60ce458985f3174e11d42f580391c4a00940344243825201c446d8edf1d923b3c76d8e6b0afe1b742d2418d9cc60634747422d82520aac33088db0ce6098401b822d0d021f94040853f26562144466873305c20b3c48c422d845a1a5c01d422d91b601c4337801f0cc204a42cd82ab0076109c2098217042210140408687069a4cac116860f1832211474089c123c225cc19886a91e2108b6995820d82523b243d681831cf104a609486a7007610342028037196e0e5a094c03b0cc219a409485e9040f1a9c65b418f831e081a094c1290cc2007c33780710b2e00ec2138673082e1a9c297846b091a343426692bf087609dc343418f831e236a105c35d1c56385c12c8e18840f236c108821516e9063e0c7813502664a120c7c8db042208545bc812f188905f646d8211042a063c46d8211042a12d2093c081265501c601d86970076109c19b4055a4fa04f2028c6ab0b2d00f601d869b084e49da01dc03b0d02082c2158f3911b6007c3378661082619cc202803d000e002c0388f510b2a014434f8243069a12a471384790c2900ee02a812700a20844109803b03560dec4278f3880a3049c25f8f3900a2134c0388f51190e3e12093c20b00763ce402884d30422084c0d6927100e2144c7a88ec31f09015600f86610cde01542ca88db0826084c3348405042a3d442bb8127069a183c7c6833517fe2e3c0908d4a824f374c105403d80763ce41088213007a06b202ac20b00760144108821300e206b4264805508ea01441088213007606b425f820680e31d6479c4055841600ec79c8211042611bc938800b007b06ac1bd884e807700f402a81270416014401d84f7007a32ac1068f39084201c472c818d1d0d01c60938f3900a2134c1068beb041600ec27b803d195610840388e09031a3832038c22d08ea3ce446d8127007a108410b821500de221c6de80f30a2615e40be80711782405a0bec20b02fa00f2116c051041a081e1338f38824f3ce41058051007613dc71f88db007a32ac7358dfd041a108426982170422081c10982150006214448b88c1024e3854013838100de01a412980151d7e10cc21b821f085e169c2b783a10646048c9c482a316762b740f281e30aa6242a093c03d1e720144269820d17d63b5c02ac6a1041610ac580812880773b4c79c86690ce601442888055007a083426985f5084221144498b15000a049c46d81630076075c116403b88ea236c10b8211042a04e456f8579007611c407992850d42221a116c20b02fb32ac740412780a23ce433986690a222344713403d80a23ce402a86730cd2))) (q (ReplayFast.packedGroup 6 0x133a038c4270946005c6ab80711149261e3528c2e930b3d5486987211d95231e00e869b135e08c418f82531f423dbc2b688c692f306cc0d683b12429242626e8f7081b3036448443a7874e3b2c31784f700360bd43498189108616ec61d818091a3234411d49618cfe25824b9c3110221014e15e805312c30a7414d823524260c14339495f866636623a5c81d2652493c3a58de092af1a9c47092e70916163c0c0494ba42624fe27a829a8f8b11f43e28cfa926b11f467d80ef1612010a499c4ef2199249633784ef258d24761228ed1055124664a589c682e715f40b980ea921701b40338569094d23fe1538a5891fb06b439d81b091cb145476148e388f2095c6ba48e1806211ba46fc47f04be35d246dd255122a491c67048d98db63fc246bcd9d086611fc7f147d78a2a1f5a46ac2e11a5a16a2468c0bf0085233e96e936d0319232618392c2914f04dc426470987ce1c22444c31306d205da443c2050406008c08d8e0e8c570eb484b41f18c56031c0f8488386ea0a22440c02708f6123c6db4863872e0f5c14d485d87ca20b20a5c6a702950b461ea82d090b70ecc0bb484f885618c42f147dd801a003c31e863502ad1b3e33f86830da61b3c18287cf86ee05da3d6c3af0f470e440bb479f872e0f5c7aa43ab87562fba3ccc49f18051e1e1bc85c525011cee1ec82048e1318fc10046cd8ac20602028c56500a11b0e009891f077602aa33ac697088d19ce1d683d702ed0136170829f0d5216a41ea8212803f007401986af049a327c95b804d07ba007a337cd0d0d264dc40c782f48cd3325c15485e1247512be22f855b095d1986002864d899a192e0c784ce8c8b13c410a41738abe05ca30ac1f903e6038414f8f4d072d183e4c98e1e8c031a743448d348bdb17042ad81808bd707cc0aa45e98c72164a2e6cd4d19c1172e212925b23c21cec25c8ce08b93149c0c045b1875e06c20c8c1b7032116b601481f302ad00de01480368b5708fc92c813c80bb0d1c2c8805c8b4f485c97b8c3e80bb1aac21483c501e600cc1288c9f002201742d592b30d9a169a2d5c5c10b4f1ca43cf4275882e383a138c27104ea05da24dc5590936112a108c68d089613ec10845a58b66164a2cdc5f1228915be2ad856726511476004868689fb0eb40bb401f803e35fa27ac01f2531131e00f8bb4829b007c0a644bf803e4c8225ac01f2621125600f8986890b007c9a44469803e1252229c01f111110be00f84fc883b007c6e8441b803e233a20bc01f186d104e00f8e36881b007c6a14405803e13d21fdc01f0d850fe600f87dc87e3007c44042c5803e0b121dbc01f26e50e9600f936e8743007c980438d803e4a9a1c0c01f098d0d7600f930886a3007c9ac4337803e3c4a194c01f0b990c8e00f92a485e3007c72642d1803e3912155c01f0b910a8e00f923284df007c2d84263803e16b2116c01f24c1085e00f85aa842b007c8ef4213803e25e2024c01f0091084600f8ba48417007c1c641e5803e172a0c7c01f1689063600f92e28307007c56b4181803e19d20bbc01f0839050e00f8141099a49c421c931108d5029600f8141014a09820a0c4e7099902e600f802d08da029698892708103007c2778843000a2202038c957110605040c0405181424dda01dc11511aa357201bc1f31776055c1b58176803f00ec1098217006e050c1f8801b01520aec150801f19623bca01ec05108dd00de05c8071007a134c00f8423000624bc01b837b11b6007c211885111de00ec2138e1f1f1a0c6c35288de806f007c01b88fd0b8e02047b68e810a2a1302038c8db007a007c211885111de233405c84d300e200ec10b82110426060c1bd80370356001c0438c0b053a0a8405282d11ae637a478a418391b600f400f842311fe00ec46d803d003e108c42888ef019e387c7c640cf884e033a01ec03d03063d4400f85c707e22144477803b00e2084410981af06f6109c46d8e1f1f1a1aac46f831a830701c41088213007a171c0d680071caa02e4269801f0076085c10a84ef1ea23e244c68b771c4e063474080ef139e21146688e2d10ce0a84779803f04a601320bec51525f102e605c8183007a171c0be4183842e084405c8dff003e236c2118dd71e2905f6038818f0a3902e6740801f0172109442888ef02fa01c41088213007a171c0d7837b084a007c01d842d084e236c70f831b21423e341908f15107a1fe20bec071003e1094001892109660fec003803b010e145467240b980e2007c01d842711b6084410980b9007a171c0d784cf06f60fc442888ef2142387c7888f79019f1a5c3fc40b9803e4b2c4778f6d099a144c00f8c19084600ec21388db0c1e1a9446f801f11b60c6c724837b1b763c5200fc211042601c425f81ad003e114c00584cf10b6394a00fc20b00e2084410984bf035a001c10b801f0152079200fc22d0422084c03884bf035e0a5406781830076007c33084130ce6105c202853f1ca6140c15d92bf01723dd41a440cf830601c41088213097e06b400381af0076109c00f86610826085c33984050416098c05481430a7e0aec14a80b906b20d3205cc21108261034194801f0cc219bc0c1859511b6085449980cf017205f4242426384160792106c42706b1082e108821300e212fc0d6818f8016216a0c1c46900e2084410984bf035a002c01d801f0cde) (q (ReplayFast.packedGroup 6 0x1a2c43047b180563a92168c36905a11e5629d8aec87670ecc3f0478f8d524baa3c6c027177112463a98ef887f712441fd47678f4218dc3ce42d585aa268a031c56900c623d2395c381082e004238bc01d0d36210c3b38714808310840b180408c7f002c00386398d422742319ca99096917963d2879d17922a6431c85b7030115162b4811289fb1aa400585a905c23cec1268c3d05a20a7a27bc293051a0da475144bf8d4e1ea220cc6350c6e1caa1f2c55d0e650f862c38180876b25444a44373866240721a6c33105950c1e86391730afe457a101c33321d1066e31983d9034e080a084c02101d5036e3f886310fd903562ed9270808f295402387530d2220143b4837300c9027e331866b0a1101961da82b702ee0e443f6829f07ca0122023c7530d2220143b486e30f860f4438785630e2e10ac0048429084e003c0068307013e019406a871d0c7e0f9c58187f119d214240c085e500fe167c2e285c102f216b40cd8aa901521d1427b80470212036c56381211435042651e8a4d148228c451c88330bf21fec31085451809035640287530fda28843028633034e1792032c09f100a1d4c03287ed1b222882032c09f0e2e003434888050e1e1d4c3b48a5506e61c74384839d00ca082c1848dc680cb027c38481790ea61a44402876907a21c3c2b1871708520c1c213842b0f861fc4674819b0a1201fc0328acb01b62902032ca55013e0f9c3a98691100a1da41b9839d07a21c3c2b187170856109c674850900121c243f8819b021205dc1938683001a019405480d504a21ec2032c373100a1d4c03283df069a1fb204fc7530d2220143b483d10e1e158c38b8429060e00340078a5506e6106404f80650fda0f841a6c78f069901961d683d5097e22240324419900a1d4c0af81570b8a10643f68745092910663c787411d790c1e2db814914421e3445b41498c0a18b40c0409f94aa1d4c34888050ed20dcc1e8870f0e2e027c20c8148813f20143a984fd013e1fb41838b050e8a082a183c00d01d603941838672813f158c21584270c0a1424006800f0e3a18c43f380e50bca027c0d544fd801a28849b0871d075a0f6c07580e5060e05da20cc4290b3216dc9c1878d1441052634888050e1e10643a08717001a1a0c34888050e1e1d4c3b48a5506e613f43e0814904a21c7c3f644fd8ea61a44402876907a21c3c2b187170852109c3dd800d001208c43ca84fc8f83002434888050e1e258448047bb8b82129a3cac06b00da0b742e2842e89fb1c5c213800908560f4434888050e1e158c3a9876914aa0dcc27e86050f2a142227ec691100a1d4c3b48a5506e63e749b044198e2e1a0c34888050ea61da452a83730832196c41087a50f81106638b80090d22201438787530ed229541b986c90e9a08c420c86311f3a1fb220cca2126c2209427e41298252106409a813316751c5e34887530e2e1a1a3d8c5790ea63a14348851d07a22014387856309a61da452a8373063e18c40c087bb0b8a17043d8890100da4ad4238930d11c62c1c2bf8ff3228e471446f918c91c7430486390d5219a238c7dd4b07a26a469463d915e8e2f20143a98b030e2e1fb2582c6050c5e4a4a581ca550ea61a4440287690e1e0eb41b987450f451c5e34888050e2e1c3a57ec8311fb609647e44af9a1b2328c17d42ab894207a42df806884c7085427384ed0556098c9384af789ea0a7a1a2c42116610cfe1a2833f02ed0e4e009839295eb13bc34982f5131316ec2274059884211dc6d080590cf103fe00c80ff1312351c960426f8d2a0ea41378f5495e71c7c3ce4af188fa3e5c2904aef85ce0a6c02880e695db00b470543cf8cba0f3a575c021020e0e62574c07709ae2412573c37502dd2b9601986af04992b8e18781d895c3007434d8cd895bf1a347dc4add88464c6a56bc5850fd224a24e8c48d13a11ba640286e8955305640ad811b04051fce2ef87f2954b0c3c38192be9547003400784290b3218e40aa4a9d951a2a8c18b8a94879f14cc92741f1879e07c2480c313051520c67e1912f04ba448a1adc10524aa14820f7c831078e07bc1ad477d9062188c3be92d28fc31f84957456b8ad60c544804a9b8c0a178c9ae875324c9107600e841c953319743358594909701dc4254a8b80ee070a108c01b0421296627381809317204497e92310ab6262a52ac7530d2242f251ac259192128863a9927a8a43108c33c41418a420502505c51f076e149468641498292094498f8672941302ac6b680ac940f007436c4a018cf61a043b749fd8ab615a407249f9a56a0bec2b183b693af149426649d18d1a11c4237849b139b1a344d241a588e206942374041908e01024e4c253256d271e0438010938b00a447645c98a7217224e0c60b030103662af80d8937f1a7c34589be827321144498138937710ac2148fe0913322644ce42eb85d633fc1f082508b9b11dc2e649b991d60c6a4dac6ad04d60cfc12547d789aa1f5a27bc4ad022e159438842c98d2a3b2c27b82c9258214dc2568710832301cc0c849b38cd64a6a4d7c07b259526b603980ef1972211224ac3ad092926ae159927502ed269e182841108060bc24d2c635098d268634680170fb6355c23d83c30b66182c31a849b0301264e3d7875110c218343b54941885225024c6c5bd240d14b62c7852d08d9262e1db84390bb6) (ReplayFast.packedGroup 6 0x1a9c30283fb0bba050c0a080a5042e0604927846b0b0e0e9642e882d0e5e100c6f041438a5e22cc1d280271fb2104c8a98139231e0fec2e38143158e1a9c215878303aa1ed41bd92e105391ed636d8331063a23a447591d9136236643ec9189101e1ccc1ac82cf1aa646323c1c52f074a009c7ec841322a617740968ac70d4e49b42ea837b06620c74474889323b204f46cc8579231211a423545d5853a0a7c172820525c10fee29788b3074a009c30284130b8e04b409c86a724da2e5c49e85e708d619743188147079e02941fd86cb220a422c288918f22a63f640eb8f8b0cda44b412b8a4f1892312c3e48194828714bc266918b014a14bc0a086a7249e1e1493881430c62085c64592b4827314bc353926d192e0fc40198031004e49c4266893d0b8e176c2ea8b470302187409c87b5108e229c88b90a91fe2075c0b189fb0f05229e76584ef1622073481e8fd9220a422c07781b713a60642423c93321cd1ed609c83f100621ed450d90e68f6b108409c852f07e249c42e38027192e49b43da8fb11f7e3fc40c88ecb1f511ed61f88421027214bc93885d50bb600c42668b470302325c936803314361e0e3da9117215247248b8807903ae0ce40b188a682731a9c29783f124e217542ed8031099a2d1c0c0861d09a6325c936893d004e00cc37187b5027215e4235847508d2085c3c18847217241b461c90cc908f2d2c423908b21023ec45a490a6969743ec7df9115220a2d2619c8f92908f075c03c8c391fb2454c8c4816304ba27ec4234783a23242ac61c918c827314bc1f884cd24e217542ed8031168e060437187b50d4e187464b926d127a009c3c18ff3223242ac09c90e88f6b1a9c3a5881d0b0e1ed495447838a5e0fc426684d3004e00c464b926d08561e0c5a490b920da3eec03c85f508fe35548724b498f060fc401886a7196e43323c1c6e30d4e14bc1f892710baa176c01884cd168e060430e8c9724da24f4013842b196e35543a9924f0d0e203c3c1910521163f6409cc1d7169204e23c1c3f1004e00cc2978c9724da10843c18fcf06722d2a3c1c42100661e0c6da813921f51e0e19c87831f26095c6444b4b9f62405c7df4b4982c627ea3c1c3391c7a37643c14b478d4e19ac2b185612652165c2354879836e21e42194b4584ae20c25a1c25d0d751b3647092e70b1e1b323c2c00507e109de2978689187e02cc3a087ef0f0a217413b814a8f0b14bc05987ef0d1210ac93884cd24f211a43c287f08fdf14bc3189270814b14bc246868d014a1fbc6ad40a58a5e02922d3c5a709ea209e3db82870371169e314882710524bdc2d3817706ee1802134c26904d605da015c02b091a1e52361c1070d85282e2778a0b089d22c63dd88b121b12be62df815a8f9f0c2c3e74789a58e161429b8605176e2a640fd85e6835319fc33e867b03521e243d242e3884a45fa024c2d705c6012457c4b4180ae145a1ccc07d00f6400a085c17706a200840858398967f01f459ec6df0b452cee67086bb0a2633524d1c17709ea268a598c07b0a2a4aea597c5791a612ca6043867f002a2292591c0871e45270e36e89c309aa32ea400c8c1119a2002590c433121e300258fc0131c1d2c5e190822090b70f5c42d477d8a8e1df254cc02901d500f6335865d007a2a6258ac36f0ce502860508dbe8e170ef4385938696274d3c1ab424186d20902588c56502251496408852516152b2e2da85948dff100c56540e98d122efa028c585258e14dc49482e71b220a6c02880e884e309c476345ab9e864afa062c29b1e9a1bfc1878cfd10260b32060c423018216ac09e8da9112a031442640c188460304490845b018e030c8fa40c190ae153c060823e961f430487a819520f12c369b184cf09e60602585c08724621f844088839907216ec29a81808d7f0ccc35f413983ae01e40b18138960b14cc0c04aeda2ae22ea423c84700892b2e188839894831b7c429483d8b720cb2043c697010d04fe2ae84cc810f290409f883d15da2b2c09f808722f6002c1f8917f00f6109427e8c5f22a52c0e1908cf919252be6339829c95db04fc043800f000e22dc8bd48b99172324a565c13f2115070e03e81c295531b745544ac780160fc2554c42519191d9633e876493530ccc4d44a55884a3022520c68b148129361ec80e2948304fc8c4476599d620747808764947b218c14e4a3989aa270c219856d08ea2be2518c0331c09286e35389d18852073a3b8c76b0ee216f475e47978d5611ac3cb92f4939b1e5425642a588fa09744ad82a4938f199432c83b687471d041d14241860a090414449ab853e19241a84743830215dc27c87430e1912a636a8567095111be7ad848f1326269423749938312357a4bfc07709ae2faa4b6c25f043d05ce014817292c310ac4b645a78d06169a4a8d37d008d2526212897e91471a2c451474b8d4a1d2a480c07b0fad0bae35482ea91c70ae44d54037823600da05cc531017122de016937884ef1a0413b43f98bfa0fe238bc7171a312226211896a85db126c4e642ab802e0aaa026cf87009901764db805c805700ac17640ff885603fa430c67f138d210e34589928a5b00c429640538d2a014a419c015272116b608d85ac84eb0e0413a449b8d1a126a412c693244d1fee3538da48fe31a7490b47e180364bf20f6c01503d91f0600a8e948f77)))) (q (q (ReplayFast.packedGroup 6 0x122425a8fe7076e18dc2c78a2121b605c48db8163142628743e38757143102360468005087e382c0a6408d8d26053422e885906c2111c1d3855d0146157c2a084650dc61094210808d13ce274c2ff84df126e26f41d5440d82c6273a046c693029a11741b083a70a5211ec040840481130234044808b14ed0236519808d14491016212904f1fce03bc84e43ab8dc6107c1d5875713e50e9e349814d08ba111c31a83b6810302040a084b526e1053609384250842107c211917b23361a4c27784050b260e9c823814d22124dc468685d7030207941cf80f713ae15742af8fe3212a209407783590eba27bc4f289f10d664692202c62d07f718d4265414d82f21094211919b084245ec2778127099a098c28f8593074e348c82381b70ea2049c2c98423226a10948cd842122f613bc349841f0d0e4d1c35691a522be09645118719051a209400b839f029a113a1f8ca9f13c6022c51540f781ee111a1cfc4f9093a005c42c413b827622643c040a381460efc3894127884a108c2da85b307e21a4c22384ef23360fc42d985b50d26111c2778127002e001c1b085b90b6e196c3358663084a16247f390db02c60e7c54d81d5084a284c4bc9111039a05fc4fb439f8b6e16e41f885b50b66049c349844709de10942c490db002e3f9c0b18a170b0e46d44fd8047073e28743bc8a050f2a39da1f8c42508420f3c020917e879f1084211917a87974b4430288ac854700c4298852d09ce11b42c4818085130af468c4277873a1792123c42b0b5d050e1e5829c827b2bf44188b4504be455209cc79324bd030e3058576808314bc0209270816f1b2c94a4041814a10b429786a7099a18140208e7b0aed0216599843280830214020852f099a181426983f1090a1034052842d084204e4353926d016e197431686310bba14442358733025211d416780c30866245c09e906d26ea42e209ec4331222476448a8027084204f461c8c12827b43ec7df8257066208e2061d079187243d205bc139008214bc2668f8b010a181426983f1004e103405284210d4e179c234846b016e45c46da8fcf018640d422985fd0b6e04a434586d505120dbc3b641298d1e31fa061ce2d19a2449c150868f054502de0428485085602dc06183590405030e2428139014a43ac02091e921cd02de2978085099a11a409c8605014a179c020842124da02dc33886fc816f04a444b86a70a5e11ac2bc80a508420cc409e88510d4e14bc23583f1004e1334242842d24da030c05b81430a222c443358563164e1e5c2cb414387e2009c242852f081a49b440984530bfa161c08b834f164d04a629784cd090a2b1c93688ef06620c741bd85d4810b010429784cd0c0a134c1f88027090a1034052842102722b1c353926d010a04a47f7916f028623bc0a385e7214e134c198831d06f60a7414f82a1121a33440d580a720b1051e31883ce8287029493690a70a5e1a9c26684d308422454219847508d618b40a381390a5e1a9c0a185630749051e2c384050ec64162094c6a70a5e0294206848507e2009c26684d3010a0104210813902523fd47f88fcf0db6051c9148b24828f0b3c397856319fa0a6a094c0a50d4e14bc206848507e2009c26684d3010a0104302842d08fe47dc488891323b2256c4d884f31b6a30e487d81290e5e051c407824724da12142ee890d0a5e10348b8813922ea1b6c26685c7158e1f641bd81ab014e0a72094c5631bc217f42884085a18e3eec872847f23ee24448ec895b09e5010629784cd09a60fc40138485081a029421686a724da3b2c13b84e90252104c042858708d611d402090c720da3eec80d90e504ba03bc7bb91f680831a9c29784cd014a10b41f8802704ee13a40948413010a161c23584751d96134c93683fb00823ec46718fa88083029429784cd09a60fc420686a723ee24448ec895b096201046da84f3880e339c5a144b1992a40d21fdcfef20b2010485341298cb618b4258846a810b14bc266926d1d9618142428139158e1a9c2f380850e660e74416835707fe4c52042c52f099a104c1f881430e0209dc2698027090a103405282cf010a04a48638fbb21ca101c64e91f682530fc429784cd04ee3b2c2698027081a0294210926d02520fec7d88fa91f9e01cc44e43fb88fe47dc48891d9080e36d4123d035008301cc0778040825315e42108fef22de471482c90a7067201cc6904085a4da1a9c297861d02861d1413b8ecb014a2b1c3c2846b08ea17044868421069e1db418f8085218e41b480d820300e63472042c31f059e4e3c0d5812906f62c543398dc3048e02149749126810b3e8c04285f4848f3ea482c88df2051050e09c852f0d4e1cbc0a387ef10b9029629784cd028614bc353824707f611ac9738561219a49c405282170c62493a1fdc24702861e1429786a7090a43340a080a507f6493c31b8697098d091e0a1852f0d4e1b8c279884725ce162436641438a5e1a9c93681431d9609dc45984ef211640f48c48247078a49442359153004e11d47ec80ef04ba0cc440c4247828622cc29784e9048e05260a49270848f49b40a188b309de422c2978ecb207a09dc8c485b50b0e091c705918d22a6009c19c8fd91b3203bc12e88cd10d600fe0b1803e882713cc2748180874b0e9492741438a5e050c93843fb8d4e029410b8637079d050e45981390a5e) (q (ReplayFast.packedGroup 6 0x14320a4c425084608440a4814d180600146ad919a829b052410881e909a602341828dbd04e6109489c91b32362459c827814d054e1cd48ed82cf24550c160a4815c84e7006c4aa415d884a108c8cd414989e20844031842304e6300c0028d5b208e05242db815d0d020e9a139c4f1042207a426982730291098e211826284e7018c04684230b6e0104131d1a7060a44d2108c1e90846084413180412269098e31a81270b6e098c27884d300c602341398041060b108c33b9047234a0a9c08c873519fa067c53a86b914fd09ce2db80630d3a0572131c08d084601048d342118c6a07a4269808d084a00042119139233646cc23284670d2e132c6b0801b209e0a9c1908221118221dc04a8795080900e64f68039154d028e0518aae83d71bb453e406380560104108802b04c6018c21190d50b3202348d382110056094c20f91350482411c0f58359234909065e484f10036204426781e50c6611220f5c41f08464cdc45d91d90d2e1fe4613915e80c70844015843f0846018c139833b235607ac2119135005204b41fd91090ffe07cc47680af02e60c14120888302a90fee129838516050cee031802b042216242c78531024e1332139c063005200ac108808d03d609cc29288ec84e70b7c19d41eb8056098c1084063884607ac03183fb22be00bc13943fb88460234108802b04c60eae82391a704a644d499b88bb23b208ec167833b85363d34662427383d6108c0319047212a02348d38211067601c420e82731fc625cc89a80ef054e276c1668afb1e9a0ebc4ef824113c60c5c4f0433b811a10fc46a4329805e008c1464063842200ac031802f00460ca4346869b05190ca627886610fc1018e0158211003613c421f841f1c1e1ce404387e100c60ca450483fa8653006c2789339099d0bb600d8e0e84231084211917b03d7010401541d1a4ea20b20d2c41f002105d621284230a3102de0eb846a814700e44fa402b884a10841718423233600ac4d08fe7091a1e5405185910b1a084420289730755028e212842105c6108c8cd802b091a26847f386a104a615e48da80a311c236f486d9167067238f4466889720d1028e21082e3084a108c8cd802b091a1e544d080a3095a1b243a391b504a60bb438e8329028227d489c89f10ef20b2a051c425236a10841718423233600ac246879513423f9c34686a10af22b7c0f587a717ce028c31a846705da149c1db84b10282060422389cf13d2184c09089d281471094211919b11c236f486d916702c60ce409d402b88420b8c2128423233602340ba91b5034a118c2da846108ba122424780b71fce00ac2ba83b71d36255c31b90db0e62028c0b192e5142e28743bc8a04805710940ba808d0846466c0d2846308c202dc21082e3091e122422e85b508ea10fc0158419030100ae21082e30d2e10948d986591a2200ac1d28ab6805710948278fe708420b8c211919b04a644e4146802b266d06960ba842508420b8c211919b011a1a5c0d2840d09fe0744296863508ce14442cb84cb0a52198c2d9833a8a5b10947f390db02c646d4211919b1b7a459c19c834f140914462128fe708420b8c211919b0c6a119c26584b102820eaa27fc42502ea0694206842105c6108c8cd80310b1e132c00e841b0519103621284230d4e466a0d2c42105c61a5c21284232336009c00b8d610b6606942c786a709950696212842323361a9c0d2417588420b8c212842323361aac2c8858d0b0e05d4206848f002e132a206c4250846466c8d882531fce10343ca842105c61a5c21284232336164486d858d011a46cc23a8489076e0f84688904f09d22adc89c8aed266d13a63a886110ed21e9c35e897510d63dba206c4251fce108c8cd85910b1a161c0ba842105c61a5c35584b1081a050420284cb09120edc68883e089971a5c4c984c6896325cc188801b1326045a206c4250846466c2c883ab884a436c0e8840c82eb10841718697084a436c211919b000a009c231802d02ea131c2258fe70aca13ec1d542a3a57e492c1898ae482831084171801b002e101208cc11915a22ab435b8a6e8233046453186b314d9046635c86b5155502e60a0802d115a14c473492d10c8202e431685e1102219ec1518d6102310f862c683e0893b12740c04485800e021c95a446b836e287a229c421084601048bd443f8ea6108421184690082114c8bd9047196e0e9c352843f0b2511a6212842108460b8c103919a88a71084211804122f61a5c00d898a887f18b45e143a78842108c8bd8697011a469c33b85b50b6e16cc2238769140207a426987f5063e23fc89a411997aa046473384031c25053633b82a704b2067a093c4ed14b102360a680410103020421082e281030534093808d09f213fc0c080810b1e18d428183a71c16109486d8027005a3f9c60381130757101420643a7884a0534093808d09f213fc0c080810b1e436c2c691b50a0615e42318461091a123c6198fe701460e9c3b6831f066a0c64474889320d10e9e0a68127011a13e427f818108c21c0420c4171928615c2051c425236211d43d38c6b1d7a0ddc1279167067233b2046c14d083e36540a68081084a0234349847b1fce111c24691b1156e44e412f844f003611d48da842522723f9c3fe8c9322ce00ae45d802b10ce1014021408d8d26053423d8081084a107c046844b08c2) (ReplayFast.packedGroup 6 0x1bc21284232336037401e8063007213ec2b18565267e190c8d88fe7080a044e00f89d88073037409d848d007103e63538f5a81bb108403782e281af1584782403d807a01bc21284230a76466a063cdcb1a3100f6210806f05c61094211919b005a356c06b80c7087200f206bc06f084a1084171842301ae466a01ec06f084a108c8cd802d007a33348da842105c6356c8d880c7078a4b7423a843b091e459c3408fe70666037201ec06f084a108417184232336356c8d890db007a11d42b0843b0872123c09d8fe7078a4b748b38681066203766cc8ced11961e9c9028d00807b108403782e3084a108c8cd8d5b08da00f409d40718d022804038876881af1fec09d40c7805a11b205fc0c7017e275205bc19b24e1028e6c8927080df01bc22940a18b7615da037c421014a01ba04bc301101a0ee468c407187722032037c4ef09e2108c8d3904702de01c421180a101ba1774093859f0bc213c482384ef234e139c037814909a600040518981130621dc4788097012a02dc34b814c816f13c42119047038201c405085dd024e167c27785e11f1646ac7a98f4f09ce01bc0a480b701ae044c2a480f8822729e45608abf0f920c3c55082951a89035e0378149159a2b0c310854902e902de2cf84231ea63d3c2aa80b7076e035a05bc59f08463d4c7a780f9158215cc05b40a3884646ac7a98f4f0842000433b86fb0df21fdc34b83b7029a035c05180b711de21dc04a855501f22aec55c862302e103e6313817481bb06840a140d788422b245668ac30ae218842a38942816f1f2418d831d024a0f3455c877d1589028e51b8a3f0a8e18840ba40a1884601c42e384f1208e3d4c7a784ef234e13b4037814909a6000433b9109014246ac2ed81270b3e028c45481cd036e47b40c98a37147e21dc1be862113021bec37c8547247217e42b98a3a8147000405140a1884644242e3904709a6000405080a390ea47b2050c3851152064a038d27100df14cc2108423008245ec02084c90ab20524269842309e213bc2768127234e411c07c8071234a02dc051913501ba3f8c00b84a100de008406b81a50b7e1212037c1270082108c0a48559099213c427784ed09a6469c8238071234a03e405b80a3226a03747f184a1002e0a9c089915f04b20eac1318a5d0b8a02840374113804a0bac44340a38b3e1a6c00e8383022612840f480a30b7e09ec06b8115110e0aac1ff800b0046074c0ff41138846044c8d340b7808205242ac84c909e213bc093842300e2469407c9047234e167c26980b71fc6037489a8383022716142118fe3208e144c84a811301de0cec4f689eb13ea27c430f83d30eee49ac48c858081bb108c1538cfb118221dc6848537212902de02084c909e213b40938423208e005c25080dd034a008c01080b721a903760ac812680e3010427884ef024e127c09a8d570b7a108c038915f0d3a072c14183aa81af035c06e8068826b132402084f109de108c82391a70a26134c7f1813503aa0cec2c290948677000421180ef019621ec437809502df0a84153822d226904d6093849f0292132402084f109da05641d38979026905662b98484826b108c7f18163025a411c88481cd036e28fc50f89f7026a05bc1b58a2881f301042788423029213242768127208e03e419d815921aa25e488481cd036e28fc50f8131026a075c4fb8a29212a0dac057816e816f42544bc9109039a02da194c41f0846096412f915f12063f8a0acc423208e04b41d391a50e3a0ca421184750942170c7f1815702b200a4017832b212a457c077825d10310ca6211812d074e46948238979221207340db8a2f148e1acc35b8a4914460e0c2e2832902ad0e9e21190470b3e1084358849f12f244240e681b7147e290c51786190b0625344918483090200d42a88553148e0d944e9433b8e520cec1f382a90d2e258219dc4c90b0a4ac207cc04109e2052426484ef09da049c2698573010e001c21191a70b3e144c3cc92b5234a11d425085c31fc6108c8238425067605e40db81cd01f228ec51f8a4313ee17bc30c81630ba20ed42c1433b884a108421187ff02c6283c5098a0d0c3217bc091c5d312a625142b840f98846411c7a98f4f221207340db8a3b147e290c4fb85ef024618640b18583128e241c1c2873701f2155c4dc40cd800203bc12e80cc866f27bc4f286b313e10c160028d4084e703bc12b80cc842311c43d4800b03ff23f40ff4149884202940a441e58ac2129a0a4c149079d053693a89608293139c276803903ca0cdc938413b80720cdc09d84ed03ca49c209dc15d0072117421c843b1ac216d423a8063084a04ec666858d07c2049c7f391b121b613a400fc25f04ba44e400f9166827700e422e833724e204ec01c845d08c210fc04686c1074904ee01c845d08c216d40468501030218dc927403980c6023421281490b66110c222860b0302269401c814d09e205746de83e10b1e46c48b391b521b60ce409d81191d7a2a5c54786b714c104ee2fe8de08147108c8d28263023233f411840398292182c2d981810c6e110c22289a5096a134c031843f011a15e41088dbd13421a8499f83e10b1e072c39a89cd0f4e49c42128677236e46cc8b38fe7236a436c19c813b0f0200e405189950f8e1bd2108c42508460534278919a829b05243058443088a269425a808d24e2))) (q (ReplayFast.packedGroup 6 0x45ec10a82cd0776032c0db9046819700e45198a470dda292a047c04d00de0c0c0638421084601048bd8039077a023c10a82cc811f20142108423008245ec0478039099e147c303408f80721084211804122f6031c03783bd077e013418182a1208e3d4c7a7802b084a000476e80890dc6343438182150a264a3c3949135052a0fc404790950cde001c00b81ab1fc607541f180ef240203240bb89e713de27d42ff81bf10f60d542a683c709be483449c821d05fe25ba047cd0d0d2603846ed8a0a81130ef495784ce80df010421180c7208e022403783bf0082108c026842122f600e43c891a7011e022e39084cc80df00e40374089809a031c01c928f0999013614d8421084601048bd8039009a217c01580c70112277401c8421084601048bd80c7009a411c42f8fe301de4b1c84a408981e64dda026c03900562a0c0208423018e411c210917b0112469c349804d104a1c4426683bf144e022c4ee830d0abe4ddc08a8017141501362108423008245ec01c82150862010421191350112469c8d280390056031c82391db22be4b1c84a82dd13ba03bc7f18025009902260208423018e411c210917b005600e43718089150e032c89a82a714e604fc67e40cb9b920bf2044c6e3007200ac54186ed01122a22063c8130842108c020917b018e032c2ee85d703021a5c2b99230818f00e42678421084601048bd801b00724b1c40880c70d2e063a063c421084601048bd88110c8a44d401c92c7003600ac06b844b0d1a469408c8329018e036447a8a5e82473f3c7f782591f8d04862c8815e8233006c50440f98a462c12047c039011e03e437786f3156103e601c8ab30de22b4a07bc385063503ce2af84cc81bb156c0c6408f80722a040f58a768113133c1d9829e81032c2c476406f8112279c4e9808f13b500ae2128421005645fc229802b807200ac0378081258e03cc55b8697088e48c407b84cd099e18bc2a28423212a3f8c89a904701de03e459c818113a6175c06e40f993d2198c2e18321139e277c090938f13a503ce01c84cd099e18bc29183b681bb06dc88440d7800e021c225408180de00ac04080170072112c04382fd0846217c20f8e0f114a008c58390d4818f005c01c818681031a5c00b8039258e1932037c02b02b900f615e871680570b3c01c8425017600f405f806f09160bf404080c7008203cc89c802b17e61a9c3ca84bf0e5a0464534878721b60e744ff8131149d0206245847b004e4d7c33d92da80df00f404080dd00de021c22082cf255a48aa037c081059e02ec01e80dd0d4e122401c80d7017e10940208fe712ce03e48b3825d0e5e1cb422f88cf024604943068ab71a221514037412580722994536842514e21c3437691b2824700e414689c7156d03e62128039078a00cc1268ea30a72094c19582cb22720edc55b40dd80721a5c22580050d4e11c206bc47b0cf63d6a040c03901021a5c23d4081859e00f406384610101032e01c84ce818f018c572843f011a02ec05f8041007210948d991671fce09745368a650dda1bc45388a5d037a19d205fc425084202948d8408188ba1cba015c02b01e60a3201ec2cf017600e421280412362031c84e803d000a00c40138033095a3f9c8b3825d05360a7c187808119fa1d3c32e855d05fa1cec14680bf14cd020621291b1059e107c065872b09ed00f616780c70d4e10948d8873500721fec01e80810e8a3d6c23881171fce11d4065825309ee048c00e92bd0809032e2128fe7059e007c4ec8f55080900f63fd8425059e031c35391b119fa37541518313062a090c321913917e617f401e40c78d4e00b429d89671abe02346e392be817700e4210868d10be123422582fd000a006c6ad8d4100c64cfc5728365014a01be2128fe72272459c29d8257007b10144ec4039884a108c33b84d300de03748cd803901ae00f42468d4104c21a8400286d90c1602ec167829b0a720a840c085bd15be072c3f8873504a646cc286819f025244e205dc06f084a108c8cd803d01ba00e46a080050db2182c350848d0f52436c3ed8fe704c2035c29c81810b7e2b7c3908163140500f601c842500de108c8cd80dd01f201bc21291b101ba031c28080cb017600f414681138d3631fa01ec039084a01bc01e84232336044c06e40bb80de109406e85010072108c8cd803d0176459c089c0f3078a14e40c140bb80de1094211919b01ba3f9c00f8a6d0d4e140406b8039007a42742fe81170226049489c813514ba476c05382cf01761cbc14f8a4f0a72066c0c18210826b17f4037842501ba140c8d9801b007a0a843778b8714e211a416941258d3619b2065c0dd018e140c06b85fd257d031e212806f1fce46c401c84232336037401e8b11080a044c12980cb0e6a0c4c6f08705024611d407980c70519048e35d88150085044e03784250846466c08980dc819700f4588803900de10144f580dd024a10e44f485a1087a10ec23a8425209e3f9c84e84232336134c210800104a6010c434887324e6024c2fd8135078a144c0c780cb13da187c0bf8122826b094c037842508ea3f9c01e8405008621ac466800109a6413c43882a11012459a092c03d162201bc20289ef084a46c401c84232336037407989e5066e1adc4ec828d06ee1a6c00e81e905221d84185823481af00e403784250846466c2ac80d68073) (q (ReplayFast.packedGroup 6 0x19488b8329067624544bd8a38854747e419d41df81e6019488881df2236445436f843f054644220efc43f2236442436f90b503bd10fe2148d94887b06fc46642ff8a3a0bfa21dc3151cca0cea000c001220d10e600085cc8863000440d44258002317a211c001107510860008b0e883f0004570441d800226b20f1c00103c5064600081908833000468e440d800233ba202c0010ec50656000819487f700046eb43f1800222721f3c0011c910f8e00086d687c3000478743d3800242821e7c00119b10f360009016878f000464643c5800247c21dfc00126e90ef600087ca877300046c643b5800221121d9c00110810eae00091fc874f0004426437d80022cda1aac00112d50cee000932c866f00048ee4329800219e218ac00124b5000e0008002861b000466843058002121a181c00124490bfe77f800d0eaa1a244a0881d0e8202cc31482e705ca0b644d986cf0b4e4b62175c6dd147103ce0008065222203cc88290f5222a0bac884847708aa315c490891710a2338425c8d9c85d7445488886c7222e1b7426a802b00f61154839891719e61e52079c0650eaa44443d7910521ea03cc88b82e305420a6c16782eb23b208fc19588ae85d71b74488897d14710b8e26a86dd116215b44e189cb0fea0c7c5f840f38f5e011c40280f30ada2fc423a831f0cce094c0dc4065a1f6019488c41ff8002095c36f88b880cb01940ff90f484231b7c10841ff800207fc88842d384ba04e2032ccb700c90ac600b802708dd013e000804e8557109c349868680cb019488c42a388ee172c6d0406580ca43ea13dc2a104e7180460b80e884c713540be424d8dbe1b7488f421184b205fa032c00100ca444487a81ffa2361b7c1998c0c83bf000433c892d20e614540be8ae909a6077a0f5c4d309ae077e81082c301d1074e23c8948839b0dec45e4193859e064a0dfc00110a1069626b8d9c832718a40dc880f0f4e1dfa032d119034a064c03290f4833f135c4724065a22243ec0cf8753100a1a443b8930300ca31341a541bd89ae36020d2d10521f6064c450911121ea0694000832b0d16442488b86dd09aa4cb409c925b0cf247e4129825723b224b42198fbf047e05f423a82cf20e61b4c5c5829b1e9a3cfc16641a58d121d4c402895107aa4c0c1a54193a232069487d9105222206f487a81bf032644540e5cd8b222d064e8858193221906fe023856d22120ac488a41bda20a43d40de81bf1601070600089a8837f00048889109222e1b7426a8333265a2a4409c867923f2142c1298257125a10cc7df817d08ea2e2c83941bda186011c2b68333222206f45488437122247643a08e410dd2094c1618c330c0106f626984d723aa40820d2d119116a274487a90fb2222067e88a911703270ccc36e818f84b204e20c6c2530c01061e3a086890fca1f7c657862883070b0c78f83a882ff0ccc09c40398c5200e461f41758d5232da0b8c56d008d05be0aa923d02b505761958cf082b3000459b932d14a2230c4ac856d18ee087a0a7cc73192505263558007001611c44c9858d098d050e8eb88bf059e481439f4141806218e209fc00106663474428831f119a30b4718413b88524b3a09cc00117b504d630885088263000464d41299b36499a092c2bd1069045634c8c7e81e71a7c34492b90eaa20143d782fb12a22fc436a874d092a0eb41b7879d103e05da06fc0011481036623b888a819b009c0c085c90926382a065c51309e5031e250849c817f16fc2dd8068817b15644e040b7816e0a7205dc1df00d1023e199833121c1023673b839d0f35022e67e872c80df07cc071406380024972026d315036500e631d813880570004429401f96521f02000c42100020b8c2128423233600e420f801f002e2c8c23d401f80de144c2128001009a427421082e30846466c01580391fce007c031808b017e02348b3828d019a1a6c63f904e811b000421284230836466a045c3051b2d007e21280011fce108c8cd806f08420b8c045801f017e02ec390933e811700042128423233601bc026842105c600ac52f872101b20b8499f89d922ce02fc0a0808b080901be00084250846466c026842105c600e40378005011a12240c3408d80021094211919b00721084171804d00de00146cb80bf11023f9c019916704ba1a9c015808d05361cbc52f830f154a4afc91f828c811b00ac21280010846466c01c842105c622047f3804d00de00146cb80bf0066459c20388cd10d6097416c81170116101402189d908ea018c782408b800200ac01c8425015a0a8415d91db227101be21280010846466c01c842105c622047f386a7213a00ac70592f10ff6356c046843f00c602fc927801f0c6e297c53388c910ba276466680bd073a293a026c42100020b8c21284232336107c016814f116e14ec17387950ff623b45a080e6800300e42108423008245ec026808f0002022c412400180de013406382950082108c8d3808f0606411c210917b0072133426782150a2618bc390928f226a0b341ff83bb019644242eb8001000e005c0d58fe303aa038484a80ef067627cc37689ee80031084211804122f600e40c481810002021c4c480d68003144c02680410846031c823802b083e000400881ab01be24344439095005e3f8c139915e8197023c0208423234e013401c84cd0e4201bc18180c70842) (ReplayFast.packedGroup 6 0x6bc7e3801701c2133426788490a4614cc2e3803b0302031c0358023032243020d7c0ef08fa097496283b281c30204060912d09ce00ec27684ef096243d405780a5226a41e411b801701c249c43a585db228e049c063833900d6008c86040e181020304896801709ce00ec2769029096243d405780a5226a41e403a842b046e144c2998127018e01ac01190c103ae0cc419c8c2b228e0b3c65680c5130d029605280c1810240a40579143096243d403a804118fa44d2057c081015e125483c40af810212c4053d0f50856112c1ac914681030304053821f01c244140608081043e030407080af2209038610f81af01c244220d7c42b18f2445451681ae81c349b406040a78bc23b7464b80a70961030610f80c1095a41ca060c21f097e12b40608467220903062158041221211cc63c8fbf222a004c060802310c20382060d11521720cc4060857f035d12fe258821f204241cc039842b089a109488c8359222906be88c8d2f055d03861578a2d2231029e1ca82a9048a038405381ae895b178464b839524d20aa2233c467196d127e12b8eec815f02bc003800b093d02be057805180a200a4256414f8642053a25cc11b19b512c676e82a9048a1c2c33444ad8a6e2bbc963449f810e282c11344038656341a06bc4f101ae100a241c51311f1120623c88da88cb171c21043cb86b2463210fc48108ca087a1a9c479133e243c95d421f89020d4c1e58483214e0c8412c8c7908ba087c84588bb003603ec079448387961204215807908960ff48e28321009e0f1421182a105360b3c1f88cad010e120a24ec35921d1120e11b82590246100c87244658c4a062624a846481a731bc6234081803613c44088189099e034c040448186a6120c240849d092a0c8424f84e320b9127e1998a3520b1127624a903d18f241620a7c259029d125634e8c6289270e9c44780470642479a244c047063e479a243c321090b0ccc20c448389020f2c80583fd20b1120603a828a88f71014623447388f2236c400447184ae300423c88d088db0e9c4478321078a4874153856d008e470a19cc57f06710f2e2158d54851706fc62342178d4a03ca035c06900d605b44d3828a817322b42ed83cb0a624b4401680b9042e11b21f9c3f91c060fca08cc01b09e219343f040d381a60462237c33107c511ae05780d7818e035a234c0170cdd03ee07d84678cf62b5400d84f10c96204207dc67b15aa48c440880fb1071119640985fd0a6e161449482e7257e2c4c398444b80f211321a9c3530d4e112a085c10b06a2193a22ec7fd2155114e03a844c8897112c1a9444d837e3542225c69d234a096435287fd2351111621e823c86a70d4c2158b008807008c58f435380820d4a19cc33907990d4e1a9842b07fa42546368ad70d0d0ff603c842486a701048d2424d80ba093435490fa85d301ec21242df80ee408a126d11100ba093487a82590d021a9488c83331c8204e446586dd240a445c1a9831c849b093402e90f705be0ba21a9c37b12a10d1e353805c85e312f425d8ec285d31aa487e42df8d4a28b488e42938d521a9c87c424d8d3a0172090c33b0642195c1aa40cf80ee407a032c44518010176090805d019e0192090c12100ca093487a82e105263b1c01285a904a60cac165429385c23d3414f83970802100c1ea82930495093609080652222112c16f911905e20d1c1269109062a4784839851505d10d1e1708c3f0c52495c6dd42e989b642e216fc40f00c909e640e82e107da261c2ae85aa842749544968352824332dc02e410182020d1c01789b7199a048431e8eb083d7216c91a41cb9af614820cfc38b04e1041613c8f1b09320f0c34587210da501760329111020a44140cf911500ba442423b8b3105d241ca02ec105220a01940cf91110eb2072c88d86df00ba10fc88b821300f601dc83981eb2041084e26a8a30839701940829105222200cc21492c917c241cc03d843f1e8a445a0cfc19f2222446c174907300f62cf20cfd1110eaa09b4839807b033e44240e587d7222d072e3aa9287001a3bfc16a83fd02ee0cfc4c8419f8d6234bc4a0417d86420b7a0a8c4770ca50416032911102fa446488290f5222a067c88d86df0652245408291171b16294c6e6910920423efc214803302a2227a082d11522361b7c1949255220a072c8848477020a113485c821320e50d0e26b8dfa83971b7c3b9839320e5067e1a191090396103c6409073033e40821a1c03313a2445c36e877308a50b7e1aa837d240a230c44d41eb85be07aa109c02f05be0d0c7a68212872701ec01542f980f6168a0f5cae500660e4c37f8bf882fb0194888845d08964414884911b0dbe148449681eb222e13540be41eba2361b7c8848521125a07ac0bec40f02f90bc601782f905c21e3c1788f0a88c7495426d4461837e23ba22ec065222222d4882910908c211720bec17d20e511868848065222209b4839851503d60b8478d8d831f7d117e4d7852088bb445c22e8515081e41ca22ec26d20e601ec2f84453a0e601ec5d6444b8836019603290fa88930c841e240f3a3b2478440e823d04760cac16783f31a7a1cca032c0f3084e01943a88472888b478418a40bf817e02ea221c2a10789040e0df810288830c8409841df8dbe10ea079d10501e644440ef824d088243d421d91148883444407981df049a))))) (q (q (q (ReplayFast.packedGroup 6 0xaf41378099253d12fe2428e41063e272225dc333024912e636e86df229912c636e86e70d0d125636e86df21e10b6e36e86df23a509c60bb82db04e1124e77384328907007431c4473885226621e6c86f07650c0619583cc84c71a4413141af80e606ba0a4c08702910226180808880e319ec03841a98d1206a2236c693141511ae2b48b40812f184404b4467800a2f8a1ccc69112c903ee00d80fa820b1a8c08242c980ee0e6207fc0ff05910eee1dd933484b7021c40140a78432029a02dc68d13f100de21483c90b221eac2d6805b0b8600da0f7c4d71b41026e05381ef00ae41e403d802b0dba286c8a240578d4e10a445b853b0f2a0b9c016872f01ce0a6c2b3805701364dda0f7c0a703de44b489a806b04b624a483c851512023b0c8a284d72205096e1ca824d00fa05420f7c0a7226a029c77887c308ce451c199846b20f2145403d8333074e121495d86f70be6481443f88cd0af64844720825b0d7207bc3bf446b84aa029c0358929055e0e547e3824d1b3201f421e4467885a109c12a80a7195a359c36e83150652085c37b825d20f20abc7e34255814e01ac89c8255014e31c403e81bf119a23bc043800f014e32b4225c6bf228d0956096811d014e112c83c807b04a9112e09693410239111e0f98f351839110e03e828a87e7021c1f944198642040a0a1c2570642050c649420986561eac02d8208882b004c0838bf487371b74529437386660dca1c3c4bd0976360a197c04707a215b420a431983ce462a17fc7490599087e0018917078a087c21142e3837e2002157c42716550ab603a903a814f029c142c2e712520a6c124c37b054232f2110c28515c5038632487a31355029e03580a7049a038411082ad02360c8415783310632239c1248244855f247483742ad844201ac053824d01c2046c043800f20da0c8419882a9055e0b3c8558cc31aa5095615482cf07e1060603d80732075038603580a7049a060407082548303060403580a7049a0bfc156807b05c6138c1c342ff80d6029c12681810d1a109c17f832f00f60abc1c3c4270552111c1678ff307e2336c874432f8d1a109c03582af23690b8e37b88cd05c50386070818085ff0b8c4659205064237b2171c333189d0606110818100d6029c12682558552091416782a123b6429a0c0c255044201ac053824d05c606046d5908d110a29520c0c22100d6401c03b800314aa42340c082fe85c701ac053824d065e09146d582a1215228b417190aa865f0914150900b00ee112212ac22100d64272110c06b014e09342218221055a01ec03f87c30dee23bc1908254855b24748d84221844201ac053844b0499095600183c50846106418d8a5504aa0cbc1cd82ad0a1e0e1a110c06b014e093419082a9048a0b3c1508221117622fc8ec92050d7e46d43aa823f04760cac129869f03b21ebc579444380d6029c126844308971bdc225444380d6029c1268321209e01cc2218244889723041908c110441111e12282a108610ff621384b884c7011c4028c330e19060e1ca93450551035e2818f550586060c155871b0e21029e03580a70672098c03e83fd01ad10de35382b087fb01ac053833904c61bdc62343f38d4e433a131c263029e427a131c087001e01e4656826287cb32b48da43398fc6029a17fc487211d09ee40e86a507ca261a133c85711e21afa131c425090e46ea079c1d71969034e27a864f02ed029e0bc806b014e381c069909d0a9e0e9c1da89171306481413190ab0eaa1a940798259214e1cf4845818105d642a2131d09d242229541bd80b92151084e1098328848318043f889a706ee3bfc0bb84f5104618a2113c6dd04c5087e129827a815b23240564207856a05da0c8c693088d034e06980a683031a7c3aa868903010626346844683030bfc15740a780d6381c05390951142035e21290a6814f01ac70380a70302064403582070dee0ff446091a50312035c6494191832222848d386dd077e1bdc48b8983119a23bc3a986bf235228e49a3917a832322848cd4181814e060450d8190840f10948d8419187fa46920c0c68903020efc48b91d5008e134c281856d086e45ea0c4c429197d06064a08187075105c61bd8bf6818f05c421a40a7818e029c0358081040e01ac8d381e7233503862138d54818f01ac0408a1b018d035e11b82570245031e2499046818311d402140b98ea62542053c06b0102029c05c903d22fe462c1d9886f23dd02e60538a1b22f502be30087cf0fe1029e053806b010206fc1d98003118247e4057904f06421094649804f078a41641298fa905421a84013835f04e6416a057c06b010210a4212889108d9029e03580810766223419083c5208e4874153856d008e469a040c07d00f23b62035c06b0c4a0624040806b20f212b487a8079014e450c0209135015e44b427888111092144c29980b901ae038205cc06b010202bc8968041226a12b487a90792182090419c83f3228d02be0408041226a029c8a184ad21ea41e403c80af09061332057c081008244d425690f520f201e4053914308ee099a053c08120f212b4053406b810240a425890f500ea02bc8a180c1225a01ac05c9135018e133442485130a6a11ac070cadd1f8d031e0358081018244b42778227014b0084028406b8102030489680af228612c487a902900ea08dc83c80a5226a) (q (ReplayFast.packedGroup 6 0xcc02b841b22a6420403d88a1167a45d20cfc7410a4e03a2082c6a10d6234dc5d686e68067041402b90a700f600cc05380df238d04160198057020a029c174818383fe42b2082c4b301e23fbc1748fb0806700cc03d841b030500ce019802b0dbe067c0824033896603c4357803305c20a3c2d48bf906560c2c14c820986f6142a0f4c4b301e2106c7e741bb9f9e029c7fa4195a2e20c0c8e4417383e605ca0c1c0572101009e0df88ef09a20f1200fc0730849004600f8027085203c48888011002a0654247869b03d20bf43058182832b004400f80f12222065400a8473010e1d6408d90cb00a60f3c8c186db07e6461a0cac011043203c423980870eb206ea008c195052603c4013842922fe44e43ac889f0022413c15891b5041246c43ed84990b22436c19889bf0595082612c8c7b0596082486d42b186420ccc3fe8df11996094c8d882a7093218048d9429381e2106c8b3418380a631fc0c141e185260172078c19501e1060e286866b0aca0782078c0270852060c3ac8b35004e10a40c18759113e0ac407883190dbe1b7471d905f238e472c03b8321043d0c661948057040606fa078c0270852060c3ac889f056203c418c86df1c76417c03b842486330e4c1be88c300ae2cb483c42b181e2060c3ac802708522cd4450817c83070c640c180f106720864158918f02361b7c23790cc867303c41a183550f1a009c214912d23121f6c24c83210b2243341f3807b00ee422c19c903c86ab0c64078835f0dbe0d548998e1b188e1bdc848435f86be2a2c81e435f830603c4214851b046e44b40d48440868703c418c834286ab1b7c29c4343a25a077c8c7431991ba03c40c180270852021c59a80a7010e009c214889f204a09141ca82a11ace19f436e84d9077a258c42542b1804e10a459a912c8307007c882410186a20a7a078c319083604041a18183004e10a43ac889f206a45bc03b84d70d420f0c28980f122ea1b7c4824183804e10a43ac889f206a004400a9127073645c40c182b122e9060e21481828687106c00f90fa86732fec44f43198836454a158c6df0241040602b810084e3106c893410182021b7420d8fa48203009c2148087113e080c33d81010a26382c23a841b22a640d47a28329122a09c2080c0270852021c44f802702021b8c8048ae91915040633d8329020224b481e817b191509c69208c8a840701ec03b900a83774544419912a80ab1b6c8de401f80aa007c21b405580aa009c214917f0eb2007c0dd8b35227106ee0dd91670852029c8db80571c0e142494691b48377009c41987b12272381c0dd401f80aa007c8b382031b9e029c8db86db1b71080e02a8057078e427200fc0550d4e080c00f913884071ec47038027037716a414782e10656094c0df81cc80ab01540cac6a70d2e0ac2082c6df0dba04120bec09b014e450a02ac05700a904168b891c30136472a080c3291e8a0d0c82d405580aa04ec02a801508520414080819502fa0c7c35381bb0dbe080c0cf8333132e4732101c125033d06ee3ac802708520d541be8131240a03dc0cf83331a4a227c82e419f943645d20cac6a7085221f436f86dd132e472a0bec695131d0416080805522a6422c03e8429020a463435581952316191c9b5918f0dbe05f20cac07d0dba329c9b5817d231d041603e8333024a0c62080c4f700ab065402a841b00fa05e40cf9365224e41e48a48e3b020243042848105228d067e0cf8b3f0d56009c21490ad077e0d7c9b391ca833f2cfc0cf41a991a6080c863419f80fa45d424391cc832b01549b5841b00fa463c84591530dbe14248c6817d82024334082c6e51999040603e833109d103361c8819e80ab05f43aa86ab00fa009c21480cd0fb60f0c94385790b22144c082853b020241e48a290c1224e1b7426a81d70662015426141018a760ce48b89081077e0d7a066c17d0f1a05e40138429032a450c04d9127020232b46758765019a0dec403846507e906560be878d0d5605e40138429014e32b4675881d0eca03341bd880707ea171c0dd853b210206548638591124e06a48b841bb8d5625c40cfc2e1033d05f6450854502fa01f401382712286026c89386af03763d148a2427180fa10a435387531bba029c3ac80271e8a45c44a7878f04e2102c6ea889f1eea16a4170828f0716416c289832b04a6167426b81cd0b8e24b4260417d8a7606ec29d86af225a009c8c586dd02f91516353802708521d4c34385450d4e10a43a98ddd0d4e01f42a485471e8a439a2a3c3350a8d15267a291c88a8f1a9c21486870a8e1b7425881692152026c7d286f705c20a3c12981cc8a8f0df403e8f45077e42a22a2d08b1552322a2a0c6f720f114ee8a980a7225914e68cc91951be244ca29ac1bf118233ea0e4cf33074d033e03e80ce836307240d8453180ee079a297c25d00c50b7e03e82de8a5b006464240b3987e217405943e38db60f8a294d2b103fa0f7c3d24509870a1422293c1350e1d148687186db21bd0fee03983fa8a3f415c36d90528a331b6c8c145118fa61dfa287c32b0a17118418e450988c248420e6c8c111de08740e6831c8a030c8407b44ffa40a0d5227dd07f014e41da27bcb29106513ce19981391ade04c21bfc33306fd13a60eb83850b9e22aa265c2670001132637b8d5083bb08cc0ee8234898f1b7436f91968133) (ReplayFast.packedGroup 6 0x427482783fb21b50f0e03d807720190efe0c0908882031eb408040d99f4e03647f543bda3724144445909e875707cc014815484f7261c13d8cfc874b10bc0584389876a476425f43619fda46ec0d7905486ab13d4399431986aa1b7436f91ae80ab01548dc41b5836a0c62045c4f501160a6a024c04905350ab61568fae86bf30fc31d862886b3470436d91be86ab467c36d91a2868b14cc27a8730862f0a7c159838f02ed06c620481b085ef008420a414b8236052a091c2ab0245035e34980d685d3009427d41198a4a046211cc021047100ce10c803285ab0aac89342b589660042155c40f0049083e107933c84f30bdc3a14169a0f205a4131d13503ff01040ff42279b5a14a20b4c025224e05a43a9806b2272145403d817d0e7a44b42cd806b227205f40bfc68b100a1d0438782c304c609020b4d127056a44b40b491391c76145403d85f1087245148a1817f044e1f420bfc07b0a2a17c48a2843922861d0423a82fb0c02451c129817e82d30ad4896914902d248b48a383331a0e20d415582c307c645120b4cc8904f205a215ac4270d2e0ad489c89af119a23bc946844a856b1a5c91691470666341c92a82b508ea3384289881105550ad634b87e105571014814414783a2051a14cc3891cc109e636d8058831b128c0c642518a2a03c2113c4d309ae03a4161902883a314cc3a08689037218042e085ed082636bc5864147a4e23ba4059412b987e18a429981d081e701e428440c7892a1482062cc35068900e693884cd028e139c1d24025856a41e418b82b509fa009401c80c51c7644e403d8515000610e41478d8f125e450c01785c726ca089c860812b228a451c16a8358804b031c18b82b500721aa414782e11f0e00bc012829f06f643047e38479019a451c079835f071e40a41aa888b05aa4512079c42121ea171c30d8c38819b15fc32a8e1e818f0c5c15a8039018a0a3c012914922863f1c02c83530db601cc8a28c81205100e615a8039225903160628d55001a0a3a062cf07018a00e418b82b505320efc48b912d019a450c23b80c6819b44e44809144818b10ac01c8317056a1aa40e78f07051e00bc17080cd04f209441a180c51af23dd403c8513055603cc8a342aba1760d4c7db425185c20a7c35487e50fd21cb49b185aa83434afc7ba403985d200e20bac4b922821b6c89e4039807205d40d08317056a44e471d845e80730ad41de81751f8e40a418b851500f612cc15a86a908a20eac0788add12560b3c8a18361228a0aac61f8629007218ec128853f000a126a1dec2b502ea44e418b82b5078601cc816828f077a0014902866f20561b6c44443c3862e4b2c47783bd8d520a3c17080050cde3e1c79d829f059a0dec4d388f306390e6e83586df20e10d8628a817a86b31aa469c82e106b10d7e35482e11f0e17f41acc29f071e0d5619f8aff02ed0d1e46c8ff48493092414f434588f2248448b8b2085571aa4155434388564a0a19cc4b706890cd67fd847923290c66839807520150c5e15a841b22690c0e1f5819e85fb010400842f598820a7a176c4d919a50ba6012828e85a325b45848be4856b0c8415a42cb80f2009a147c2e11e7616a414782d1053d0ad61708f3b054220fc65441a1885613c4408811912060bb415a84cf08ce06846dd42b5885613c4408811912060bb426784670c5e4b5a158c47f10d62454021808323ed0ab62028fa681fb03f44c2420b8b92255a08cc087023106d6039878a819b1aa417080cd053d032606481b5012106c62ec820b0361036e3a98047100a036c1db42998d520172149c07d055902ae30280aa826f058c09b83a684e30dec0814239820e004c033420d88ee11e47f441b5836a47fa0ffc02d227107a619882d2839b18242f141c98b7a1e6a0ddc4631aa106562af85168327137443c4189856a0a6a056c01b0a060d8416180ad1ea903c603980f0830701cc965414b938a111a095d2cb11de387c19a857f06f6435c0e440f181de33741da40df800e2492065c47d01963382031c413099900de0028d0d15ea12bc17a402d8066018c0169147041a00cc0169147096603c47e380df228605f412e91491c760ca409c892d06624304666851307ee0d1c01b8540805b12cc07880331f8e037c031812b0c7e132483c802d11da40a403b844c82570ccc259914302fa097471d813880c700cc031805720f1018e019912d085212cc0788fc701be018c03d80030dee23344cd83590066451c1998e4114aa08fc12981932289018e259914302fa097423f8e3b00c600ac4a482cf00ee04168a28f552051037e1388033806604ac25980f100ae037c7d8825709c6117206fc12b00f60b8c03d8237096603c406f81ba806704ac0198057014e12cc078810503063ec2082c0a7046e1a84358842900f61bdc46088cd0312095c72081e1102e087415081cd06620c5c24e8031020a1b7c2588751239904163508e05020a134c26a814b01d21d440ca41cd919a08e416781cc83c310a41e5418980f608dc25980f103762cf47ec412b80661a840f481ff091a015c20d908100f60e9c0c4889522ea1b7c095851304c223842bc90c7041a234c8344189914200ca095c1e900f600cc0ff863f091a12cc22880030766363c497888d0b8e4be42698d970312006c2b6903506421074095921d03aa06d40d681e083ff))) (q (ReplayFast.packedGroup 6 0x24214806f0d4201340e7826f0702120c04c40bd8d320c94140822e816716bc832405ba51a3f72026c1150012013402b8202809b002403780b300b6000c350869908524b3452a8759037e23bc4ce892f20b6472c26b86df07f6131426191170a260134873922325ce04048e4405b801201bc05980bd000e016c350869908524b3426381bf11de000c4ce892f207a462c8c780cf09b205ec02684c50a2643340f092e702030ccc9088579200902f602d813f03c102ce004806f00b600440f485a31fb1016e00e8a07091a05046cb85730d82016c2cb80bd04c101be037826f020201bc15e829d05360dec167921b01650406080806f001210fc22691c4820301bc0048011057a10fc14d82cf080e11347f9406f822a00240088101033e114403b82b520b201dc03d8031027601bc02b900e80df01dc36e82d3065214bc1998915059e0fcc16f8dcd176e01bc0b990410abe4ddc121419f833e002410b813b0419085e0df88cd0012079c4af813b239107a636e86df194e3ffa080c00908a207a403b82b50202015c1e14101a0b61b7408041e9826e07a4106c1bf06521b7422691ce83d304dc0cf825d03ce11141dc833321dd067e0048011194e00ac36e86df1ffd04de09d8008820307a480d40cd80321a6415d852d0cda0c9c6e58311178d002608a8009233604dc06684410012040436e91a6820300245459046819b0024823807700561b7c8d54009819a04043a986991c6a00246e282291d5e034a092c4dd0799040609b80cd0882085c0cf904f020201d409291108203153c0df8917119a23bc35f833b041a09fc08082b909ea09ec8da420d841a17d482784dd23650496154904f236246cc17384771116427206cc4090522062a066c217026e067c14980cd01b2444403a904e81b3026434e8699083e0bac004801505da0ccc41a82b9044a08ac18b87bd0745033634c80cd057a04940298bdd0666002400a928d06c103360669111039a01d45ee89290a3e0ae40e0839720aa10041e540cd8d320bac06683cf062e0c948fd82ed0382036439240cd8d322f74173892905720dec18b832523f6083417680cd0382031c0f9c1f303290bb68df905505b60ef47f642eb8d321d44352851d079e0c5c19b894a85271a64176854f037e245c46688ef0d7e0a4c19d841f05d6415416d845c85d71a64175433b8d32002400a928d1fda46fc48490548527153c48b89690a3e015467a91b2842f04dc0cf82168093005402442178676085c149818122224d0484442178d3206fc1da88cd11de1afc8c2928d042e002412982291f32370c069433b8d320cec15e82ed17ba0efa19dc69907d625a41498181222242245ee82b9062e0c948fd8fd706761a7420f87bd050200241d1c4470daa1b4433185bb07461db219dd18103820cec352918485d74a34201842e833f0bac34c812506660bb4059c2bd17ba0fcc02980090b5d026615e86990e8203a40cf80990cba158417d80b288830af42208046885f1a1400486830d321ebc6e292fb0f3a238c4a54337864a1ecc78b42eb826e1a64175905b00ee06fc46688ef2316135c64391c30d3a1afc8e48751251a1ebc217851d25f60dec6e28af685d714c422b86dd1b160ca419b81c120b224544ae82eb20b9115e09b903c883f37141e78316826f0074029841f026e46ca20fc137003a014c20f437f8d320dfa20fc01d084e1a6482d8077027e4a348e4413788ae04dc822801d084e1a6420f909300e604fc94691a0883f1b8c00e84270d324a3417391a1027e070403a841f0631115e09b8531208d04de22b8137209d08a615989a70461040634c8231046a094c18f87d50452396a024c1ed04fe012415c810088af14c422b4049809208d222bc4270d324a3422b427f84fe370a22bc6dd003a1a64279905c883f0aa488843f183da005414d829d241619cc11a43e586ea08ba1f1c6db038102960528456879b01d41e6922e87a73ff40d790b2879342dc0d79000871341140088fa685db0af4176831f045e094c47d829a856b411c15a8fa885db0af49a88102852f1c941e480c6826f0074213813700ea01cc888909d0792436c20f934107c504de34d842712d20e241f283e2809b0cc41e983f1026e0dec16781d5052e0ae402640cfa2fe44148c5903d231e033c17641dd8d32007468c92b703ba0ddc78b445f9f7e1204884445d86fa00ac69280772221112e7d584051f650cee1be833b062a215c4ac844a880f10f420341db820e008417780e303ee2f1a0a4c3770c7e076c0a4819c8897478406544478d3a12a455a4127889e4ad42508126839320140e480468883027c1e84437a37a48b48e8442f8d3e1d440df88ef02060c7418f832b0f76263445143f5904209e20e4c6a507ea20743019317039215da210c4ef0429030e8799121079242da04fc09f0185107612e82b0882b094c18f822e87f7173c9874335866a49c21dec2a312110cd62ee80b281b30c641f5833516620ef428f81af01b10fde2668d450ac61cc21f9c07b00ee40421f5c4c707d314648c343e7a0be1b6c82d43e38dba1b6c8db4359a2361b6c88b431789ea0c5a16dc2db06b10f3e15c8c1a86c30d8485141cd81020b2488841b387d206cc0d5882b0399065654c81950af90c5e18b829a866b083423b86df06690f2e27a86a510520d5462c872c878f) (q (ReplayFast.packedGroup 6 0x45cc353915f218e0c1c0109175028217cc840414185ce24a4154837b21f6387c03e846080431a9c09186a50d520c1c86380fb22ce1a748b7917322be007c36f800106b6072c194882f08fa420492a90fb1f9e0b9c49482af0042136c0d18e0081f71aa4091801f01f640d434e916f0d4e457c093908102b2052c15082a7053605048b84159a10201cc8af8469259645c446082a7162d052e7e78bf3126904e600b846c824704e4004813f024504e634e86a5003e048c07d813902964164190848500e6049c853414b8d3a1a9400f812301f637c409c41418e4e343209cd1c520ba09642128c7b160601cc03a90e906f642ac0a5911882470024352869d024647148a391b5014e077c8e641238d3a048c0538df1238e132c8d841238012450c04d8e3b0381007e35281390012048c0a0912d231a029c8c7801f042245fa00fc12302720504004912d014e463c00f918b0db610ea00fc12302720504004912d024e422c07e801f20790506091869d2311048e34e86a50282471409c8a2d0245050609181390d4a1a9c0b98159014e10ec0bd8455028105ee8d586df233505064bb891704b211dc0d284350d7a46d42b6877b117605020b9c6a50d4e04e4091815918f2315c09384052129056605381592356411c22a837d00021b6c8cd80fd234d056612c86810cf611dc0ac8c7908ee09643af84550ada248448b8977269a1af40a091b50ef622ea091c13900121a9c352869d0d0644d40b4914308ee05cc04d817b2052048c9a5409b801201ac04d913882f704e4004869d228605a43539135024e44e471d81ee82e71a9409c8009228e1a748a181690d4e44d47e382a51222235c26992c7227205f471d8314824700248a3914302d244d412a914902f6094c12e8173024505ee004836318e20ccc7208385244105ce00580070eb62e2c2e181e5094e3aa433289fd032e35c20a0cc5b04b20c7c35e87a7140104fe0938168821314dc084413982721aa4353915f22a61a748b784770d02049c8408059044601cc03c903521f603f45e9813ba2e21b6c8ba412785ce24a409380510a6e16143c48021182904e6354915322ce1aa4353915f0d3a45bc23b8b312102362c8b88bdd058606f481a413785361cc418783f6824f014496385370b0a0b9c5ee8c6300421f9c39880e70e0a15aa05dc66b0ab602ea080c30b05ed037681a81832101036e817807320f50366818807320f9035661f82ff0e5d033e0e190f4817b1d0461f86291086037417d4099800624843a082fb03b211d41298ce1248a1f52044c3b11861016e18a813923c24764129823f17160b3c23a8d88809b0bbc1ec857c801304540048041009a0af414e829b0d320224004804d017a0af414e869900b6094c0c5822f10c60c9418b405b809a0af406c80090d320fc402d8835066608b4067829b059e08ec46681bf089602648308073215d026615884812095016e004804d057a08b434c83f1046e02f406c80cf09d60a6c14e83d7059e0e0420b809905ae34e40bb8325045e094c1ba83690bd620d411d833306e62334876805b1f79033e41a8333231902f615e822d053a0a6c1cc84e506120c943394089817a01c616c81ea80b710740df404d80120104004805b009a036425690472352114c884404d809a0364004805b095a01c48e48453222d01c634c800900e2036402684dd011201d41e6844d06a60a841f88ff281130364038800900b612b488c8d51089a117c02481b4809b0364004805b095a1a6402a804c80e30024038805b095a02246a880d52079022603880d92319016e0448009019e3544202805b01b21a6402a87230381033e02d80d92351022602d80d9209641241f1904c80b70364067805b0112036c6a8911306b2070206dc0090d32472402a80db0db6473206dc1b512d1022602d80cf001201c406c80db1aa2101434c8055011219c402c90a681b7016c067807101b2002434c805501120f3c18b832523f6036c1e991ce81b70024259869901b610dc7fc86db0779036e02c86db0791016e06780d900e2016c8c68d5101ab1034882405b819e036400480710d32015404483cf062e0c948fd805b1aa21014845405b801210ac34c9193211e06bc02d40cf81b20f9c0e0905c812f0a841f8408b80ea35da038c009046e036401c8753045a0ae4159821509da139c00e869901a60c946e183770ede15cc1db80f901a901360da844d20b900e611682b9042a13b4273801d007237140674039842a025c11682b909da139c34c804d0d0200e429980f9076e05341c1876d064a022a026c22d042a139c67e804d057213b421586990d0e0774192819d11c60d141db807081b3002434c922c81131a7434c841f079e0c5c00a83250f7a0a0405e84470daa022492640cf91c61a741aa853301f20edc3cc40498d32012204cc29b147a0b5c06c406f86a203aa02ac0510b0a14dc49482e703da0d5c1fb404d845a0ae410a84e7003a1a6413f88e3068a0edc09340318722036a004c09909760454004804d013200c4350869908524b3402b844d04ce0df428f80730e4900c60048ca7013200c408a8333009a002400880571a0e11340e082ad07d2015420e851e8063007404c803105760dfa018c01d019e002401880990852015c037844c819f00240268057078d02660268137236901be39c81cc809b) (ReplayFast.packedGroup 6 0x124075cc21055501260758017027603f400ac145027203ac00b90351f9e012400a915301460104095908122be45bc0398c7c828b03ac09c8017027504e600b82ab022f13847718f3b05c2035c14f865d0a660c8c0d040f39dc60aaa00ac01504e903b6843847b2071035e15586a91e760b8414f832301ae49d447189b5105903ae00480a301da1b6c0798169002e045c14580eb07cd045e08b81390012028c07686db01e605a421580170516439c28d8144827300240518138828b0d6403c90a88273303c0b440f38012028c0b4814f002e002408b812b01e6028c12381391aa2471209cc405214d04de26687050e5d04ae0958827026e0a7c7a680a4825704ac09b8287028d04de172868913460b04038829c81e7010407e9047026e03b400480a301fa045c1238169002e31e4805905920ba04e40799020827304ac1728d39066a268c14381d0826f03f408b8049207904d607c84cc822f00240518169002e045c62b83471f6203f42028fa8822f03b436d8009014604d440985fd022e04dc7f88bc510a904de07e8ff6826b00240518fb1021201cc7d441098012028c145816881db005c7fa80090146005c0b48c0f21d600240518169002e0a2c21590ad00e601e482f851b223503ae03990a8814b18a41ed89a3050e0292051c0a3050a005c71d40bd8c5202f41ed8032814b06e43db803280d701ac81340a3802e0144052892905ce14dc7a68109072e07e405140dd8dbe3f52035c1b700ea0ecc182886f03aa024407680e2802f01ac155806b002e10ac35489968173138405c406b802e01ac2158001132d035e94e813680d7005c03580d7053a09141bd8bdd02d243ec20c80792101035e150801700d6049c256816901a343ec8408079089101ae004806a817f10ac0124049827211a200bc0bf002e012400a827e809302fc024801700123f3436e8fd3057a09bc34a9213003a110205fc017017e3e3c57b40cfa1fe1b7488840bf802e0e2c04f82b3127d012600b84e1009202e604f838c8093005c024826b0d523cec1708f0704960aec14f832b039a082204fc38b0f450126207801700122f7415e80491f9a1b747e9401781ba005c0538027013644ea00bc0d1002e109c012c001039d005e06e802501a2005c3aa81c8802f0aac00b80111dfe00043a98805008e1a4405c81cf0722268c981809f1eaa47541738505019e05b42bb409f900a1a443a993030002073c00680b9072214747428047013e0f4474f82951b2602fc39987eb0c5e4dea05fc8210e3a169406b80eb02be0b7405f40d78e12059c0a2401785520e546d58753100a011c34880170fda027c38f8e9e81a3009415580d7002203441268135088645aa09ac6dd06420b2c00f907e81a30aa417380d1026a1b748b34135a2d6458c03d8d62804b0aac7e08285004a3f3436e8fd301ba3f447d68a1b026a3f240a0c001196d04d603d81511f95037606e8123814e03a6013913881bb03a406e817f050a035a074c0dd02fe05a405380e901f71b748b840e9814e459a06ec26d0049035e89486dd2249034684286dd20fd033e006800f02de166418390c71bee2a4c061ca11025e295a059c91504e500c601380a7001205a417382a9019d009e01380310012029c13140318012009c05386dd228a00c4013404f830e1cf2018c009014e05a417382a921ea01f4018804f0482125c61f404f8012450a018c0a70135009e01386dd0dbe472a013c04f004e00c202acd8718ad00ce1af882d0c51009e36f8009004e05a40198bdd05ce24a40de807709ae0b048a585f50c5211d41ed80ae804f0c8436f8009004e0e1c03d807d00ee0bc4019801f1f6a42c483a90130e8234e441b8f5509ea0ccc14381d9216d00ce0b48da72059009e004802702d209c449440318066013c36f84b3001244dc1908055084a087c018405580f601dc84d8da72099013e01986df0966002402a9137063245f419080b3084a013c2118031031a3f92059c07b00fa01dc84d910f01a2413202ac6dd0dbe12cc02a807b00fa01dc25e80d701660ccc0618009106a20dc1508cf12059030e2139063223e06ec00d829681671b7436f80b309c6474a059c6df084e02cc213801b106e0cc42d780c281af0fac8488da72085015636f84b3001211341d9920d00aa44cc1f58321084a324c02783c5020646541298fdf05420dec3448601246a03a41d484a5026901561d9920d0dbe12cc00484e3229e0b6c19084251926013c8e882532002128c3004033806600ee00481fe806346b436f919c804301cc80a401f925237e45ee4017808e15d4402857304f20fd42ef8a20800714cc2ee927080031aa4091801f002e0b5400e800100a645c4353915f0cf631fc81a86a50d02000c02a853122cd000e81a908101ba01cc19481e70db6459c5e9917480031aa409190fb0cf6005c16a8c7f206a007c0009167045a085415084d3079900063548123002e0b5400f867b18fe40d403a80030766079c000888d22e245d42448288802f048c35480fb22ce1a748b786a722be007c33d802122ea1b7c00088f1002e00c484040178a2a084c57880171f9d00c60b8892880430a1409186a9004203ec8b3869d22de1a9c8af801f210201ec28a81e715ba4aec8b88fcf08ea035c1cf8eff002e008c01d80311346059c034402182461aa407d91670d4a)))) (q (q (ReplayFast.packedGroup 6 0x101481840c181ae0aac076803301460a8402a80150586018c10e88c100820304078815d0179030617280a3052a005469c803300060a84008805500c6087445d8867058603b401a82b70222035c15580f9051a030405740f9802a2c643e687d316362c74383814c81e30044078848120fa03bc81840f1a0f603bc81740c9882604d2031c01100aa00cc06b82ab04be095c129800322de005434487410c022ad40e885c100c5031e05182a10022015410e88bb23b22304019804101da035c15580152136421c240823d21220cac05ec11b1a1a13bc9b8866f0a46175c00280f919ae064425a8af8816b127c0084033814600cc008805504ae0a846ac88bb23b202d411d405581ae0152019c0d70066015607681688067035c15580a30542046c00a80c7058603b404c80551d121b7c05e829f071e0f140088015063e00cc29a9176817b004400a82c3207203bc69c82a1059e13d414a80bd043a33ec12980b322ed02f603988bb1182492443b80c880ab035c15580c701da0264051801505860152019c033187e02f421f89b281db028c00a82c3002200d417381f2818f004406b82ab01460a8400a86e3018e0b0c15482e720660ba4039830d0a6a134c8b486e70e823a7a063c0d70556028c00a8a1b00220a8400a80c705860aa417382cf1d1203b429a916081db3a240df88c119f6420c1289036818f05fc00a40a381e2035c06380a3053603b41738011006a005407e804102d20a741bd82ab02120c8418d828b160623bc06c84810279042614e837b002a1a243a0869d0f7a1b441298b0281470a6c17380d702d20b3c051801081db005434984ef11ee3432063c0d705360b9c16780c70022028c0b440c781ae0a6c14e837b018e1b7c173816905560054008803501da40cc056915106420c6c58188ef04a6097c48a827322d103b614d8245053a0dec17380d7055602640b480730831031e14d82e702d20a741bd8245055603b4063809922da01ec20c40c78022031c14d40ed80220a6c17382cf048a005407e80a301d903c614d80151a7213d206bc0d7002a34e418b40d781ae09ac078801500120af412280fba2ea1b7c8b340f1802a035c1b783c104d60da41ba8041002a108407d8009023600441c082bd02aa0a6c14e80b7059e066c28984cf09a6042481780f120f504260088d8322bd03ee08d83aa81af005434a82bd064a08ba062c0150d2a002404c810300f601cc69440b9a2ca1b7c8ae4099a0fe1b7c8434015802a0aac06b80b90132001468d4099851e005604c801522a6000465b80d6802b035c00a84ad002200d402880410132457c84080c521f5035e04c80150276033c00180d6819f0b847c382f5009102d69298cbc813300440a18009002a01fe0088035002f01440b44015802a026409580b5002e3c1c35482e11842073414f8f4d06f60e441348128802f026407d801700fe0454819407f802e03ec00a8011025601fc08480cf048a0a84000830d196e4d52084c011025603bc039801701f645ac1d9886f02121bac091410980e60422095c0fb002e459c00a809901f63c1c20782e11842073414f828f00920dec017881d037e41ac0c290a281f7005404c80fb09c23c1c20786a905c230841648f87053e034c1bd826b0253143c1254123836e024a084c3b310de03bc0db80908133026415580fb802e03ea06ec4790672267a04cc2ab22ce005e00a80090245005600b8015002200240ba8099018f0b3c051c32123ad026600b8015001205d4124829a802f0aac170841b06320a3c79d8049053e00bc471880f06f6031c13589b5002e183c16d4015802a1b7c36e9178802f0b8435482ab09c2092c56c8f4d067e031c2bf82da802b45b436d916a8023004409580170132005436e802722f1005600b8015236e026636f801500221b6c8d940118022009c00b812b00221b7c8ba401182560054008916680ab11ec819402389ea0372008c109002a002402a81391a72028c0b48099002e00440a2812906560cc40118f55053e051c1c789a2804704a419983310656005c00a80990012028c0b48055027234e40088145059e13d40a383a90586004c0a591bb21ba3b540118167013a056c0fa81990b160e920a5c259118a478a0a3c07320a20e2480c8c570046046c1fe816724aa056c59781808253005c00a80990012028c0b48055027234e40088073028a20dc0949050828b037427a828701671ef40dc4011802a002402a81391a72028c04c80170022427c05980dd814a0a7a059c0150012028c008909f002e429402a81391a72026416784f5104e0a1c85181b90666099c90d87a7133a1442008c0090146005404c80112126015409c8d3902d2005c12c812918ae11541a6832b066649544bb839b2146008c08d83fd0d4a422423b8d31167615e427a816702b5015600a8009014602640088169002e05e4084808100f20ea41618f550f3e004c84984eb08120ec41cd80b104b6134c28180712112015484f4099802a051406e8009014605a47d780b300e60262059c015028a037400480a302d23e9c1d480ad05860dec7eb8b0317ee094c12c88ef01663fa204cc44d084a3fb47f485af013226ea0a2c02701b904e6000805c81bb04ac00a801701ba3f32095c2ab051e3cec00280491a36238a024c2ab1e760b8414f83230d524a741f64015802a) (q (ReplayFast.packedGroup 6 0x6ca030c071011200540304089801a1a142148683020e2bac07180370e121792030c07108561a0c02e800300fe1a143418227085210ac0b2877500b20a7c7a6839707b61e743d285b70b2a18d4044896900c102265428a5b152a2b3c55e833103e101c6040801500e20a6427a408180260d4415f8089053901c61678071057e13d2038c42b0d06017403f829d147a0eb4038407f8856381a038c43d02d210ac341805d085605940358deb00a901ae00184270856168c9b54063838a16c46184059853e3d3414d83d5040d01565468a6b043629ea026c04d009f0dac1b48238809b0f540098adb02ee0ebc6184047820e00341d6803f0ce629340bb403f86e20dbc11c4037801a00da01ec00310f900de1ee83df01c500ce0018392805f454c8af847722dd00b633f86830f820aaa015c0030b4500a60018314804f000c0904025824205a2010c00300b1007e001846e803b000c4b4401b8006070a00bc0031a7d005600480a702d10046015800380c6007400d915f0006286c00a4003803a005c259801b00c602e401680630022005c36f800300364324259801d0172015c04c807b076621941d3888f002a0af400f88c722b5007e00d8063002e1b7c00a826f20720af41c086950966007405c8011085a25fc181802e803b005c01e8063002e1b7c00d9175003600948a940178036005400e801700c6449434a8c7f057a40cc00f807317ba41fa00fc011003a005c031801b002a449415e8003218a0ed41d98867111a008400f88c722a10086008801d002e018c00d8015224a1a5463f9033057a2f7483f80ef000643141da8867053a0dec0628415007d007e00a82bd006d005e031801b002a004401a8017003e01fc07f804100a2036406d8001002a0af414e837b00221204477831d0856006c00190c72522234a00bc015002200d42108016803f008400f801b002a448c34a82bd053a0dec0f1922d22b100860088035002e004498e88ef06a6005415e829d06f60c7400d8003002a457c21f81a8803f006c00190c6803b006c001821905560074862828b04320aac00d8003002a004401a805120ce03f4010401d84320aac00d8015002200d400f805101fa0a2c00e9034803f0a2c19082190556006c00a8011006a007c83f807900e644448198d391eaa0ea405684f506f6454458182d104a602cc8b4401d80e6420200dc009003605a4008803500a203a200dc1430021000e031801b0066000c00a804d004e011c87d915300fa007450d915e804f00cc00180150012029c09c816900522f7449482e705420b0c1bd802700d50136031803301f6009c00a80330006444402680090121013603a8e071b4e413a023d1670012029c89c403d803a0e1c008401d81ba004200dc025002200d400a801b0a0613e40018517009a007400480150036140c019800302d2073402a401d803a005400d850309a600cc01e80470066000c88886df2201011e03a8011079a06dc1d982a110de2f7404980ef013100f681986df207100be8bb86df22d1007615580150d26007401782c7046a0eb4170893a8037005401e8047007a2adc155803300060054349844f003600140c8846b1a4601340b4804f00e202e43fd848b02ca082c405861680e300cc001803d156e04e400a8693089e006c0c8846b009a02041558169009e02640df88ef08ea2cc4280916c809b24a45ee83af0099013e00880150d2600f4227801b032211ac0198003156e04e400284751002495402a807d00ea0204173805701ce197c822403d804a013c038803d002901c601982ab01f500962138024809f00040388009014e05a400a809b2286013c494409180aa38ea040c033000600540088035015a0732038c0150d26109c00480330006017400885730aea1d5c38a870d054202442188071059e0b0c0408003002a004401a82c3053e0b041b2804d809a0e5a048c015002200d40b482e704f20b0c739819480e33614008406381e60052019c011006a014400a80fd006605a400181b50515015617180108067004401a805100aa000c00a84170d2a0e0415e829b053a0b9403180331c4602da019c15502be00cc72b4063802a0af434a8011006a18ac117836900e24b92012c0250029015605f801480670dc41f2402f805e344c3c78177067a00ca01bc32f002900ce354878f04d2093a001c033095a015401980a301da018c001803700820a8410e88bb23b2230400a82c30856390404884050b5e4262048c041085616bc8254037802a00cc07680a30542015400180b5065602f40088063043a230424080371176476411d82cf053e0e3c4ad91e11a72004400a82c3000204dc065851319c211d40578405207d00de01980630006028c1508055043a22ec8ec80b5065603b42158015017a39042d7908e8007028c150801100aa018c10e88c110ee22ec4338015058600cc25980d705561b8c0208003018e40e4370916500e603bc684809112621204021854b0bfe137a001c03301ae028c15080110556015407680150586018c10e88c1008221dc07c84810006134c27780f120f640bc03980948007004405182a100aa018c10e88c1006600d406b82ab01da005416188bb008203e424086c50006032469c80c1053e0e3c4d1816b23c2046c26684cf0a26069c3e2845b19c215e423a8157015e00dc8aa40f9a0fa) (ReplayFast.packedGroup 6 0x18c00580df002645c408d8119024e40d415380d08027002c00480648017006c00980630236002487a913900fa05a4005803112522f749b283af072e10040fc806f0a26011a009c01b09fa018c08d90fb00260b5200dc4fd00c6046c10c81390036459c03e84fd074e4814280814122e9006e031811b043204e400d80a700c6046c10c813900be46da032c027027d00b601680f680c713f40318009218d018e01390c080c30c84025405f805a140202ec0770039016e63f90348027044c00990348007000c5284059800610e202ac0030109013e00183e0809b000c6d0404b800604c2023c0031b1d00fe0018064807b000c22e403780060a8a016c00309fd0096001837c802b42040398010802701d4008400da69619fc63f8037004a005434284290d06004c023803d001a059c1b5837902da012c9c187a0801b00540168047210200dc0068427085219fc215801322a6013423a8c25005d00f600a802d008e420401b800d084e10a433f842b002600f40b39153007e01b423a804d8006457c8b385150872124c8b784d309aa45c41618bbe807f00dc200837700d601fa01ec047006e10040128015001a1a1421486830026012c038803d007e1d9c2ca8acb0b7201ac036403f884e10a45e48bcd002600dc00a8025008e012c03886850cfe0d9c3b7403d802600dc00a8025008e00fc0258071001a003c21386850cfe1a0c3d08369007a0d9c1b5806d035a071c050876e809700b4214834f0b320c1c5498429005a0c1c2cc90c70812100400684270d0a19fc026804b06de0dc4508806d025e295c102865925e602840dc880d26ad0136006842708520ddc1bc87bd009d012e21483070b32431c21386850cfe01343b5860d0aee196c2df82050185011e01b8411004a1a1433f8bdd1252011c02d804a809f1efc485404b85863c5a01fc037081210040128015005a0034007842b0d0601740b29353072e24a414f804b02ce28540b7803f06ce2a32025d081218e07f4921403f802a0094215802d26a6059401b801302c200fc08f8a44807f0c7c2048a3d08020e5c215802d26a60594006804b00ce0da454e40378bfa00b400a8037004a10ac9a981650d060174009803f057e023c14e816907620eb40548a45151a015402f811f142900fe0bb800d0d0613d414f805901120f6c52d83550e5a157448d802d001e10a421590810a7e075c31a92df218d00de14c85fd09ea09940bb4025804a19242fe80d2804b00940098037004a059c01f836906da0d9c006801300da109c33f804d0b761242026c6850cfe1dba01fc16708221004006800f0852004c0ad809d0bd22a8c33185b700c500de3428683068201c445740258c9200942fe80d306f20dc402640258c920094069800d002604344d38066804b005401690c7004a4204342842908561a0c0098401006e00fc02e81d7009e15e42cc8071103a0c043ce404f88520fe41838a56807f00942008037082200340078427002636ac122839503560eec0e3806700d202841bb83a0806f1a140fe839d040a0e543f94025802a00b42148025080200fc02d804f006e431c0308599060e2a4c0268239065a2844143812f25e6295c9a08200809b109c33f816d09210096040818901c1005600a8025012200de49485fd013e01340b3805b006e0fbc046409185ce041c90186150af9023e20480811e99023611c832d084e1a142148683103a15bc999879c806f041c016800d001e08e4196808d25fe056c03f80370695023600681fb0fba0392012c003004902267a6829f07b205da03fc00d001e059c1b4815a80d7104421386850cfe0dbc1d0876b0c1a2f3201ec6850d06023200ac013002a00f4038800d00d60d9c1b5836900da01fc342867f0b761dba03fc01300d60dac006836900ce043c0368367084e10a42538427114501ae0358071801a109c214837706f21ee43db890a80d71044200800d0d0a10a434187a10ece2f242ca85b900c716cc1d0835c80c31a14214868300b6013c3d087670b2a2b2c41e405b86ee0de411c403d804643a40018427085210ac8d491b5231a0cc42d1805b00f642aa00ac0030852018400a802321d246a4198805a8047000c0e04015800600f40308015005a0d3c214859902d206a4549818f00c601ac213842908564354866906d21b6439403d85150be2439c14c802280d7000c214842b0afe466c1c9909480c7000c213842b215646d417c918c807b018400a802d069e109c215868300ba0594031807f00d62a54199808f066200f48684063801a041c0408e28802b0054031807101022baa038c063002a0ffc0854063802a041c006806303ee0bbc0714063802a041c00680630102039a031c015020e003400980bb002a018c1628071001e109c215840b0d8606c42834071802a018c080817680c7109c2158013123e30c430981c505ee076c0bb9307062614ac374850680c300340388061011205a408380e303ee0aa40168349020e003c009806281130184038802d001a003c00980a70112041c07181f70692018e04880630bfa05da044c07100b2029c03080710d0a10a4341801304ee0224049818902ed024604881c701550246342842b0d060242049c00f0d0a10ac34181c5035606b41d780b10c0a02462f1884f0c5a1e92044c68508521a0c13b80a700c201c4007842b071e))) (q (ReplayFast.packedGroup 5 0xf402c8d49217d0006002800902d200345ee8929075e0b9c00080d5001e029429e83db000d002e002800902d22f7449483af00ae005c173800100623f1c006902909ae01dc026914301aa0294289859a800f004c41640038016000c00b803b0009000e002800908a211e4001813f02d244e4173800117ba00fc289872f000e135c26a8104800f1cd41508035085a002411b8055228a30fc382914309560a3412e8cc0800700fc0148479000a000c01b84330bee150c12b91e110ce476422c8471008a010c328823d0af21684310816102660bcc1958007041e020c01540079d06001c756400388f2000a00bc005046e009c00e401580460012008cc0f0009003e34e862905fe1cb2005c143000b0044007800b051e03ac2078f87055600140e68d1b062d004e11082cc801f002c8b3801100ee01ec81a9081001a3f3c007828505a9003e007800b22ce0064029811322e2074c8a9400fa2be015c840800b0066459a005c00b001e40d400984f1042a006a009c0130016454c020915f004244c2009c00b001e40d463f801a800f001c07a400d800e0032007c00b024e0052005c2ab001612b408b400b85561a64170829f0092033c3f28342800f00bc01384fd002e002c469812d069e003c0438007003e00248af916f0eb2454c20b8013004a0c7c436823504660bf4129830b15ce379c7e7814902c63dbc5c986b31729007e00b800f09fa002c0ff8b06802f003c27e8027002e1d6400ed1350012457a00bc4fd003e457c31f9152801f002c00b833100c2002c007801d002f006c007c00b08a204b408e84fd0012003c8a9802f060e005c00484fd22de001c20f402f810e4642007c4fd0282021c007800700a64a3463f8039206a01748b3401f803e002a00ec04f1a4e05a2009c00b11a6012a005c0130012018c08d800b004e43d2005c0130012002c00e912d005b029c190802d231d00763ac80130012007489a80a700be46aa00ec0130012007403e8027027e44e2009c0130037009c16a401380c613f4005915300261d64017811b21f6021c003805322e2006c02d8097008d006e27e8063000e014c8b8801322de002c8a9875922be046c87d801b011640d200dc4fd00c6046c066401380c613f400591530eb2457c08d90fb000e004c7e7847900a645c400d82a1057640d4023c0750325006e27e8063000e046c87d8013010e08c411a921304fa0c7c00d9175013e0a7200dc385020601e403e908100a2459a009c15305420a0c03184fd0016454c08d90fb010e001c029866d22e2049481a400b80c6004c00d82d509fa002c08d90fb045a085408c82a109a60f3481a401b89fa) (q (ReplayFast.packedGroup 2 0xb4001c0270006138c0028009000244b2001c015000644640028009228e001c0a18ff2800f0014004914707fa0044874400380020014004912d145a4632000c003004e0014004816900ae2f74494812705ce005c1bd83af00163f140069027000e003c0009341103a0934229913e800f00240b4913b009e) (ReplayFast.packedGroup 0 0x400180050012009c09f913909c601f42269146800300040028009225a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42649 : (runProg 6 (evenMask 217) (s42649,get4 s42649 0) p42649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h57 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s42649 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3182,Z6883,(R u1 Z14 1)⟩,⟨Z773,Z4064,Z773,Z773⟩,⟨(R u96 Z1644 96),Z5133,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z5922,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z249,Z3392,(R (R Z7100 u41 41) u105 105),Z249⟩,⟨Z1030,Z4363,Z1030,Z1030⟩,⟨Z1839,Z5267,Z1839,Z1839⟩,⟨(R u113 Z2512 113),(R (R Z6142 u41 41) u105 105),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z377,Z3614,Z7422,Z377⟩,⟨(R u32 Z1221 32),Z4767,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1968,Z5508,Z1968,Z1968⟩,⟨Z2774,Z6396,Z2774,Z2774⟩⟩,⟨⟨Z626,Z3816,Z7742,Z626⟩,⟨Z1476,Z4970,Z1476,Z1476⟩,⟨(R Z2210 u41 41),Z5738,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6628,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u119 Z3251 119),(R (R Z6939 u41 41) u105 105),(R u65 Z115 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4124,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5160,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2406 48),Z5994,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z289,Z3437,Z7147,Z289⟩,⟨Z1095,Z4523,Z1095,Z1095⟩,⟨Z1859,Z5335,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6254,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u10 Z472 10),Z3651,Z7488,(R u10 Z472 10)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z4814,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨Z2004,Z5585,Z2004,Z2004⟩,⟨(R u119 Z2823 119),Z6442,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z654,Z3859,Z7774,Z654⟩,⟨(R u32 Z1530 32),Z5016,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z5775,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3049,Z6686,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3317,Z6999,(R (R Z163 u2 2) u3 3)⟩,⟨Z967,Z4168,Z967,Z967⟩,⟨Z1754,Z5197,Z1754,Z1754⟩,⟨(R u48 Z2456 48),Z6044,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z314,Z3495,(R (R Z7313 u41 41) u105 105),Z314⟩,⟨(R u85 Z1130 85),Z4643,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1893,Z5373,Z1893,Z1893⟩,⟨Z2664,Z6298,Z2664,Z2664⟩⟩,⟨⟨Z541,Z3691,Z7545,Z541⟩,⟨Z1396,Z4907,Z1396,Z1396⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R u119 Z2867 119),Z6549,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u10 Z689 10),Z3880,Z7817,(R u10 Z689 10)⟩,⟨(R u32 Z1573 32),Z5059,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z5814,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z6793,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z185,Z3339,Z7025,Z185⟩,⟨Z1008,Z4267,Z1008,Z1008⟩,⟨Z1799,Z5242,Z1799,Z1799⟩,⟨(R u112 Z2476 112),Z6084,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z346,Z3536,Z7375,Z346⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4735,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1946,Z5413,Z1946,Z1946⟩,⟨(R (R Z2705 u21 21) u55 55),Z6344,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩⟩,⟨⟨Z565,Z3763,Z7599,Z565⟩,⟨(R u32 Z1430 32),Z4926,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2067 112),Z5705,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2988 122),Z6584,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z740,Z4003,Z740,Z740⟩,⟨(R u96 Z1605 96),Z5083,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,Z5862,Z2341,Z2341⟩,⟨Z3141,Z6848,Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3191 122),Z6893,(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4088,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5139,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z5954,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z261,Z3397,Z7129,Z261⟩,⟨Z1036,Z4415,Z1036,Z1036⟩,⟨Z1845,Z5284,Z1845,Z1845⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z382,Z3618,(R (R Z7454 u41 41) u105 105),Z382⟩,⟨(R u96 Z1236 96),Z4773,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1972,Z5529,Z1972,Z1972⟩,⟨Z2779,Z6410,Z2779,Z2779⟩⟩,⟨⟨Z633,Z3828,(R (R Z7748 u41 41) u105 105),Z633⟩,⟨(R u85 Z1500 85),Z4981,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨Z3029,(R (R Z6634 u41 41) u105 105),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u119 Z3255 119),(R (R Z6952 u41 41) u105 105),(R u65 Z125 65)⟩,⟨Z923,Z4143,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R (R Z6004 u41 41) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3446,(R (R Z7153 u41 41) u105 105),(R Z294 u69 69)⟩,⟨(R Z1116 u21 21),Z4572,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1866,Z5342,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6264,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3663,Z7496,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4843,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2010,Z5624,Z2010,Z2010⟩,⟨(R u119 Z2833 119),Z6448,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z663,Z3863,(R (R Z7780 u41 41) u105 105),Z663⟩,⟨(R u32 Z1534 32),Z5031,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z5780,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3075 u58 58),(R (R Z6724 u41 41) u105 105),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩⟩,⟨⟨⟨Z173,Z3321,Z7004,Z173⟩,⟨(R Z983 u81 81),Z4179,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1760,Z5206,Z1760,Z1760⟩,⟨(R u48 Z2461 48),Z6052,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3501,Z7331,(R Z321 u3 3)⟩,⟨Z1140,Z4671,Z1140,Z1140⟩,⟨Z1899,Z5380,Z1899,Z1899⟩,⟨Z2672,Z6314,Z2672,Z2672⟩⟩,⟨⟨Z547,Z3718,(R (R Z7551 u41 41) u105 105),Z547⟩,⟨(R Z1407 u89 89),Z4911,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2039 48),Z5681,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2873 119),Z6569,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z707,Z3884,(R (R Z7825 u41 41) u105 105),Z707⟩,⟨(R u32 Z1577 32),Z5063,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,Z5837,Z2305,Z2305⟩,⟨Z3109,Z6808,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z189,Z3353,Z7059,Z189⟩,⟨Z1016,Z4291,Z1016,Z1016⟩,⟨Z1810,Z5253,Z1810,Z1810⟩,⟨(R u112 Z2480 112),Z6108,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3555,(R (R Z7381 u41 41) u105 105),(R Z350 u69 69)⟩,⟨Z1191,Z4741,Z1191,Z1191⟩,⟨Z1953,Z5417,Z1953,Z1953⟩,⟨Z2743,Z6362,Z2743,Z2743⟩⟩,⟨⟨Z600,Z3769,Z7606,Z600⟩,⟨(R u96 Z1444 96),Z4932,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2074 112),Z5713,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2993 122),Z6598,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z745,Z4023,Z745,Z745⟩,⟨Z1624,Z5097,Z1624,Z1624⟩,⟨Z2345,Z5866,Z2345,Z2345⟩,⟨Z3150,Z6857,Z3150,Z3150⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3223,Z6899,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4100,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5143,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z5966,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3418,Z7136,(R Z268 u2 2)⟩,⟨Z1040,Z4480,Z1040,Z1040⟩,⟨Z1850,Z5303,Z1850,Z1850⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6164,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z400,Z3633,(R (R Z7461 u41 41) u105 105),Z400⟩,⟨(R u96 Z1244 96),Z4777,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1976,Z5547,Z1976,Z1976⟩,⟨(R Z2783 u117 117),Z6418,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z640 u9 9),Z3832,Z7754,(R Z640 u9 9)⟩,⟨(R u85 Z1507 85),Z4997,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2235,Z5748,Z2235,Z2235⟩,⟨Z3035,(R (R Z6650 u41 41) u105 105),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u48 (R u32 Z3274 32) 48),Z6962,(R u65 Z129 65)⟩,⟨(R Z932 u81 81),Z4152,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1733 u50 50),Z5185,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2430 112),Z6012,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3460,Z7162,(R Z298 u69 69)⟩,⟨Z1121,Z4607,Z1121,Z1121⟩,⟨Z1870,Z5360,Z1870,Z1870⟩,⟨Z2628,Z6272,Z2628,Z2628⟩⟩,⟨⟨Z519,Z3671,Z7526,Z519⟩,⟨(R u25 Z1374 25),Z4875,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2016,Z5652,Z2016,Z2016⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6537,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z669 u69 69),Z3869,(R (R Z7797 u41 41) u105 105),(R Z669 u69 69)⟩,⟨(R u96 Z1548 96),Z5048,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z5785,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3081 122),(R (R Z6741 u41 41) u105 105),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩⟩,⟨⟨⟨Z177,Z3325,Z7010,Z177⟩,⟨(R Z988 u81 81),Z4211,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,Z5223,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6066,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z332,Z3510,Z7360,Z332⟩,⟨(R (R Z1172 u21 21) u55 55),Z4711,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5395,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2676,Z6320,Z2676,Z2676⟩⟩,⟨⟨Z554,Z3735,Z7589,Z554⟩,⟨Z1411,Z4916,Z1411,Z1411⟩,⟨(R u48 Z2047 48),Z5694,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R Z6574 u41 41) u105 105),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z721,Z3976,Z7842,Z721⟩,⟨(R u32 Z1581 32),Z5067,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2316 u41 41),Z5852,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3119,Z6812,Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z193,Z3373,Z7067,Z193⟩,⟨Z1021,Z4307,Z1021,Z1021⟩,⟨Z1815,Z5259,Z1815,Z1815⟩,⟨(R u112 Z2484 112),Z6118,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z356,Z3561,Z7391,Z356⟩,⟨(R u32 Z1203 32),Z4747,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨Z2750,(R (R Z6373 u41 41) u105 105),Z2750,Z2750⟩⟩,⟨⟨(R Z613 u74 74),Z3793,(R (R Z7613 u41 41) u105 105),(R Z613 u74 74)⟩,⟨(R u96 Z1451 96),Z4936,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2157 u41 41) u58 58),Z5720,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u122 Z2997 122),Z6608,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,⟨(R u32 Z1630 32),Z5105,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2350 48),Z5870,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3156 u117 117),(R (R Z6864 u41 41) u105 105),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z3235 u55 55),Z6924,(R u65 Z67 65)⟩,⟨Z883,Z4115,Z883,Z883⟩,⟨(R u96 Z1656 96),Z5147,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z5978,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z284,Z3430,Z7143,Z284⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4507,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1854,Z5308,Z1854,Z1854⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6238,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z405,Z3642,(R (R Z7472 u41 41) u105 105),Z405⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4788,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z1998 u55 55),Z5574,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2819 119),Z6426,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z647,Z3855,Z7768,Z647⟩,⟨(R u32 Z1520 32),Z5007,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2239 u105 105),Z5757,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3045,Z6672,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z159,(R u112 (R u96 Z3300 96) 112),Z6970,Z159⟩,⟨(R (R Z958 u17 17) u51 51),Z4160,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1749,Z5191,Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z6030,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z303,Z3488,(R (R Z7300 u41 41) u105 105),Z303⟩,⟨(R u85 Z1126 85),Z4623,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1875,Z5368,Z1875,Z1875⟩,⟨Z2648,Z6288,Z2648,Z2648⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3679,(R (R Z7539 u41 41) u105 105),(R (R Z534 u3 3) u9 9)⟩,⟨Z1380,Z4903,Z1380,Z1380⟩,⟨(R u119 Z2020 119),Z5661,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2862 u55 55),(R (R Z6542 u41 41) u105 105),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R u10 Z677 10),Z3876,Z7803,(R u10 Z677 10)⟩,⟨(R u96 Z1558 96),Z5055,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z5807,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3088,Z6770,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z181,Z3331,(R (R Z7016 u41 41) u105 105),Z181⟩,⟨Z993,Z4235,Z993,Z993⟩,⟨(R (R Z1789 u3 3) u51 51),Z5235,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),Z6078,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z336,Z3530,Z7365,Z336⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4724,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1934,Z5408,Z1934,Z1934⟩,⟨Z2680,Z6328,Z2680,Z2680⟩⟩,⟨⟨Z561,Z3759,Z7595,Z561⟩,⟨(R u32 Z1420 32),Z4921,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2058 112),Z5701,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2979 122),Z6578,(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z736,Z3987,Z736,Z736⟩,⟨(R u96 Z1601 96),Z5071,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2331,Z5857,Z2331,Z2331⟩,⟨(R Z3131 u57 57),(R (R Z6841 u41 41) u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3380,(R (R Z7088 u41 41) u105 105),(R u1 Z205 1)⟩,⟨Z1025,Z4339,Z1025,Z1025⟩,⟨Z1822,Z5263,Z1822,Z1822⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6134,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z366,Z3591,Z7414,Z366⟩,⟨(R u32 Z1215 32),Z4751,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1962,Z5499,Z1962,Z1962⟩,⟨(R Z2757 u50 50),Z6380,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z618,Z3801,Z7626,Z618⟩,⟨(R u96 Z1458 96),Z4946,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z5729,Z2189,Z2189⟩,⟨Z3006,Z6622,Z3006,Z3006⟩⟩,⟨⟨Z767,Z4052,Z767,Z767⟩,⟨(R u32 Z1637 32),Z5122,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2360 48),Z5879,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3167,Z6872,Z3167,Z3167⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R Z3184 u58 58),Z6886,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z774,Z4067,Z774,Z774⟩,⟨(R u96 Z1645 96),Z5135,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z5934,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z251,Z3393,Z7101,Z251⟩,⟨Z1031,Z4387,Z1031,Z1031⟩,⟨Z1842,Z5271,Z1842,Z1842⟩,⟨(R u113 Z2513 113),(R (R Z6143 u41 41) u105 105),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z378,Z3615,Z7445,Z378⟩,⟨(R u96 Z1229 96),Z4768,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1969,Z5511,Z1969,Z1969⟩,⟨Z2775,Z6397,Z2775,Z2775⟩⟩,⟨⟨Z627,Z3817,Z7743,Z627⟩,⟨Z1482,Z4973,Z1482,Z1482⟩,⟨(R Z2211 u41 41),Z5741,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6629 u41 41) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u119 Z3252 119),Z6944,(R u65 Z116 65)⟩,⟨Z920,Z4127,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2407 48),Z5996,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z290,Z3439,Z7150,Z290⟩,⟨Z1107,Z4536,Z1107,Z1107⟩,⟨Z1860,Z5336,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6256,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u10 Z475 10),Z3656,Z7491,(R u10 Z475 10)⟩,⟨(R u10 Z1321 10),Z4828,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u119 Z2006 119),Z5586,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2830 119),Z6444,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z656,Z3860,Z7775,Z656⟩,⟨(R u32 Z1531 32),Z5023,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z5776,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3050,Z6688,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3318,Z7000,(R (R Z164 u2 2) u3 3)⟩,⟨Z968,Z4171,Z968,Z968⟩,⟨Z1755,Z5198,Z1755,Z1755⟩,⟨(R u48 Z2457 48),Z6046,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z315,Z3496,Z7323,Z315⟩,⟨(R u85 Z1131 85),Z4647,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1894,Z5375,Z1894,Z1894⟩,⟨Z2666,Z6300,Z2666,Z2666⟩⟩,⟨⟨Z542,Z3708,(R (R Z7546 u41 41) u105 105),Z542⟩,⟨Z1403,Z4908,Z1403,Z1403⟩,⟨(R u48 Z2032 48),Z5674,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2869 119),Z6552,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z695,Z3881,(R (R Z7818 u41 41) u105 105),Z695⟩,⟨(R u32 Z1574 32),Z5060,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),Z5815,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,Z6796,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z186,Z3341,Z7030,Z186⟩,⟨Z1010,Z4275,Z1010,Z1010⟩,⟨Z1800,Z5247,Z1800,Z1800⟩,⟨(R u112 Z2477 112),Z6094,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3540,Z7376,(R Z347 u69 69)⟩,⟨(R u85 Z1188 85),Z4736,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1948,Z5414,Z1948,Z1948⟩,⟨Z2734,Z6348,Z2734,Z2734⟩⟩,⟨⟨(R u10 Z567 10),Z3764,Z7600,(R u10 Z567 10)⟩,⟨(R u32 Z1431 32),Z4927,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2070 112),Z5706,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2989 122),Z6594,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z741,Z4007,Z741,Z741⟩,⟨(R u96 Z1606 96),Z5087,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2342 u105 105),Z5863,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3143,(R (R Z6849 u41 41) u105 105),Z3143,Z3143⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3201 122),(R (R Z6894 u41 41) u105 105),(R u65 Z25 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4092,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5140,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z5956,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z262,Z3399,(R (R Z7130 u41 41) u105 105),Z262⟩,⟨Z1037,Z4431,Z1037,Z1037⟩,⟨Z1846,Z5287,Z1846,Z1846⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6150,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z385,Z3619,Z7455,Z385⟩,⟨(R u96 Z1238 96),Z4774,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1973,Z5537,Z1973,Z1973⟩,⟨Z2780,Z6412,Z2780,Z2780⟩⟩,⟨⟨Z634,Z3829,(R (R Z7749 u41 41) u105 105),Z634⟩,⟨(R u85 Z1501 85),Z4985,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2225,Z5745,Z2225,Z2225⟩,⟨Z3030,(R (R Z6636 u41 41) u105 105),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3256,Z6954,(R u65 Z126 65)⟩,⟨Z926,Z4147,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),Z6006,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3447,(R (R Z7156 u41 41) u105 105),(R Z295 u69 69)⟩,⟨(R Z1117 u21 21),Z4575,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1867,Z5353,Z1867,Z1867⟩,⟨(R u113 Z2615 113),(R (R Z6266 u41 41) u105 105),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3665,Z7523,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨(R u119 Z2013 119),Z5638,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6533,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z665 u69 69),Z3864,(R (R Z7781 u41 41) u105 105),(R Z665 u69 69)⟩,⟨(R u32 Z1535 32),Z5042,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z5781,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3077,Z6729,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z174,Z3322,Z7007,Z174⟩,⟨(R Z984 u81 81),Z4183,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1761,Z5207,Z1761,Z1761⟩,⟨(R u48 Z2462 48),Z6062,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3503,Z7354,(R Z322 u3 3)⟩,⟨Z1141,Z4688,Z1141,Z1141⟩,⟨(R Z1919 u69 69),Z5381,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2673,Z6316,Z2673,Z2673⟩⟩,⟨⟨Z548,Z3719,Z7556,Z548⟩,⟨(R Z1408 u89 89),Z4912,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2041 48),Z5687,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2876 119),Z6570,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z718 u74 74),Z3885,(R (R Z7826 u41 41) u105 105),(R Z718 u74 74)⟩,⟨(R u32 Z1578 32),Z5064,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨Z3113,Z6809,Z3113,Z3113⟩⟩⟩,⟨⟨⟨Z190,Z3357,Z7060,Z190⟩,⟨Z1017,Z4296,Z1017,Z1017⟩,⟨Z1812,Z5255,Z1812,Z1812⟩,⟨(R u112 Z2481 112),Z6110,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3557,(R (R Z7382 u41 41) u105 105),(R Z352 u69 69)⟩,⟨(R u119 Z1192 119),Z4742,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1954,Z5448,Z1954,Z1954⟩,⟨Z2744,Z6366,Z2744,Z2744⟩⟩,⟨⟨Z601,Z3771,Z7607,Z601⟩,⟨(R u96 Z1445 96),Z4933,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2076 112),Z5714,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2994 122),Z6600,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z746,Z4027,Z746,Z746⟩,⟨(R u32 Z1627 32),Z5100,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2346 u105 105),Z5867,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R Z3152 u117 117),Z6858,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3224,Z6900,(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4103,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5144,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z5968,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3424,Z7137,(R Z269 u2 2)⟩,⟨Z1041,Z4492,Z1041,Z1041⟩,⟨Z1851,Z5304,Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6165,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z401,Z3635,Z7462,Z401⟩,⟨(R u96 Z1245 96),Z4778,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z5548,Z1977,Z1977⟩,⟨(R Z2784 u117 117),Z6420,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z643 u9 9),Z3852,Z7757,(R Z643 u9 9)⟩,⟨Z1508,Z4998,Z1508,Z1508⟩,⟨(R Z2236 u105 105),Z5749,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3038,(R (R Z6652 u41 41) u105 105),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u48 (R u32 Z3280 32) 48),Z6963,(R u65 Z130 65)⟩,⟨(R Z933 u81 81),Z4155,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5186,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2431 112),Z6022,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z299,Z3462,Z7165,Z299⟩,⟨(R u85 Z1122 85),Z4615,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1871,Z5362,Z1871,Z1871⟩,⟨Z2645,Z6274,Z2645,Z2645⟩⟩,⟨⟨Z522,Z3672,Z7530,Z522⟩,⟨(R u25 Z1375 25),Z4893,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u119 Z2017 119),Z5657,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6538,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z670 u69 69),Z3873,(R (R Z7798 u41 41) u105 105),(R Z670 u69 69)⟩,⟨(R u96 Z1549 96),Z5050,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z5787,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 Z3082 122),Z6746,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩⟩,⟨⟨⟨Z178,Z3326,Z7011,Z178⟩,⟨Z989,Z4212,Z989,Z989⟩,⟨Z1770,Z5224,Z1770,Z1770⟩,⟨(R u48 Z2468 48),Z6070,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z333,Z3512,Z7362,Z333⟩,⟨(R Z1173 u55 55),Z4715,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1924,Z5404,Z1924,Z1924⟩,⟨Z2677,(R (R Z6322 u41 41) u105 105),Z2677,Z2677⟩⟩,⟨⟨Z557,Z3737,(R (R Z7590 u41 41) u105 105),Z557⟩,⟨(R Z1412 u89 89),Z4918,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2048 48),Z5695,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z6575 u41 41) u105 105),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R Z723 u74 74),Z3979,Z7848,(R Z723 u74 74)⟩,⟨(R u32 Z1582 32),Z5068,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2317 u41 41),Z5853,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3120,Z6813,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3375,(R (R Z7075 u41 41) u105 105),(R u1 Z195 1)⟩,⟨Z1022,Z4315,Z1022,Z1022⟩,⟨Z1817,Z5260,Z1817,Z1817⟩,⟨(R u112 Z2485 112),Z6120,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z357,Z3572,Z7397,Z357⟩,⟨(R u32 Z1209 32),Z4748,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1958,Z5476,Z1958,Z1958⟩,⟨Z2754,(R (R Z6374 u41 41) u105 105),Z2754,Z2754⟩⟩,⟨⟨(R Z614 u74 74),Z3794,(R (R Z7616 u41 41) u105 105),(R Z614 u74 74)⟩,⟨(R u96 Z1452 96),Z4939,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2176 122),Z5723,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2998 122),Z6609,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,⟨(R u32 Z1633 32),Z5110,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),Z5871,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3157 u117 117),(R (R Z6867 u41 41) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z3236 u55 55),(R (R Z6925 u41 41) u105 105),(R u65 Z68 65)⟩,⟨Z894,Z4116,Z894,Z894⟩,⟨(R u96 Z1657 96),Z5152,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z5980,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z285,Z3433,Z7144,Z285⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4511,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1856,Z5309,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6240,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3644,(R (R Z7473 u41 41) u105 105),(R u65 Z443 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4797,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z1999,Z5576,Z1999,Z1999⟩,⟨(R u119 Z2820 119),Z6428,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z648,Z3856,(R (R Z7769 u41 41) u105 105),Z648⟩,⟨(R u32 Z1521 32),Z5012,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨Z3046,Z6682,Z3046,Z3046⟩⟩⟩,⟨⟨⟨Z160,(R u112 (R u96 Z3306 96) 112),Z6993,Z160⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4163,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1750,Z5192,Z1750,Z1750⟩,⟨(R u112 Z2435 112),Z6038,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z308,Z3489,Z7310,Z308⟩,⟨(R u85 Z1127 85),Z4627,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1881,Z5369,Z1881,Z1881⟩,⟨(R (R Z2651 u50 50) u51 51),Z6290,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3680,Z7540,(R (R Z536 u3 3) u9 9)⟩,⟨Z1385,Z4904,Z1385,Z1385⟩,⟨(R u119 Z2022 119),Z5666,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2864 u55 55),(R (R Z6544 u41 41) u105 105),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u10 Z678 10),Z3877,Z7806,(R u10 Z678 10)⟩,⟨(R u96 Z1559 96),Z5056,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z5809,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u122 Z3092 122),(R (R Z6772 u41 41) u105 105),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨Z182,Z3333,(R (R Z7017 u41 41) u105 105),Z182⟩,⟨Z996,Z4236,Z996,Z996⟩,⟨(R (R Z1791 u3 3) u51 51),Z5236,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),Z6080,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z343,Z3531,(R (R Z7370 u41 41) u105 105),Z343⟩,⟨(R u119 Z1181 119),Z4732,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1940,Z5409,Z1940,Z1940⟩,⟨(R u49 Z2686 49),Z6330,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z562,Z3760,Z7596,Z562⟩,⟨(R u32 Z1424 32),Z4922,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2061 112),Z5702,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2982 122),Z6580,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z737,Z3991,Z737,Z737⟩,⟨(R u96 Z1602 96),Z5072,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,Z5858,Z2335,Z2335⟩,⟨Z3132,Z6842,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3382,Z7097,(R u1 Z207 1)⟩,⟨Z1027,Z4352,Z1027,Z1027⟩,⟨Z1824,Z5264,Z1824,Z1824⟩,⟨(R u113 Z2506 113),Z6136,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z372,Z3594,(R (R Z7416 u41 41) u105 105),Z372⟩,⟨(R u32 Z1216 32),Z4757,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1963,Z5505,Z1963,Z1963⟩,⟨(R Z2759 u50 50),Z6381,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z620,Z3810,(R (R Z7734 u41 41) u105 105),Z620⟩,⟨Z1466,Z4947,Z1466,Z1466⟩,⟨Z2206,Z5730,Z2206,Z2206⟩,⟨Z3009,Z6624,Z3009,Z3009⟩⟩,⟨⟨Z768,Z4055,Z768,Z768⟩,⟨(R u32 Z1639 32),Z5127,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2361 48),Z5883,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3179 u58 58),Z6873,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u122 Z3189 122),Z6888,(R u65 Z19 65)⟩,⟨Z775,Z4075,Z775,Z775⟩,⟨(R u96 Z1646 96),Z5137,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z5946,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z255,Z3394,Z7102,Z255⟩,⟨Z1034,Z4404,Z1034,Z1034⟩,⟨Z1843,Z5272,Z1843,Z1843⟩,⟨(R u113 Z2518 113),(R (R Z6144 u41 41) u105 105),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z379,Z3616,(R (R Z7446 u41 41) u105 105),Z379⟩,⟨(R u96 Z1232 96),Z4769,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1970,Z5524,Z1970,Z1970⟩,⟨Z2776,Z6398,Z2776,Z2776⟩⟩,⟨⟨Z628,Z3823,Z7746,Z628⟩,⟨(R u25 Z1485 25),Z4974,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R Z2212 u41 41),Z5742,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3026,(R (R Z6630 u41 41) u105 105),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3253,Z6949,(R u65 Z117 65)⟩,⟨Z921,Z4131,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5167,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2408 48),Z5998,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z292,Z3443,Z7151,Z292⟩,⟨Z1108,Z4556,Z1108,Z1108⟩,⟨Z1863,Z5338,Z1863,Z1863⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6260,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R u10 Z478 10),Z3658,Z7493,(R u10 Z478 10)⟩,⟨(R u122 Z1348 122),Z4839,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2007,Z5592,Z2007,Z2007⟩,⟨(R u119 Z2831 119),Z6445,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z657,Z3861,(R (R Z7776 u41 41) u105 105),Z657⟩,⟨(R u32 Z1532 32),Z5028,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z5778,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3051,Z6712,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3319,Z7001,(R (R Z165 u2 2) u3 3)⟩,⟨Z971,Z4172,Z971,Z971⟩,⟨Z1756,Z5202,Z1756,Z1756⟩,⟨(R u48 Z2458 48),Z6048,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z316,Z3498,Z7324,Z316⟩,⟨Z1137,Z4651,Z1137,Z1137⟩,⟨Z1896,Z5376,Z1896,Z1896⟩,⟨Z2670,Z6310,Z2670,Z2670⟩⟩,⟨⟨Z544,Z3710,(R (R Z7547 u41 41) u105 105),Z544⟩,⟨Z1404,Z4909,Z1404,Z1404⟩,⟨(R u48 Z2035 48),Z5678,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2870 119),Z6564,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z705,Z3882,(R (R Z7821 u41 41) u105 105),Z705⟩,⟨(R u32 Z1575 32),Z5061,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),Z5816,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3107,Z6798,Z3107,Z3107⟩⟩⟩,⟨⟨⟨Z187,Z3351,Z7036,Z187⟩,⟨Z1014,Z4279,Z1014,Z1014⟩,⟨Z1808,Z5248,Z1808,Z1808⟩,⟨(R u112 Z2478 112),Z6098,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3542,(R (R Z7377 u41 41) u105 105),(R Z348 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4738,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1950,Z5415,Z1950,Z1950⟩,⟨Z2736,Z6350,Z2736,Z2736⟩⟩,⟨⟨Z590,Z3765,Z7604,Z590⟩,⟨(R u32 Z1432 32),Z4928,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2071 112),Z5707,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2990 122),Z6596,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z742,Z4011,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5091,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2343 u105 105),Z5864,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3144,Z6855,Z3144,Z3144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3208,Z6895,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4095,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5141,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z5958,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z263,Z3412,Z7132,Z263⟩,⟨Z1038,Z4452,Z1038,Z1038⟩,⟨Z1847,Z5293,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3620,Z7456,Z391⟩,⟨(R u96 Z1241 96),Z4775,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1974,Z5540,Z1974,Z1974⟩,⟨(R Z2781 u117 117),Z6414,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z638,Z3830,(R (R Z7752 u41 41) u105 105),Z638⟩,⟨Z1502,Z4992,Z1502,Z1502⟩,⟨Z2232,Z5746,Z2232,Z2232⟩,⟨Z3031,(R (R Z6646 u41 41) u105 105),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3260,Z6958,(R u65 Z127 65)⟩,⟨(R Z930 u81 81),Z4148,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z6008,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3452,(R (R Z7157 u41 41) u105 105),(R Z296 u69 69)⟩,⟨(R Z1119 u21 21),Z4579,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1868,Z5357,Z1868,Z1868⟩,⟨(R u113 Z2616 113),(R (R Z6267 u41 41) u105 105),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3668,(R (R Z7524 u41 41) u105 105),Z512⟩,⟨(R u25 Z1362 25),Z4854,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2014,Z5643,Z2014,Z2014⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6534,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z666 u69 69),Z3866,Z7786,(R Z666 u69 69)⟩,⟨(R u96 Z1546 96),Z5046,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z5782,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3078 u58 58),Z6735,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨Z175,Z3323,Z7008,Z175⟩,⟨(R Z985 u81 81),Z4184,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1762,Z5211,Z1762,Z1762⟩,⟨(R u48 Z2464 48),Z6064,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3505,(R (R Z7355 u41 41) u105 105),(R Z323 u3 3)⟩,⟨Z1147,Z4691,Z1147,Z1147⟩,⟨(R (R Z1920 u69 69) u117 117),Z5388,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2674,Z6317,Z2674,Z2674⟩⟩,⟨⟨Z550,Z3721,Z7560,Z550⟩,⟨(R Z1409 u89 89),Z4913,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2044 48),Z5692,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2879,Z6572,Z2879,Z2879⟩⟩,⟨⟨(R Z719 u74 74),Z3886,(R (R Z7832 u41 41) u105 105),(R Z719 u74 74)⟩,⟨(R u32 Z1579 32),Z5065,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,Z5849,Z2311,Z2311⟩,⟨Z3114,Z6810,Z3114,Z3114⟩⟩⟩,⟨⟨⟨Z191,Z3359,(R (R Z7061 u41 41) u105 105),Z191⟩,⟨Z1018,Z4299,Z1018,Z1018⟩,⟨Z1813,Z5257,Z1813,Z1813⟩,⟨(R u112 Z2482 112),Z6113,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z353,Z3559,Z7386,Z353⟩,⟨(R u119 Z1193 119),Z4745,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1955,Z5453,Z1955,Z1955⟩,⟨Z2748,Z6368,Z2748,Z2748⟩⟩,⟨⟨Z611,Z3773,Z7611,Z611⟩,⟨(R u96 Z1446 96),Z4934,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨(R u122 Z2995 122),(R (R Z6602 u41 41) u105 105),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z747,Z4031,Z747,Z747⟩,⟨(R u32 Z1628 32),Z5101,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2347 u105 105),Z5868,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3153 u117 117),Z6861,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3233 u55 55),Z6919,(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4104,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5145,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z5970,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3427,(R (R Z7138 u41 41) u105 105),(R Z270 u2 2)⟩,⟨(R u85 Z1070 85),Z4496,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1852,Z5305,Z1852,Z1852⟩,⟨(R u113 Z2555 113),Z6166,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z403,Z3639,(R (R Z7468 u41 41) u105 105),Z403⟩,⟨(R u96 Z1247 96),Z4779,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z5558,Z1990,Z1990⟩,⟨(R Z2785 u117 117),(R (R Z6422 u41 41) u105 105),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z3853,Z7758,(R Z644 u9 9)⟩,⟨(R u85 Z1512 85),Z4999,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2237 u105 105),Z5750,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3041,Z6656,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z141,(R u48 (R u32 Z3283 32) 48),(R (R Z6964 u41 41) u105 105),Z141⟩,⟨(R Z934 u81 81),Z4156,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5188,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),Z6024,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z300,Z3465,Z7166,Z300⟩,⟨(R u85 Z1124 85),Z4619,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1873,Z5363,Z1873,Z1873⟩,⟨Z2646,Z6276,Z2646,Z2646⟩⟩,⟨⟨Z531,Z3675,(R (R Z7532 u41 41) u105 105),Z531⟩,⟨(R u25 Z1376 25),Z4900,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2018,Z5658,Z2018,Z2018⟩,⟨Z2840,Z6540,Z2840,Z2840⟩⟩,⟨⟨Z671,Z3874,(R (R Z7801 u41 41) u105 105),Z671⟩,⟨(R u96 Z1556 96),Z5052,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z5788,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3086,Z6747,Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z179,Z3327,Z7014,Z179⟩,⟨Z990,Z4216,Z990,Z990⟩,⟨(R Z1787 u3 3),Z5229,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2469 48),(R (R Z6074 u41 41) u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z334,Z3527,(R (R Z7363 u41 41) u105 105),Z334⟩,⟨(R u85 Z1175 85),Z4719,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1930,Z5405,Z1930,Z1930⟩,⟨Z2678,(R (R Z6324 u41 41) u105 105),Z2678,Z2678⟩⟩,⟨⟨Z559,Z3756,Z7591,Z559⟩,⟨Z1413,Z4919,Z1413,Z1413⟩,⟨(R u48 Z2050 48),Z5696,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R (R Z6576 u41 41) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z724,Z3983,Z724,Z724⟩,⟨(R u96 Z1599 96),Z5069,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨Z3121,Z6817,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3376,Z7081,(R u1 Z199 1)⟩,⟨Z1023,Z4331,Z1023,Z1023⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6130,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z359,Z3579,(R (R Z7404 u41 41) u105 105),Z359⟩,⟨(R u32 Z1210 32),Z4749,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1959,Z5480,Z1959,Z1959⟩,⟨(R Z2755 u50 50),Z6377,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z616,Z3799,(R (R Z7617 u41 41) u105 105),Z616⟩,⟨(R u96 Z1456 96),Z4940,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2179 122),Z5724,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2999,Z6610,Z2999,Z2999⟩⟩,⟨⟨Z763,Z4047,Z763,Z763⟩,⟨(R u32 Z1634 32),Z5116,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2352 48),Z5872,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3158,(R (R Z6868 u41 41) u105 105),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u119 Z3248 119),Z6930,(R u65 Z71 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4119,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5156,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z5990,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z287,Z3434,(R (R Z7145 u41 41) u105 105),Z287⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4512,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1857,Z5312,Z1857,Z1857⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6242,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3645,Z7477,(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4798,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2001 u55 55),Z5581,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2821 119),Z6430,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z650,Z3857,Z7770,Z650⟩,⟨(R u32 Z1522 32),Z5014,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2241 u105 105),Z5760,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3047,Z6684,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z161,(R u112 (R u96 Z3309 96) 112),(R (R Z6994 u41 41) u105 105),Z161⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4164,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1751,Z5194,Z1751,Z1751⟩,⟨(R u112 Z2436 112),Z6040,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z309,Z3491,Z7311,Z309⟩,⟨(R u85 Z1128 85),Z4632,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1887,Z5370,Z1887,Z1887⟩,⟨(R (R Z2652 u50 50) u51 51),Z6292,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3684,Z7541,(R (R Z538 u3 3) u9 9)⟩,⟨Z1394,Z4905,Z1394,Z1394⟩,⟨(R u119 Z2023 119),Z5668,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2865 u55 55),Z6546,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z680,Z3878,Z7807,Z680⟩,⟨(R u96 Z1560 96),Z5057,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z5812,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3093 122),Z6777,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨Z183,Z3335,(R (R Z7020 u41 41) u105 105),Z183⟩,⟨Z999,Z4255,Z999,Z999⟩,⟨Z1796,Z5237,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z6081,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z344,Z3533,Z7371,Z344⟩,⟨(R u85 Z1185 85),Z4733,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1943,Z5410,Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z6332,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z563,Z3761,Z7597,Z563⟩,⟨(R u32 Z1425 32),Z4923,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2064 112),Z5703,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2984 122),Z6581,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z738,Z3995,Z738,Z738⟩,⟨(R u96 Z1603 96),Z5077,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2336,Z5859,Z2336,Z2336⟩,⟨Z3135,Z6846,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3384,Z7098,(R u1 Z212 1)⟩,⟨Z1028,Z4355,Z1028,Z1028⟩,⟨Z1828,Z5265,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6137,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z374,Z3596,Z7417,Z374⟩,⟨(R u32 Z1218 32),Z4758,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1966,Z5506,Z1966,Z1966⟩,⟨Z2771,Z6382,Z2771,Z2771⟩⟩,⟨⟨Z621,Z3811,Z7740,Z621⟩,⟨(R u25 Z1472 25),Z4957,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2208,Z5731,Z2208,Z2208⟩,⟨Z3018,Z6625,Z3018,Z3018⟩⟩,⟨⟨Z771,Z4056,Z771,Z771⟩,⟨(R u32 Z1642 32),Z5129,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),Z5895,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3180 u58 58),Z6876,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3190 122),Z6891,(R u65 Z21 65)⟩,⟨Z777,Z4083,Z777,Z777⟩,⟨(R u96 Z1647 96),Z5138,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z5951,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z257,Z3395,Z7106,Z257⟩,⟨Z1035,Z4407,Z1035,Z1035⟩,⟨Z1844,Z5280,Z1844,Z1844⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6146,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z380,Z3617,Z7448,Z380⟩,⟨(R u96 Z1235 96),Z4771,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1971,Z5526,Z1971,Z1971⟩,⟨Z2778,Z6400,Z2778,Z2778⟩⟩,⟨⟨Z632,Z3827,Z7747,Z632⟩,⟨(R Z1490 u21 21),Z4979,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2223,Z5743,Z2223,Z2223⟩,⟨Z3028,(R (R Z6632 u41 41) u105 105),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u119 Z3254 119),Z6951,(R u65 Z118 65)⟩,⟨Z922,Z4135,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5173,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),(R (R Z6002 u41 41) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z293,Z3445,(R (R Z7152 u41 41) u105 105),Z293⟩,⟨Z1114,Z4571,Z1114,Z1114⟩,⟨Z1865,Z5339,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6262,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3661,(R (R Z7494 u41 41) u105 105),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u122 Z1351 122),Z4841,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u119 Z2009 119),Z5603,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2832 119),Z6446,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z660,Z3862,(R (R Z7777 u41 41) u105 105),Z660⟩,⟨(R u32 Z1533 32),Z5030,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z5779,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z6723,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z172,Z3320,(R (R Z7002 u41 41) u105 105),Z172⟩,⟨Z972,Z4175,Z972,Z972⟩,⟨Z1759,Z5203,Z1759,Z1759⟩,⟨(R u48 Z2460 48),Z6050,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z320,Z3500,(R (R Z7325 u41 41) u105 105),Z320⟩,⟨Z1139,Z4668,Z1139,Z1139⟩,⟨Z1897,Z5377,Z1897,Z1897⟩,⟨Z2671,Z6312,Z2671,Z2671⟩⟩,⟨⟨Z545,Z3716,(R (R Z7550 u41 41) u105 105),Z545⟩,⟨Z1406,Z4910,Z1406,Z1406⟩,⟨(R u48 Z2038 48),Z5679,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2872 119),Z6566,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z706,Z3883,(R (R Z7822 u41 41) u105 105),Z706⟩,⟨(R u32 Z1576 32),Z5062,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨Z3108,(R (R Z6799 u41 41) u105 105),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z188,Z3352,Z7055,Z188⟩,⟨Z1015,Z4283,Z1015,Z1015⟩,⟨Z1809,Z5252,Z1809,Z1809⟩,⟨(R u112 Z2479 112),Z6100,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3553,(R (R Z7378 u41 41) u105 105),(R Z349 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4740,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1951,Z5416,Z1951,Z1951⟩,⟨Z2737,Z6352,Z2737,Z2737⟩⟩,⟨⟨Z599,Z3767,(R (R Z7605 u41 41) u105 105),Z599⟩,⟨(R u96 Z1440 96),Z4931,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2073 112),Z5712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2991 122),Z6597,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z743,Z4015,Z743,Z743⟩,⟨(R u96 Z1608 96),Z5092,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2344 u105 105),Z5865,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3147,(R (R Z6856 u41 41) u105 105),Z3147,Z3147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,Z6896,(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4099,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5142,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z5960,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z267,Z3417,Z7135,Z267⟩,⟨Z1039,Z4475,Z1039,Z1039⟩,⟨Z1848,Z5298,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6162,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3632,Z7460,Z392⟩,⟨(R u96 Z1242 96),Z4776,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨(R Z2782 u117 117),Z6416,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z3831,(R (R Z7753 u41 41) u105 105),(R Z639 u9 9)⟩,⟨(R u85 Z1506 85),Z4996,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2233,Z5747,Z2233,Z2233⟩,⟨Z3032,(R (R Z6648 u41 41) u105 105),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3264,Z6961,(R u65 Z128 65)⟩,⟨(R Z931 u81 81),Z4151,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z5184,Z1723,Z1723⟩,⟨(R u112 Z2429 112),Z6010,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3456,Z7161,(R Z297 u69 69)⟩,⟨(R Z1120 u21 21),Z4587,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1869,Z5359,Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R (R Z6268 u41 41) u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z518,Z3670,Z7525,Z518⟩,⟨(R u25 Z1371 25),Z4861,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u119 Z2015 119),Z5649,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6536,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z668 u69 69),Z3868,Z7790,(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z5047,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z5784,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 Z3080 122),Z6740,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩⟩,⟨⟨⟨Z176,Z3324,(R (R Z7009 u41 41) u105 105),Z176⟩,⟨(R Z986 u81 81),Z4191,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1763,Z5217,Z1763,Z1763⟩,⟨(R u48 Z2466 48),Z6065,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3506,Z7357,(R Z326 u3 3)⟩,⟨Z1148,Z4708,Z1148,Z1148⟩,⟨(R (R Z1922 u69 69) u117 117),Z5389,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2675,Z6318,Z2675,Z2675⟩⟩,⟨⟨Z551,Z3724,Z7566,Z551⟩,⟨(R Z1410 u89 89),Z4915,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2045 48),Z5693,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2892,(R (R Z6573 u41 41) u105 105),Z2892,Z2892⟩⟩,⟨⟨(R Z720 u74 74),Z3975,Z7835,(R Z720 u74 74)⟩,⟨(R u32 Z1580 32),Z5066,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z5851,Z2315,Z2315⟩,⟨Z3115,(R (R Z6811 u41 41) u105 105),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z192,Z3372,Z7062,Z192⟩,⟨Z1019,Z4303,Z1019,Z1019⟩,⟨Z1814,Z5258,Z1814,Z1814⟩,⟨(R u112 Z2483 112),Z6114,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z354,Z3560,Z7390,Z354⟩,⟨(R u119 Z1194 119),Z4746,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1956,Z5459,Z1956,Z1956⟩,⟨Z2749,Z6370,Z2749,Z2749⟩⟩,⟨⟨(R Z612 u74 74),Z3774,(R (R Z7612 u41 41) u105 105),(R Z612 u74 74)⟩,⟨(R u96 Z1450 96),Z4935,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u10 Z2154 10),Z5716,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u122 Z2996 122),(R (R Z6604 u41 41) u105 105),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z748,Z4035,Z748,Z748⟩,⟨(R u32 Z1629 32),Z5104,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),Z5869,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3155 u117 117),(R (R Z6863 u41 41) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3234,Z6923,(R u65 Z65 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4111,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5146,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2399,Z5974,Z2399,Z2399⟩⟩,⟨⟨(R Z272 u2 2),Z3428,Z7140,(R Z272 u2 2)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4499,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1853,Z5306,Z1853,Z1853⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6234,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z404,Z3641,(R (R Z7469 u41 41) u105 105),Z404⟩,⟨(R u25 Z1255 25),Z4781,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z1992,Z5573,Z1992,Z1992⟩,⟨(R u119 Z2818 119),(R (R Z6424 u41 41) u105 105),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z645,Z3854,Z7762,Z645⟩,⟨(R Z1515 u89 89),Z5001,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2238 u105 105),Z5752,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3044,Z6668,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z158,(R u48 (R u32 Z3284 32) 48),Z6965,Z158⟩,⟨Z936,Z4159,Z936,Z936⟩,⟨(R (R Z1737 u2 2) u50 50),Z5189,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2433 112),Z6026,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z302,Z3467,Z7172,Z302⟩,⟨(R u85 Z1125 85),Z4620,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1874,Z5365,Z1874,Z1874⟩,⟨Z2647,Z6286,Z2647,Z2647⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3677,Z7538,(R (R Z533 u3 3) u9 9)⟩,⟨Z1377,Z4902,Z1377,Z1377⟩,⟨(R u119 Z2019 119),Z5660,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2852,(R (R Z6541 u41 41) u105 105),Z2852,Z2852⟩⟩,⟨⟨(R u10 Z676 10),Z3875,(R (R Z7802 u41 41) u105 105),(R u10 Z676 10)⟩,⟨(R u96 Z1557 96),Z5053,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z5806,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3087,Z6765,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z180,Z3328,Z7015,Z180⟩,⟨Z992,Z4232,Z992,Z992⟩,⟨(R (R Z1788 u3 3) u51 51),Z5230,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6076 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z335,Z3528,Z7364,Z335⟩,⟨(R u85 Z1177 85),Z4720,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1931,Z5407,Z1931,Z1931⟩,⟨Z2679,Z6326,Z2679,Z2679⟩⟩,⟨⟨Z560,Z3758,Z7592,Z560⟩,⟨(R u32 Z1419 32),Z4920,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2053,Z5700,Z2053,Z2053⟩,⟨(R u122 Z2978 122),Z6577,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z735,Z3984,Z735,Z735⟩,⟨(R u96 Z1600 96),Z5070,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2330,Z5856,Z2330,Z2330⟩,⟨Z3125,Z6840,Z3125,Z3125⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3378,Z7087,(R u1 Z201 1)⟩,⟨Z1024,Z4335,Z1024,Z1024⟩,⟨Z1821,Z5262,Z1821,Z1821⟩,⟨(R u49 Z2500 49),Z6132,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z365,Z3589,Z7405,Z365⟩,⟨(R u32 Z1212 32),Z4750,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1960,Z5498,Z1960,Z1960⟩,⟨(R Z2756 u50 50),Z6378,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z617 u74 74),Z3800,Z7622,(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z4942,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z5727,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3005,Z6612,Z3005,Z3005⟩⟩,⟨⟨Z764,Z4051,Z764,Z764⟩,⟨(R u32 Z1636 32),Z5117,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),Z5875,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3166,Z6869,Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3250,Z6936,(R Z87 u74 74)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4123,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1659,Z5159,Z1659,Z1659⟩,⟨(R u48 Z2405 48),Z5992,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z288,Z3436,Z7146,Z288⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4519,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1858,Z5323,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6244,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u10 Z471 10),Z3649,Z7482,(R u10 Z471 10)⟩,⟨Z1307,Z4803,Z1307,Z1307⟩,⟨(R Z2002 u55 55),Z5583,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2822 119),Z6432,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z651,Z3858,Z7771,Z651⟩,⟨(R u32 Z1523 32),Z5015,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,Z5766,Z2242,Z2242⟩,⟨Z3048,Z6685,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u112 (R u96 Z3310 96) 112),Z6995,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4167,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1753,Z5196,Z1753,Z1753⟩,⟨(R u112 Z2437 112),Z6042,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z310,Z3493,Z7312,Z310⟩,⟨(R u85 Z1129 85),Z4635,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1892,Z5371,Z1892,Z1892⟩,⟨Z2660,Z6294,Z2660,Z2660⟩⟩,⟨⟨Z539,Z3686,Z7544,Z539⟩,⟨Z1395,Z4906,Z1395,Z1395⟩,⟨Z2025,Z5669,Z2025,Z2025⟩,⟨Z2866,Z6548,Z2866,Z2866⟩⟩,⟨⟨(R u10 Z688 10),Z3879,Z7810,(R u10 Z688 10)⟩,⟨(R u96 Z1561 96),Z5058,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z5813,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 Z3094 122),(R (R Z6786 u41 41) u105 105),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨Z184,Z3337,(R (R Z7021 u41 41) u105 105),Z184⟩,⟨Z1005,Z4259,Z1005,Z1005⟩,⟨Z1798,Z5241,Z1798,Z1798⟩,⟨(R u112 Z2475 112),Z6082,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z345,Z3534,Z7372,Z345⟩,⟨(R u85 Z1186 85),Z4734,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1945,Z5411,Z1945,Z1945⟩,⟨(R u49 Z2698 49),Z6342,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z564,Z3762,(R (R Z7598 u41 41) u105 105),Z564⟩,⟨(R u32 Z1426 32),Z4924,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2065 112),Z5704,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2985 122),Z6582,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z739,Z3999,Z739,Z739⟩,⟨(R u96 Z1604 96),Z5078,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2337,Z5861,Z2337,Z2337⟩,⟨Z3138,Z6847,Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z247,Z3385,Z7099,Z247⟩,⟨Z1029,Z4359,Z1029,Z1029⟩,⟨Z1834,Z5266,Z1834,Z1834⟩,⟨(R u113 Z2509 113),Z6138,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z375,Z3613,Z7418,Z375⟩,⟨(R u32 Z1219 32),Z4763,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1967,Z5507,Z1967,Z1967⟩,⟨Z2773,Z6384,Z2773,Z2773⟩⟩,⟨⟨Z622,Z3813,(R (R Z7741 u41 41) u105 105),Z622⟩,⟨(R u25 Z1473 25),Z4965,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2209,Z5733,Z2209,Z2209⟩,⟨(R (R Z3021 u51 51) u57 57),Z6626,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z772,Z4059,Z772,Z772⟩,⟨(R u96 Z1643 96),Z5132,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z5914,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3181 u58 58),Z6877,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42649 ok42649)
